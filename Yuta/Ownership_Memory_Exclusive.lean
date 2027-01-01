import Yuta.Ownership_Memory_Safety

/-! A policy on allocation sites. Only reusable slots can cause a direct
retain. The fields of a shared box can cause indirect retains. Neither
premise of Permitted refers to counters or uniqueness. -/
namespace Yuta.Memory.Model

def Permitted (share : Nat → Prop) : State → Prop
  | .active s =>
    (∀ x ∈ s.stack, x.mode = reuse → ∀ i, x.val = .ptr i → share i) ∧
    (∀ i b, cell s.heap i = some b → share i →
      ∀ j, Value.ptr j ∈ vals b.fields → share j)
  | _ => True

def Private (share : Nat → Prop) (h : Heap) :=
  ∀ i b, cell h i = some b → ¬ share i → b.refs = none

variable {share : Nat → Prop} {h t : Heap} {i : Nat} {b : Box} {v : Value}

theorem Private.set (p : Private share h) (x : Option Box)
    (ok : ∀ b, x = some b → ¬ share i → b.refs = none) :
    Private share (h.set i x) := by
  intro j c e n
  by_cases z : i = j
  · subst j
    by_cases l : i < h.length
    · have y : cell (h.set i x) i = x := by simp [cell,l]
      exact ok c (y.symm.trans e) n
    · simp [cell,List.getElem?_eq_none (show (h.set i x).length ≤ i by simp; omega)] at e
  · rw [setOther z] at e
    exact p _ _ e n

theorem Private.alloc (p : Private share h) (k : Kind) (fs : List Slot) :
    Private share (h ++ [some ⟨k,fs,none⟩]) := by
  intro j c e n
  unfold cell at e
  by_cases l : j < h.length
  · rw [List.getElem?_append_left l] at e
    exact p _ _ e n
  · rw [List.getElem?_append_right (by omega)] at e
    cases z : j - h.length with
    | zero => simp [z] at e; subst c; rfl
    | succ => simp [z] at e

theorem Private.retain (p : Private share h) (allowed : ∀ j, v = .ptr j → share j)
    (ok : Yuta.Memory.retain h v = .ok t) : Private share t := by
  cases v with
  | unit | moved => cases ok; exact p
  | ptr j =>
    cases z : read h j <;> simp [Yuta.Memory.retain,z,Bind.bind,Except.bind,pure,Except.pure] at ok
    subst t
    exact p.set _ (fun _ _ n => (n (allowed j rfl)).elim)

theorem Private.retainAll (p : Private share h) {fs : List Slot}
    (allowed : ∀ j, Value.ptr j ∈ vals fs → share j)
    (ok : fs.foldlM (fun acc x => Yuta.Memory.retain acc x.val) h = .ok t) :
    Private share t := by
  induction fs generalizing h with
  | nil => cases ok; exact p
  | cons x xs ih =>
    cases z : Yuta.Memory.retain h x.val <;>
      simp [List.foldlM_cons,z,Bind.bind,Except.bind] at ok
    exact ih (p.retain (fun j eq => allowed j (by simp [vals,eq])) z)
      (fun j m => allowed j (.tail _ m)) ok

theorem Private.release (p : Private share h) {last}
    (ok : Yuta.Memory.release h i = .ok (t,last)) :
    Private share t ∧ (last = false → share i) := by
  unfold Yuta.Memory.release at ok
  cases z : h[i]? with
  | none => simp [z,throw] at ok
  | some o =>
    cases o with
    | none => simp [z,throw] at ok
    | some c =>
      have priv := p i c (by simp [cell,z])
      rw [z] at ok
      cases m : c.refs with
      | none =>
        simp [m,pure,Except.pure] at ok
        obtain ⟨rfl,rfl⟩ := ok
        exact ⟨p.set _ (by simp),by simp⟩
      | some n =>
        have yes : share i := Classical.byContradiction fun no => by
          rw [priv no] at m
          contradiction
        match n with
        | 0 => simp [m,throw] at ok
        | 1 =>
          simp [m,pure,Except.pure] at ok
          obtain ⟨rfl,rfl⟩ := ok
          exact ⟨p.set _ (by simp),fun _ => yes⟩
        | k+2 =>
          simp [m,pure,Except.pure] at ok
          obtain ⟨rfl,rfl⟩ := ok
          exact ⟨p.set _ (fun _ _ n => (n yes).elim),fun _ => yes⟩

def Children (share : Nat → Prop) (h : Heap) :=
  ∀ i b, cell h i = some b → share i → ∀ j, Value.ptr j ∈ vals b.fields → share j

theorem Private.unpack (p : Private share h) (children : Children share h)
    (ok : Yuta.Memory.unpack h v = .ok (t,b)) : Private share t := by
  cases v with
  | unit | moved => contradiction
  | ptr i =>
    cases z : read h i with
    | error => simp [Yuta.Memory.unpack,unpackWith,z,Bind.bind,Except.bind] at ok
    | ok c =>
      have e : cell h i = some c := by
        unfold read at z
        split at z <;> first | contradiction | (cases z; simp_all [cell])
      cases f : Yuta.Memory.release h i with
      | error => simp [Yuta.Memory.unpack,unpackWith,z,f,Bind.bind,Except.bind] at ok
      | ok y =>
        obtain ⟨u,last⟩ := y
        obtain ⟨q,w⟩ := p.release f
        cases last with
        | true =>
          simp [Yuta.Memory.unpack,unpackWith,z,f,Bind.bind,Except.bind,pure,Except.pure] at ok
          exact ok.1 ▸ q
        | false =>
          cases a : c.fields.foldlM (fun acc x => Yuta.Memory.retain acc x.val) u <;>
            simp [Yuta.Memory.unpack,unpackWith,z,f,a,Bind.bind,Except.bind,pure,Except.pure] at ok
          exact ok.1 ▸ q.retainAll (children _ _ e (w rfl)) a



theorem Private.enter {s u : Frame} (p : Private share s.heap)
    (ok : enter s i = .ok u) : Private share u.heap := by
  unfold Yuta.Memory.enter at ok
  split at ok <;> first | contradiction | (cases ok; exact p)

theorem Private.build {s u : Frame} {k ms} (p : Private share s.heap)
    (ok : Yuta.Memory.alloc s k ms = .ok u) : Private share u.heap := by
  simp only [Yuta.Memory.alloc] at ok
  split at ok <;> first | contradiction | (cases ok; exact p.alloc _ _)

theorem Private.exec {s u : Frame} {op} (p : Private share s.heap)
    (policy : Permitted share (.active s)) (ok : execute s op = .ok u) :
    Private share u.heap := by
  cases op with
  | unit => cases ok; exact p
  | closure | pack | intro => exact p.build ok
  | swap | drop | bind =>
    simp only [execute,executeWith] at ok
    repeat' first | contradiction | (cases ok; exact p) | split at ok
  | load idx =>
    cases f : s.stack[idx]? with
    | none => simp [execute,executeWith,f,throw] at ok
    | some x =>
      by_cases z : x.mode = reuse
      · cases w : Yuta.Memory.retain s.heap x.val <;>
          simp [execute,executeWith,f,z,w,Bind.bind,Except.bind,pure,Except.pure] at ok
        subst u
        exact p.retain (policy.1 _ (List.mem_of_getElem? f) z) w
      · simp [execute,executeWith,f,z] at ok
        split at ok
        · cases ok; exact p
        · split at ok
          · rename_i j _
            cases w : read s.heap j <;> simp [w,Bind.bind,Except.bind,throw] at ok <;> contradiction
          · contradiction
  | app | split | elim =>
    cases f : s.stack with
    | nil => simp [execute,executeWith,f,throw] at ok
    | cons x xs =>
      cases w : Yuta.Memory.unpack s.heap x.val with
      | error => simp [execute,executeWith,f,w,Bind.bind,Except.bind] at ok
      | ok y =>
        obtain ⟨t,b⟩ := y
        have q := p.unpack policy.2 w
        simp only [execute,executeWith,f,w,Bind.bind,Except.bind] at ok
        repeat' first | contradiction | (cases ok; exact q) | (exact Private.enter q ok) | split at ok



theorem Private.step {s : State} (p : Private share (heapOf s))
    (policy : Permitted share s) : Private share (heapOf (Yuta.Memory.step s)) := by
  cases s with
  | failed | done => exact p
  | active s =>
    change Private share s.heap at p
    have nil : Private share [] := by intro i b e; simp [cell] at e
    cases ps : s.pending with
    | nil =>
      cases code : s.code with
      | nil =>
        cases st : s.stack with
        | nil => simp only [Yuta.Memory.step,advance,advanceWith,ps,code,st]; exact nil
        | cons x xs =>
          cases xs <;> simp only [Yuta.Memory.step,advance,advanceWith,ps,code,st] <;> first | exact p | exact nil
      | cons op ops =>
        cases z : execute {s with code := ops} op with
        | error =>
          simp only [ps] at z
          simp [Yuta.Memory.step,advance,advanceWith,ps,code,z,Bind.bind,Except.bind]
          exact nil
        | ok f =>
          have post := Private.exec (s := {s with code := ops}) p policy z
          simp only [ps] at z
          simp [Yuta.Memory.step,advance,advanceWith,ps,code,z,Bind.bind,Except.bind,pure,Except.pure]
          exact post
    | cons x xs =>
      cases x with
      | unit | moved => simp only [Yuta.Memory.step,advance,advanceWith,ps]; exact p
      | ptr i =>
        cases z : Yuta.Memory.release s.heap i with
        | error =>
          simp [Yuta.Memory.step,advance,advanceWith,ps,z,Bind.bind,Except.bind]
          exact nil
        | ok y =>
          obtain ⟨u,last⟩ := y
          have q := (p.release z).1
          cases last <;> cases f : read s.heap i <;>
            simp [Yuta.Memory.step,advance,advanceWith,ps,z,f,Bind.bind,Except.bind,pure,Except.pure] <;>
            first | exact q | exact nil

theorem Private.run {s : State} (p : Private share (heapOf s)) (n : Nat)
    (policy : ∀ m < n, Permitted share (Yuta.Memory.run m s)) :
    Private share (heapOf (Yuta.Memory.run n s)) := by
  induction n generalizing s with
  | zero => exact p
  | succ n ih =>
    exact ih (p.step (policy 0 (Nat.zero_lt_succ _))) (fun m lt =>
      policy (m+1) (Nat.succ_lt_succ lt))

theorem uniqueReference {p : Program} (plan : Scheduled p) (n : Nat)
    (policy : ∀ m < n, Permitted share (run m (init p)))
    (e : cell (heapOf (run n (init p))) i = some b) (notShared : ¬ share i) :
    b.refs = none ∧ incoming (heapOf (run n (init p))) (roots (run n (init p))) i = 1 := by
  have start : Private share (heapOf (init p)) := by
    intro i b z; simp [heapOf,init,cell] at z
  have ex := start.run n policy i b e notShared
  exact ⟨ex,ownership plan rfl e ex⟩

end Yuta.Memory.Model
