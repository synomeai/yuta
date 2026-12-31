import Generate

namespace Instructions
open Yuta.Memory Yuta.Memory.Model
variable {p : Program} {s : State} {n i : Nat} {b : Box}

-- Unlike an occurrence of a variable, this event really duplicates an edge.
def Copies : State → Prop
  | .active f => ∃ j ops i, f.pending = [] ∧ f.code = .load j :: ops ∧
      f.stack[j]? = some ⟨reuse,.ptr i⟩
  | _ => False

def Solo (s : State) := Private (fun _ => False) (heapOf s)

theorem planned (plan : Scheduled p) (n k : Nat) :
    Sound k (run n (init p)) := by
  suffices ∀ t, Sound (n+k) t → Sound k (run n t) from
    this _ ⟨_,⟨rfl,rfl,rfl,empty⟩,plan _⟩
  induction n with
  | zero => simp [run]
  | succ n ih =>
    intro t h
    rw [Nat.succ_add] at h
    exact ih _ (preserve h)

-- The next instruction, after pending drops, has a typed rule.
theorem nextRule {f : Frame} (plan : Scheduled p) (atStep : run n (init p) = .active f)
    (clear : f.pending = []) (more : f.code ≠ []) :
    ∃ a d, Ledger a f.heap (vals f.stack) ∧ Rule f.blocks ⟨a,f.stack,f.code⟩ d := by
  have h := planned plan n 1
  rw [atStep] at h
  obtain ⟨⟨a,xs,ops⟩,⟨_,hc,hx,ledger⟩,q⟩ := h
  simp only [clear,List.nil_append] at ledger
  dsimp at hc hx
  subst ops xs
  generalize he : f.code = code at q ⊢
  generalize hs : f.stack = stack at q ⊢
  cases q with
  | done => exact (more he).elim
  | next r _ => exact ⟨_,_,by rw [← hs]; exact ledger,r⟩

-- Specialize Exclusive.lean to the slot actually read.
theorem soloExec {s u : Frame} {op} (p : Private (fun _ => False) s.heap)
    (policy : ∀ j i, op = .load j → s.stack[j]? ≠ some ⟨reuse,.ptr i⟩) (ok : execute s op = .ok u) :
    Private (fun _ => False) u.heap := by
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
        exact p.retain (fun j e => policy idx j rfl (by rw [f, ← z, ← e])) w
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
        have q := p.unpack (fun _ _ _ bad => bad.elim) w
        simp only [execute,executeWith,f,w,Bind.bind,Except.bind] at ok
        repeat' first | contradiction | (cases ok; exact q) | (exact Private.enter q ok) | split at ok



theorem soloStep {s : State} (p : Private (fun _ => False) (heapOf s))
    (nc : ¬ Copies s) : Private (fun _ => False) (heapOf (Yuta.Memory.step s)) := by
  cases s with
  | failed | done => exact p
  | active s =>
    change Private (fun _ => False) s.heap at p
    have nil : Private (fun _ => False) [] := by intro i b e; simp [cell] at e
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
          have post := soloExec (s := {s with code := ops}) p
            (fun j i hop slot => nc ⟨j,ops,i,ps,by rw [code,hop],slot⟩) z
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

theorem release_iff (plan : Scheduled p) (atStep : run n (init p) = s)
    (e : cell (heapOf s) i = some b) :
    release (heapOf s) i = direct (heapOf s) i ↔ incoming (heapOf s) (roots s) i = 1 := by
  obtain ⟨_,l⟩ := accounts plan n
  rw [atStep] at l
  rw [← l.balance]
  simp only [rc,e,direct,release,getCell e,Option.map_some,Option.getD_some,count]
  cases b.refs with
  | none => simp [pure,Except.pure]
  | some k =>
    match k with
    | 0 | 1 | _+2 => simp [throw,pure,Except.pure]

theorem copyLoad {f : Frame} {j ops} (ps : f.pending = [])
    (code : f.code = .load j :: ops) (slot : f.stack[j]? = some ⟨reuse,.ptr i⟩)
    (e : cell f.heap i = some b) :
    step (.active f) = .active {f with
      code := ops, pending := [],
      stack := ⟨linear,.ptr i⟩ :: f.stack,
      heap := f.heap.set i (some {b with refs := some (count b + 1)})} := by
  simp [step,advance,advanceWith,execute,executeWith,ps,code,slot,retain,Yuta.Memory.read,
    getCell e,Bind.bind,Except.bind,pure,Except.pure,count]

theorem copied (plan : Scheduled p) (atStep : run n (init p) = s)
    (copy : Copies s) : ¬ Solo (step s) := by
  cases s with
  | failed | done => contradiction
  | active f =>
    obtain ⟨j,ops,i,ps,code,slot⟩ := copy
    obtain ⟨_,_,l,_⟩ := nextRule plan atStep ps (by simp [code])
    obtain ⟨b,e⟩ := l.live (i := i) (List.mem_map.mpr ⟨_,List.mem_of_getElem? slot,rfl⟩)
    rw [copyLoad ps code slot e]
    intro alone
    have bad := alone i _ (setHere e (some {b with refs := some (count b + 1)})) id
    contradiction

def NoCopies (p : Program) (n : Nat) := ∀ j < n, ¬ Copies (run j (init p))

theorem prefix_iff (plan : Scheduled p) (n : Nat) :
    (∀ j ≤ n, Solo (run j (init p))) ↔ NoCopies p n := by
  constructor
  · intro h j lt copy
    have q := h (j+1) lt
    rw [run_add] at q
    exact copied plan rfl copy q
  · intro h j le
    induction j with
    | zero => intro i b e; simp [run,init,heapOf,cell] at e
    | succ j ih =>
      rw [run_add]
      exact soloStep (ih (by omega)) (h j le)

theorem directRun (plan : Scheduled p) (nc : NoCopies p n) :
    fastRun (fun _ => true) p n = run n (init p) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [fastRun,ih (fun j lt => nc j (by omega)),run_add]
    exact fastStep_eq (fun i b e _ => (prefix_iff plan _).mpr nc n (by omega) i b e id)

theorem transfer (plan : Scheduled p) (atStep : run n (init p) = s)
    (e : cell (heapOf s) i = some b) (one : incoming (heapOf s) (roots s) i = 1) :
    unpack (heapOf s) (.ptr i) = .ok ((heapOf s).set i none,b) := by
  have eq := (release_iff plan atStep e).mpr one
  simp [unpack,unpackWith,eq,direct,Yuta.Memory.read,getCell e,
    Bind.bind,Except.bind,pure,Except.pure]

open Generate
-- One pair of source witnesses for the entire trace, including nested calls.
theorem checked {d t ty r} (gen : generate d t ty = some r) :
    let p := r.lower.program
    let sig := d.fams.sig
    ∃ terms τ, Origin sig (Entry d t) p terms τ ∧ ∀ n,
      let s := run n (init p)
      HeapTyped sig p (heapOf s) terms τ ∧
      (∀ f, s = .active f → f.pending = [] → f.code ≠ [] →
        ∃ a c u, Ledger a f.heap (vals f.stack) ∧
          Rule f.blocks ⟨a,f.stack,f.code⟩ c ∧ step s = .active u ∧ Realizes f.blocks c u) ∧
      (∀ i b, cell (heapOf s) i = some b → ¬ shareAt sig τ i →
        b.refs = none ∧ incoming (heapOf s) (roots s) i = 1 ∧
        release (heapOf s) i = direct (heapOf s) i ∧
        unpack (heapOf s) (.ptr i) = .ok ((heapOf s).set i none,b)) ∧
      (∀ f, s = .active f → ∀ (j i : Nat), f.stack[j]? = some ⟨reuse,.ptr i⟩ →
        shareAt sig τ i) := by
  obtain ⟨plan,terms,τ,origin,h⟩ := (safe gen).1.2.2.2
  refine ⟨terms,τ,origin,fun n => ?_⟩
  obtain ⟨typed,perm,privateBox⟩ := h n
  refine ⟨typed,?_,?_,?_⟩
  · intro f atStep clear more
    obtain ⟨a,c,l,q⟩ := nextRule plan atStep clear more
    obtain ⟨u,z,m⟩ := q.run (h := f.heap) l
    refine ⟨a,c,u,l,q,?_,m⟩
    rw [atStep]
    cases f
    simp only at clear
    subst_vars
    exact z
  · intro i b e excl
    obtain ⟨none,one⟩ := privateBox i b e excl
    exact ⟨none,one,(release_iff plan rfl e).mpr one,transfer plan rfl e one⟩
  · intro f atStep j i slot
    rw [atStep] at perm
    exact perm.1 _ (List.mem_of_getElem? slot) rfl _ rfl

-- Both load instructions leave a linear top. Only the move invalidates the source.
theorem moveLoad {f : Frame} {j ops v} (ps : f.pending = [])
    (code : f.code = .load j :: ops) (slot : f.stack[j]? = some ⟨linear,v⟩) :
    step (.active f) = .active {f with
      code := ops, pending := [],
      stack := ⟨linear,v⟩ :: f.stack.set j ⟨.index,tomb v⟩} := by
  simp [step,advance,advanceWith,execute,executeWith,ps,code,slot,
    Bind.bind,Except.bind,pure,Except.pure,linear,reuse]

-- Sufficient static certificate. Check only instructions that introduce modes.
open YutaUsage (Grant)
def plain : Op → Bool
  | .bind m => m != reuse
  | .closure m _ ms => (m :: ms).all (· != reuse)
  | .pack l r => [l,r].all (· != reuse)
  | .intro _ _ ms => ms.all (· != reuse)
  | _ => true

def plainProgram (p : Program) := p.entry.all plain && p.blocks.all (·.all plain)

private def slots (xs : List Slot) := xs.all (·.mode != reuse) = true
private def param : Kind → Bool
  | .fn m _ => m != reuse
  | _ => true

private def clean (c : Config) :=
  c.code.all plain = true ∧ slots c.stack ∧
    ∀ x ∈ c.history, param x.1 = true ∧ slots x.2

private theorem painted {ms : List Grant} {args : List Slot}
    (h : ms.all (· != reuse) = true) : slots (paint (ms.filter Grant.live) args) := by
  simp only [List.all_eq_true] at h
  generalize he : ms.filter Grant.live = ls
  have ok : ∀ m ∈ ls, (m != reuse) = true := by
    subst ls
    exact fun m e => h m (List.mem_filter.mp e).1
  clear he
  induction ls generalizing args with
  | nil => simp [slots,paint]
  | cons m ms ih =>
    cases args with
    | nil => simp [slots,paint]
    | cons x xs =>
      have tail := ih (args := xs) (fun y e => ok y (by simp [e]))
      simp only [slots,paint,List.zipWith_cons_cons,List.all_cons,Bool.and_eq_true] at tail ⊢
      exact ⟨ok m (by simp),tail⟩

private theorem cleanRule {bs : List (List Op)} {c d} (blocks : bs.all (·.all plain) = true)
    (q : Rule bs c d) (h : clean c) : clean d := by
  obtain ⟨code,st,hist⟩ := h
  have body : ∀ (i : Nat) (ops : List Op), bs[i]? = some ops → ops.all plain = true :=
    fun _ _ e => List.all_eq_true.mp blocks _ (List.mem_of_getElem? e)
  cases q with
  | new build _ _ =>
    simp only [List.all_cons,Bool.and_eq_true] at code
    refine ⟨code.2,?_,?_⟩
    · simp [slots,linear,reuse] at st ⊢; exact st.2
    · intro x mem
      rcases List.mem_append.mp mem with old | new
      · exact hist x old
      · obtain rfl := List.mem_singleton.mp new
        cases build <;> simp [plain,param] at code ⊢
        all_goals first | refine ⟨code.1.1,painted ?_⟩; simpa using code.1.2 | apply painted; simpa using code.1
  | openBox atIdx use =>
    obtain ⟨pk,fs⟩ := hist _ (List.mem_of_getElem? atIdx)
    cases use <;> refine ⟨?_,?_,hist⟩
    all_goals simp only [slots,param,List.all_append,List.all_cons,List.all_nil,Bool.and_eq_true] at code st fs pk ⊢
    all_goals first | exact ⟨body _ _ (by assumption),code.2⟩ | exact ⟨rfl,code.2⟩ | grind
  | _ =>
    refine ⟨(Bool.and_eq_true _ _ |>.mp (List.all_cons .. ▸ code)).2,?_,hist⟩
    simp only [slots,List.all_append,List.all_cons,Bool.and_eq_true] at st ⊢
    simp [plain,linear,reuse] at code ⊢
    all_goals simp [linear,reuse] at st <;> grind

private def ready (n : Nat) : State → Prop
  | .active f => f.blocks.all (·.all plain) = true ∧
      ∃ c, Realizes f.blocks c f ∧ Plan f.blocks n c ∧ clean c
  | _ => True

private theorem readyStep (ok : ready (n+1) s) : ready n (step s) := by
  cases s with
  | failed | done => trivial
  | active f =>
    obtain ⟨blocks,c,⟨_,eq,st,l⟩,plan,h⟩ := ok
    obtain ⟨bs,ops,stack,hp,ps⟩ := f
    dsimp only at eq st l plan blocks
    subst ops stack
    cases ps with
    | nil =>
      cases plan with
      | done => trivial
      | next rule rest =>
        obtain ⟨u,z,m⟩ := rule.run l
        change ready n (step (.active (frame bs c hp)))
        rw [z]
        simp only [ready]
        rw [m.1]
        exact ⟨blocks,_,m,rest,cleanRule blocks rule h⟩
    | cons x xs =>
      have pendingOK {t ys} (l' : Ledger c.history t (ys ++ vals c.stack)) :
          ready n (.active (frame bs c t ys)) :=
        ⟨blocks,c,⟨rfl,rfl,rfl,l'⟩,plan.short,h⟩
      cases x with
      | unit | moved => exact pendingOK (ys := xs) (l.change (by simp))
      | ptr i =>
        obtain ⟨b,e⟩ := l.live (List.mem_cons_self ..)
        obtain ⟨t,last,f,g,_⟩ := l.remove e
        have z : step (.active (frame bs c hp (.ptr i::xs))) =
            .active (frame bs c t ((if last then vals b.fields else []) ++ xs)) := by
          cases last <;> simp [frame,step,advance,advanceWith,f,Yuta.Memory.read,getCell e,
            bind,Except.bind,pure,Except.pure,vals] <;> rfl
        change ready n (step (.active (frame bs c hp (.ptr i::xs))))
        rw [z]
        exact pendingOK (by rw [List.append_assoc]; exact g)

theorem staticNoCopies (plan : Scheduled p) (ok : plainProgram p = true) (n : Nat) :
    NoCopies p n := by
  intro j lt cp
  have advanceReady : ∀ s, ready j s → ready 0 (run j s) := by
    clear cp lt
    induction j with
    | zero => exact fun _ e => e
    | succ j ih => exact fun _ e => ih _ (readyStep e)
  obtain ⟨entry,blocks⟩ := (Bool.and_eq_true ..).mp ok
  have h := advanceReady (init p)
    ⟨blocks,_,⟨rfl,rfl,rfl,empty⟩,plan j,entry,rfl,by simp⟩
  generalize run j _ = s at cp h
  cases s with
  | failed | done => contradiction
  | active f =>
    obtain ⟨_,c,⟨_,_,st,_⟩,_,_,slotsOK,_⟩ := h
    obtain ⟨idx,_,_,_,_,atIdx⟩ := cp
    rw [st] at atIdx
    have bad := List.all_eq_true.mp slotsOK _ (List.mem_of_getElem? atIdx)
    contradiction

theorem staticChecked {d t ty r} (gen : generate d t ty = some r)
    (ok : plainProgram r.lower.program = true) (n : Nat) :
    let p := r.lower.program
    let s := run n (init p)
    fastRun (fun _ => true) p n = s ∧
      ∀ i b, cell (heapOf s) i = some b →
        b.refs = none ∧ incoming (heapOf s) (roots s) i = 1 := by
  have plan := (safe gen).1.2.2.2.1
  have nc := staticNoCopies plan ok n
  refine ⟨directRun plan nc,fun i b e => ?_⟩
  have exclusive := (prefix_iff plan n).mpr nc n (by omega) i b e id
  exact ⟨exclusive,ownership plan rfl e exclusive⟩

#print axioms checked
#print axioms release_iff
#print axioms prefix_iff
#print axioms staticChecked

-- The existing plain-code proof also excludes any reusable root,
-- even before the first load.
theorem noReuseRoot {c : Config} (ok : plainProgram p = true)
    (tr : Trace p.blocks ⟨[],[],p.entry⟩ c) (x : Slot) (mem : x ∈ c.stack) :
    x.mode ≠ reuse := by
  obtain ⟨entry,blocks⟩ := Bool.and_eq_true _ _ |>.mp ok
  have go : ∀ {c d}, Trace p.blocks c d → clean c → clean d := by
    intro c d q
    induction q with
    | nil => exact id
    | cons r _ ih => exact fun h => ih (cleanRule blocks r h)
  have fin := go tr ⟨entry,by simp [slots],by simp⟩
  simpa using List.all_eq_true.mp fin.2.1 x mem

end Instructions
