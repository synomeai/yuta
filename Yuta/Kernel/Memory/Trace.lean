import Yuta.Kernel.Memory.Safety

/-! A finite derivation of stack effects gives a terminating machine run.
Queued releases take no source instructions and terminate separately. -/
namespace Yuta.Memory.Model


inductive Trace (bs : List (List Op)) : Config → Config → Prop where
  | nil : Trace bs c c
  | cons : Rule bs c d → Trace bs d e → Trace bs c e

variable {bs : List (List Op)} {c d e : Config} {h : Heap}

theorem Trace.trans (x : Trace bs c d) (y : Trace bs d e) : Trace bs c e := by
  induction x with
  | nil => exact y
  | cons r _ ih => exact .cons r (ih y)

theorem Trace.plan (x : Trace bs c d) (endPlan : ∀ n, Plan bs n d) :
    ∀ n, Plan bs n c := by
  induction x with
  | nil => exact endPlan
  | cons r _ ih =>
    intro n
    cases n with
    | zero => exact .zero
    | succ n => exact .next r (ih endPlan n)

def mass (h : Heap) := (h.map fun x => (x.map count).getD 0).sum

theorem mass_set {i b} (atBox : h[i]? = some (some b)) (x : Option Box) :
    mass (h.set i x) + count b = mass h + (x.map count).getD 0 := by
  induction h generalizing i with
  | nil => simp at atBox
  | cons y ys ih =>
    cases i with
    | zero => simp at atBox; subst y; simp [mass]; omega
    | succ i =>
      have p := ih (i := i) (by simpa using atBox)
      simp [mass] at p ⊢
      omega

theorem release_less {i t last} (ok : release h i = .ok (t,last)) : mass t < mass h := by
  unfold release at ok
  cases z : h[i]? with
  | none => simp [z,throw] at ok
  | some o =>
    cases o with
    | none => simp [z,throw] at ok
    | some b =>
      rw [z] at ok
      have q := mass_set z
      cases n : b.refs with
      | none =>
        simp [n,pure,Except.pure] at ok
        obtain ⟨rfl,_⟩ := ok
        have p := q none
        simp [count,n] at p
        omega
      | some k =>
        match k with
        | 0 => simp [n,throw] at ok
        | 1 =>
          simp [n,pure,Except.pure] at ok
          obtain ⟨rfl,_⟩ := ok
          have p := q none
          simp [count,n] at p
          omega
        | k+2 =>
          simp [n,pure,Except.pure] at ok
          obtain ⟨rfl,_⟩ := ok
          have p := q (some {b with refs := some (k+1)})
          simp [count,n] at p
          omega

theorem drain (bs : List (List Op)) (c : Config) (h : Heap) (ps : List Value)
    (l : Ledger c.history h (ps ++ vals c.stack)) :
    ∃ n t, run n (.active (frame bs c h ps)) = .active (frame bs c t) ∧
      Ledger c.history t (vals c.stack) := by
  cases hps : ps with
  | nil => rw [hps] at l; exact ⟨0,h,rfl,l⟩
  | cons v xs =>
    rw [hps] at l
    cases v with
    | unit | moved =>
      obtain ⟨n,t,p,q⟩ := drain bs c h xs (l.change (by simp))
      exact ⟨n+1,t,p,q⟩
    | ptr i =>
      obtain ⟨b,e⟩ := l.live (List.mem_cons_self ..)
      obtain ⟨t,last,f,g,_⟩ := l.remove e
      have z : step (.active (frame bs c h (.ptr i::xs))) =
          .active (frame bs c t ((if last then vals b.fields else []) ++ xs)) := by
        cases last <;> simp [frame,step,advance,advanceWith,f,read,getCell e,bind,Except.bind,
          pure,Except.pure,vals] <;> rfl
      have lt := release_less f
      obtain ⟨n,t',p,q⟩ := drain bs c t ((if last then vals b.fields else []) ++ xs)
        (by rw [List.append_assoc]; exact g)
      exact ⟨n+1,t',by rw [run,z,p],q⟩
termination_by (mass h,ps.length)
decreasing_by
  all_goals first | exact Prod.Lex.left _ _ lt | apply Prod.Lex.right; simp_all

theorem run_add (m n : Nat) (s : State) : run (m+n) s = run n (run m s) := by
  induction m generalizing s with
  | zero => simp [run]
  | succ m ih => rw [Nat.succ_add,run,run,ih]

theorem Trace.realize (x : Trace bs c d) (l : Ledger c.history h (vals c.stack)) :
    ∃ n t, run n (.active (frame bs c h)) = .active (frame bs d t) ∧
      Ledger d.history t (vals d.stack) := by
  induction x generalizing h with
  | nil => exact ⟨0,_,rfl,l⟩
  | @cons c d e r _ ih =>
    obtain ⟨⟨blocks,code,stack,h',ps⟩,p,eq,z,w,k⟩ := r.run l
    dsimp only at eq z w k
    subst blocks code stack
    obtain ⟨m,t',j,q⟩ := drain bs d h' ps k
    obtain ⟨n,t'',f,v⟩ := ih q
    refine ⟨m+n+1,t'',?_,v⟩
    rw [run,p,run_add]
    change run n (run m (.active (frame bs d h' ps))) = _
    rw [j,f]

def Finishes (p : Program) (a : History) (v : Value) :=
  Trace p.blocks ⟨[],[],p.entry⟩ ⟨a,[⟨linear,v⟩],[]⟩

theorem Finishes.scheduled {p a v} (x : Finishes p a v) : Scheduled p :=
  Trace.plan x (fun _ => .done)

theorem Finishes.terminates {p a v} (x : Finishes p a v) :
    ∃ n h, run n (init p) = .done h v ∧ Ledger a h [v] := by
  obtain ⟨n,t,q,l⟩ := Trace.realize x empty
  refine ⟨n+1,t,?_,l⟩
  rw [run_add]
  change run 1 (run n (.active (frame p.blocks ⟨[],[],p.entry⟩ []))) = _
  rw [q]
  rfl
end Yuta.Memory.Model
