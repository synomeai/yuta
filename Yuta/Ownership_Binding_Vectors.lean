import Yuta.Ownership_Binding_Fundamental

/-! One dependent call with a captured address. The argument allocates
its length in tokens; its result packages the length with a vector.
The callee uses the captured permit, optionally returning it. -/
namespace Binding.Vectors
open Code Yuta.ResourceBalance

abbrev Data := (n : Nat) × Vector Bool n
structure Input where
  captured : Nat
  source : Nat
  data : Data

abbrev Arg (_ : Nat) := Data
abbrev Out (z : Ext Nat Arg) := Vector Bool z.2.1

def debit (a n : Nat) : Event := ⟨a,n,0⟩
def callEvent (refund : Bool) (p : Nat) : Event := ⟨p,1,refund.toNat⟩
def arg : Code Input (Arg ∘ Input.captured) :=
  .act (fun d => debit d.source d.data.1) (.ret Input.data)
def body (refund : Bool) : Code (Ext Nat Arg) Out :=
  .act (fun z => callEvent refund z.1) (.ret fun z => z.2.2)
def fn (refund : Bool) : Code Nat (PiT Arg Out) := .lam (body refund)

/-- The argument inside the new binder is the bound variable, not
the external data expression. The function closes over the outer p. -/
def invoke (refund : Bool) : Code (Ext Nat Arg) Out :=
  .app (A := Arg ∘ Sigma.fst) (B := Out ∘ lift Sigma.fst Arg)
    (sub Sigma.fst (fn refund)) Sigma.snd

def program (refund : Bool) : Code Input (SumT Arg Out ∘ Input.captured) :=
  cut Input.captured arg (invoke refund)


/-- Untyped reference execution. No vector witness, substitution
environment or dependent pair is consulted. -/
def erased (refund : Bool) (p a : Nat) (xs : List Bool) (h : Heap) :
    Option (List Bool × Heap) :=
  (step (debit a xs.length) h).bind fun j =>
    (step (callEvent refund p) j).map fun k => (xs,k)

theorem compiled (refund : Bool) (d : Input) (h : Heap) :
    (eval (program refund) d h).map (fun y => (y.1.2.toList,y.2)) =
    erased refund d.captured d.source d.data.2.toList h := by
  rw [execute]
  have e : plan (program refund) d =
      ⟨⟨d.data,d.data.2⟩,[debit d.source d.data.1,callEvent refund d.captured]⟩ := by
    simp only [program,planCut,invoke,fn,body,arg,plan,natural]
    rfl
  rw [e]
  simp only [force,play,erased,Vector.length_toList]
  cases step (debit d.source d.data.1) h with
  | none => rfl
  | some j =>
    simp only [Option.bind_some]
    cases step (callEvent refund d.captured) j <;> rfl

theorem exactCall (refund : Bool) (d : Input) (h : Heap) :
    (eval (program refund) d h).isSome = true ↔
    d.data.1 ≤ h d.source ∧
      (if d.captured = d.source then d.data.1 else 0) < h d.captured := by
  have e := congrArg Option.isSome (compiled refund d h)
  simp only [Option.isSome_map] at e
  rw [e]
  simp only [erased,Vector.length_toList,step,debit,callEvent]
  by_cases l : d.data.1 ≤ h d.source
  · simp only [l,ite_true,Option.bind_some]
    split <;> split <;> simp_all <;> omega
  · simp [l]

/-- Every observation of the erased list and residual stock agrees.
The observation of failure need not be Boolean. -/
theorem anyClient {R : Type} (refund : Bool) (d : Input) (h : Heap)
    (test : Option (List Bool × Heap) → R) :
    test ((eval (program refund) d h).map (fun y => (y.1.2.toList,y.2))) =
    test (erased refund d.captured d.source d.data.2.toList h) :=
  congrArg test (compiled refund d h)

/-- One closure, arbitrary lengths. Inputs are values supplied afresh.
Each successful invocation is required to return the exact input vector. -/
def calls {p : Nat} (c : PiT Arg Out p) : List Data → Heap → Prop
  | [], _ => True
  | x :: xs, h => ∃ k, force (c x) h = some (x.2,k) ∧ calls c xs k

theorem capacity (refund : Bool) (p : Nat) (xs : List Data) (h : Heap) :
    calls (p := p) (plan (fn refund) p).value xs h ↔
      xs.length = 0 ∨ (0 < h p ∧ (refund = true ∨ xs.length ≤ h p)) := by
  induction xs generalizing h with
  | nil => simp [calls]
  | cons x xs ih =>
    have d (k : Heap) :
        force ((plan (fn refund) p).value x) h = some (x.2,k) ↔
          step (callEvent refund p) h = some k := by
      change (play [callEvent refund p] h).map (fun j => (x.2,j)) = _ ↔ _
      rw [play]
      cases step (callEvent refund p) h <;> simp [play]
    rw [calls]
    simp only [d,ih,List.length_cons,step,callEvent]
    by_cases l : 1 ≤ h p <;> cases refund <;> simp [l,-List.length_eq_zero_iff] <;> omega

theorem reusable (refund : Bool) (p : Nat) (h : Heap) :
    (∀ xs, calls (p := p) (plan (fn refund) p).value xs h) ↔
      0 < h p ∧ refund = true := by
  simp only [capacity]
  constructor
  · intro all
    have e := all (List.replicate (h p + 1) ⟨0,#v[]⟩)
    simp at e
    exact ⟨e.1,e.2.resolve_right (by omega)⟩
  · rintro ⟨l,rfl⟩ xs; exact .inr ⟨l,.inl rfl⟩
end Binding.Vectors
