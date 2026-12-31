import Yuta.Ownership.JointClosure

/-! A declarative live derivation suffices to obtain a runnable function.
Only the term and signature are computational inputs. The sparse bill,
readiness and the relation to the reference semantics are proof data. -/
namespace AutoRegion.Joint.Closure.Realize
open Yuta.Term Surface.Machine Yuta.Admission Emission.Closure
variable {D : Fams} {t a : Expr} {u : Uses}

/-- A generated function may forward a slot or capture its environment.
The choice of operation cannot depend on the numerical addresses. -/
def relocate (ρ : Ptr → Ptr) : Layer Fn → Layer Fn
  | .ret p => .ret (ρ p)
  | .close g b => .close (g.map ρ) b
  | x => x

def Uniform (f : Fn) : Prop :=
  ∀ ρ : Ptr → Ptr, ρ none = none → ∀ g,
    f.apply (g.map ρ) = relocate ρ (f.apply g)

def returns : Layer Fn → Bool
  | .ret _ => true
  | _ => false

/-- These two observable laws hold even on open terms, before any
choice of initial heap or environment. -/
theorem behavior {d s l f} (gen : Generates ops d s l t f) :
    Uniform f ∧ ∀ g h, returns (f.apply g) = returns (f.apply h) := by
  cases gen <;> try exact ⟨fun _ _ _ => rfl,fun _ _ => rfl⟩
  case slot i =>
    split
    · refine ⟨?_,fun _ _ => rfl⟩
      intro ρ zero g
      simp only [ops,Fn.apply,relocate,List.getElem?_map]
      cases g[i]? <;> simp [zero]
    · exact ⟨fun _ zero _ => congrArg Layer.ret zero.symm,fun _ _ => rfl⟩
  all_goals exact ⟨fun _ zero _ => congrArg Layer.ret zero.symm,fun _ _ => rfl⟩

theorem uniform (c : Code) : Uniform (compile c) := by
  intro ρ zero g
  cases c with
  | slot i =>
    simp only [compile,Emission.model,ops,Fn.apply,relocate,List.getElem?_map]
    cases g[i]? <;> simp [zero]
  | call f x => cases f <;> simp only [compile,Emission.model,ops,Fn.apply,relocate] <;> rfl
  | _ => simp [compile,Emission.model,ops,Fn.apply,relocate,zero]

theorem stored {s : Store} {i : Nat} {g : List Ptr} {f : Fn}
    (hit : (s.map pack)[i]? = some (Cell.fn g f)) : Uniform f := by
  rw [Array.getElem?_map] at hit
  obtain ⟨b,_,e⟩ := Option.map_eq_some_iff.mp hit
  cases b <;> simp [pack] at e
  obtain ⟨_,rfl⟩ := e
  exact uniform _

abbrev LiveDerivation (D : Fams) (t : Expr) (u : Uses) :=
  (∃ A, Yuta.Typing.Types D.sig [] (({} : Scope).at_ t) A) ∧ Admit D {} true t u

theorem issued (ok : Yuta.Typing.Ready D.sig) (h : LiveDerivation D t u) :
    ∃ q, Direct.issue ok .empty t = .ok q ∧ q.cost.den = u := by
  apply (CheckedEmission.issueBill ok (Yuta.Admission.walk ok .empty t)).mp
  exact (Walk.bill_iff _).mpr h


def Realizes (ok : Yuta.Typing.Ready D.sig) (t : Expr) (u : Uses) (p : Program D t) : Prop :=
  ∃ q, Direct.issue ok .empty t = .ok q ∧ q.cost.den = u ∧ p = build ok q ∧
    Safe q (Program.execute p) ∧ Uniform p.entryFn ∧
    ∀ (i : Nat) g f, (Program.execute p).2[i]? = some (Cell.fn g f) → Uniform f

/-- A stored derivation already has the executable projection. This
path never calls the checker again. -/
def fromIssued (ok : Yuta.Typing.Ready D.sig) (q : Issued D {} t) :
    {p : Program D t // Safe q (Program.execute p) ∧ Uniform p.entryFn} :=
  ⟨build ok q,by
    constructor
    · exact preservation ok q
    · exact (behavior (generated q)).1⟩

theorem realizes (ok : Yuta.Typing.Ready D.sig) (q : Issued D {} t)
    (hit : Direct.issue ok .empty t = .ok q) (cost : q.cost.den = u) :
    Realizes ok t u (build ok q) := by
  have safe : Safe q (Program.execute (build ok q)) := (fromIssued ok q).property.1
  refine ⟨q,hit,cost,rfl,safe,(fromIssued ok q).property.2,?_⟩
  obtain ⟨s,_,e,_⟩ := safe
  intro i g f h
  rw [e] at h
  exact stored h

/-- The error arm is unreachable for a derivation. Use the existing
checker projection once, keeping the issuance witness entirely in Prop. -/
def constructLive (ok : Yuta.Typing.Ready D.sig) (h : LiveDerivation D t u) :
    {p : Program D t // Realizes ok t u p} :=
  match hit : CheckedEmission.checkWith ok t (build ok) with
  | .ok p => ⟨p,by
      obtain ⟨q,eq,cost⟩ := issued ok h
      rw [CheckedEmission.checkWith_eq,eq] at hit
      cases hit
      exact realizes ok q eq cost⟩
  | .error _ => False.elim (by
      obtain ⟨q,eq,_⟩ := issued ok h
      rw [CheckedEmission.checkWith_eq,eq] at hit
      contradiction)

def construct (ok : Yuta.Typing.Ready D.sig) (h : TermOK D {} t a u) :=
  constructLive (t := t) (u := u) ok ⟨⟨_,h.typed⟩,h.admit⟩

theorem unique (ok : Yuta.Typing.Ready D.sig) {p r : Program D t} {v}
    (x : Realizes ok t u p) (y : Realizes ok t v r) : p = r ∧ u = v := by
  obtain ⟨q,h,rfl,rfl,_⟩ := x
  obtain ⟨z,k,rfl,rfl,_⟩ := y
  rw [h] at k
  cases k
  exact ⟨rfl,rfl⟩

theorem exact_domain (ok : Yuta.Typing.Ready D.sig) :
    (∃ p, Realizes ok t u p) ↔
    (∃ A, Yuta.Typing.Types D.sig [] (({} : Scope).at_ t) A) ∧ Admit D {} true t u := by
  constructor
  · rintro ⟨_,q,_,rfl,_⟩
    exact ⟨⟨_,q.typed⟩,q.admit⟩
  · intro deriv
    exact ⟨_,(constructLive ok deriv).property⟩

#print axioms construct
#print axioms exact_domain


theorem same (ok : Yuta.Typing.Ready D.sig) (h : TermOK D {} t a u)
    (q : Issued D {} t) (hit : Direct.issue ok .empty t = .ok q) :
    (construct ok h).val = (fromIssued ok q).val ∧ q.cost.den = u := by
  obtain ⟨z,e,cost,p,_⟩ := (construct ok h).property
  rw [hit] at e
  cases e
  exact ⟨p,cost⟩

/-- A program cannot manufacture an absolute pointer as a constant. -/
theorem no_literal (i : Nat) :
    ¬ Uniform (.mk fun _ => .ret (some i)) := by
  intro h
  have bad := h (fun _ => none) rfl []
  simp [Fn.apply,relocate] at bad

/-- Address uniformity alone does not characterize the emitter.
Even the choice of instruction cannot depend on the stack length. -/
theorem fixed (c : Code) (g h : List Ptr) :
    returns ((compile c).apply g) = returns ((compile c).apply h) := by
  cases c with
  | call f x => cases f <;> simp [compile,Emission.model,ops,Fn.apply,returns]
  | _ => simp [compile,Emission.model,ops,Fn.apply,returns]

theorem insufficient : ∃ f : Fn, Uniform f ∧ ∀ c, f ≠ compile c := by
  let f := Fn.mk fun g => if g.isEmpty then .ret none else .node "B" 0 []
  refine ⟨f,?_,?_⟩
  · intro ρ e g
    cases g <;> simp [f,Fn.apply,relocate,e]
  · intro c eq
    have bad := fixed c [] [none]
    rw [← eq] at bad
    contradiction

#print axioms same
#print axioms insufficient


section Examples
private def trial (t : Expr) (rebuild := false) : Option Result := do
  let d ← (default : Surface.Kernel).push
    (.data "B" true false ⟨[],[⟨[],[]⟩,⟨[],[]⟩]⟩ none)
  let ok := d.log.tabled.table.2.ready
  let q ← (Depth.check d (d.entry t)).toOption
  if rebuild then
    let p := constructLive (t := d.entry t) (u := q.cost.den) ok ⟨⟨_,q.typed⟩,q.admit⟩
    return Program.execute p.val
  return Program.execute (fromIssued ok q).val

private def bit := Expr.fam "B" []
private def many := YutaUsage.Grant.reuse
private def one := Expr.intro "B" 1 []

#guard match trial (.app (.lam .once lin bit (.var 0)) one) true with
  | some (some i,h) => match h[i]? with
    | some (.node _ 1 []) => true
    | _ => false
  | _ => false
#guard match trial (.app (.lam .once many bit (.lam .many many bit (.var 1))) one) with
  | some (some i,h) => match h[i]? with
    | some (.fn [some p] f) => match f.apply [none,some p] with
      | .ret (some q) => p == q
      | _ => false
    | _ => false
  | _ => false
#guard (trial (.lam .once lin bit one)).isNone
#guard (trial (.var 0)).isNone
-- This term admits an erased use but cannot yield a live certificate.
private def onlyErased : Bool := Id.run do
  let some d := (default : Surface.Kernel).push
    (.data "B" true false ⟨[],[⟨[],[]⟩,⟨[],[]⟩]⟩ none) | return false
  let w := Yuta.Admission.walk d.log.tabled.table.2.ready .empty (d.entry (.lam .once lin bit one))
  return (w.bill false).isSome && (w.bill true).isNone
#guard onlyErased
end Examples
end AutoRegion.Joint.Closure.Realize
