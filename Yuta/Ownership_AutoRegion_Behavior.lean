import Yuta.Ownership_AutoRegion_Realize

namespace AutoRegion.Joint.Closure.Behavior
open Yuta.Term Yuta.Admission Surface.Machine Emission.Closure
variable {D : Fams} {t : Expr}

def Matches (D : Fams) (t : Expr) (f : Fn) :=
  ∃ u, Realize.LiveDerivation D t u ∧
    Generates ops D.sig ({} : Scope) [] t f

theorem characterization (ok : Yuta.Typing.Ready D.sig) (f : Fn) :
    Matches D t f ↔ ∃ q, Direct.issue ok .empty t = .ok q ∧ f = emit q := by
  constructor
  · rintro ⟨u,d,e⟩
    obtain ⟨q,hit,_⟩ := Realize.issued ok d
    exact ⟨q,hit,e.unique (generated q)⟩
  · rintro ⟨q,_,rfl⟩
    exact ⟨q.cost.den,⟨⟨_,q.typed⟩,q.admit⟩,generated q⟩


/-- Even all bounded observations from the closed entry, on every heap,
miss deviations on a nonempty environment. -/
theorem blind (ok : Yuta.Typing.Ready D.sig) {f : Fn} (good : Matches D t f) :
    ∃ b, (∀ n h, Driver.bounded layer n (.term [] b h) = Driver.bounded layer n (.term [] f h)) ∧
      ¬ ∃ D' t', Matches D' t' b := by
  obtain ⟨q,_,rfl⟩ := (characterization ok _).mp good
  let z := (emit q).apply []
  let b := Fn.mk fun g => if g.isEmpty then z else
    if Realize.returns z then .node "X" 0 [] else .ret none
  refine ⟨b,?_,?_⟩
  · intro n h
    cases n with
    | zero => rfl
    | succ i => simp only [Driver.bounded,layer,b,Fn.apply,List.isEmpty_nil,ite_true,z]
  · rintro ⟨_,_,_,_,gen⟩
    have fix := (Realize.behavior gen).2 [] [none]
    change Realize.returns z = Realize.returns
      (if Realize.returns z then .node "X" 0 [] else .ret none) at fix
    cases e : Realize.returns z <;> rw [e] at fix <;> contradiction

theorem realization (ok : Yuta.Typing.Ready D.sig) (f : Fn) :
    Matches D t f ↔ ∃ u, ∃ p : IssuedRun.Runnable D t, Realize.Realizes ok t u p ∧ p.val.emit = f := by
  rw [characterization ok]
  constructor
  · rintro ⟨q,hit,rfl⟩
    exact ⟨_,_,Realize.realizes ok q hit rfl,rfl⟩
  · rintro ⟨_,_,⟨q,hit,_,rfl,_⟩,rfl⟩
    exact ⟨q,hit,rfl⟩

theorem safety (ok : Yuta.Typing.Ready D.sig) {f : Fn} (good : Matches D t f) :
    ∃ p : IssuedRun.Runnable D t, p.val.emit = f ∧ ∃ q : Issued D {} t, Safe q (IssuedRun.execute ok p) := by
  obtain ⟨_,p,⟨q,_,_,_,safe,_⟩,e⟩ := (realization ok _).mp good
  exact ⟨p,e,q,safe⟩

#print axioms characterization
#print axioms blind
#print axioms safety

/-- No predicate invariant under closed executions can recognize the
image at any inhabited source term. -/
theorem no_black_box (ok : Yuta.Typing.Ready D.sig) {f : Fn} (good : Matches D t f)
    (P : Fn → Prop)
    (invariant : ∀ u v, (∀ n h, Driver.bounded layer n (.term [] u h) = Driver.bounded layer n (.term [] v h)) → P u → P v) :
    ¬ ∀ v, P v ↔ Matches D t v := by
  intro iff
  obtain ⟨b,e,never⟩ := blind ok good
  exact never ⟨D,t,(iff b).mp (invariant f b (fun n h => (e n h).symm) ((iff f).mpr good))⟩

#print axioms no_black_box
end AutoRegion.Joint.Closure.Behavior
