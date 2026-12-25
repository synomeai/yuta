import research.CSZ.Z4Core
import research.CSZ.Z1
import research.Requirement

namespace Z4
open YutaCore YutaUsage ModuleBoundary YutaRun YutaRun.Binding YutaRun.Meaning

theorem exchange {I I' J : Interface} {g g' d : List Value} {a : Code}
    {t A : Term J.n} {p : Plan J.n} (f : Component I J) (f' : Component I' J)
    (sf : Supplies f g d) (sf' : Supplies f' g' d)
    (chk : Accepted J.ctx t A p) (e : emit p = some a) :
    ∃ c c', emit (p.replace f.plan) = some c ∧ emit (p.replace f'.plan) = some c' ∧
      Agrees (Runs g c) (Runs g' c') := by
  obtain ⟨c,h,l⟩ := inline_one e chk.silent sf
  obtain ⟨c',h',r⟩ := inline_one e chk.silent sf'
  exact ⟨c,c',h,h',Agrees.chain ⟨l.2,l.1⟩ r⟩

-- E4: even one output column can conceal the order of a pair.
theorem pairOrder :
    Plan.columns (row (Z1.plan 0 1)) = Plan.columns (row (Z1.plan 1 0)) ∧
    Z1.KeepsOrder (Z1.plan 0 1) ∧ ¬ Z1.KeepsOrder (Z1.plan 1 0) :=
  ⟨by funext i _; exact congrFun Z1.demandEq i, Z1.contrast⟩

namespace Loan
open UsageTrace
-- E6: two outstanding loans. Only the final write is live.
def step : Rules 3 (Bool × Bool) := fun i _ s =>
  if i = 0 then (if s.1 then some (false,s.2) else none)
  else if i = 1 then (if s.2 then some (s.1,false) else none)
  else if s.1 || s.2 then none else some s

def good : Word 3 := [(0,false),(1,false),(2,true)]
def bad : Word 3 := [(0,false),(2,true),(1,false)]
def legal (w : Word 3) := execute step w (true,true) = some (false,false)

theorem collision : record good = record bad ∧ visible good = visible bad ∧
    legal good ∧ ¬ legal bad := by
  refine ⟨?_,rfl,rfl,by intro h; cases h⟩
  have h : Obligation.Balance good [] bad := List.Perm.cons _ (List.Perm.swap _ _ _)
  exact (Obligation.aggregate h).trans
    (Obligation.aggregate (show Obligation.Balance bad [] bad from .refl _)).symm

theorem insufficient : ¬ ∃ test : Demand 3 → List (Fin 3) → Prop,
    ∀ w, legal w ↔ test (record w) (visible w) := by
  rintro ⟨test,h⟩
  obtain ⟨r,v,x,y⟩ := collision
  apply y
  apply (h bad).mpr
  rw [← r,← v]
  exact (h good).mp x
end Loan

-- E9: on old reachable bytes the new decoder must implement the old inverse.
theorem compatible {A B : Type} (old new : A → B) (decode : B → A)
    (right : ∀ b, new (decode b) = b) (left : ∀ a, decode (new a) = a) :
    (∀ a, decode (old a) = a) ↔ old = new := by
  constructor
  · intro h; funext a
    exact (right (old a)).symm.trans (congrArg new (h a))
  · rintro rfl; exact left

-- Redundant encodings need not coincide.
theorem redundant :
    let old := fun a : Bool => (a,false)
    let new := fun a : Bool => (a,true)
    old ≠ new ∧ ∀ a, (old a).1 = a ∧ (new a).1 = a := by
  exact ⟨(fun h => by cases congrFun h true),fun _ => ⟨rfl,rfl⟩⟩

#print axioms exchange
#print axioms Loan.insufficient
end Z4

namespace Z4
-- One stateful producer. A pair of reads from a cached output vs two calls.
def share {S A : Type} (p : S → A × S) (s : S) :=
  let (x,t) := p s
  ((x,x),t)
def twice {S A : Type} (p : S → A × S) (s : S) :=
  let (x,t) := p s
  let (y,u) := p t
  ((x,y),u)

theorem sharing {S A : Type} (p : S → A × S) :
    share p = twice p ↔ ∀ s, p (p s).2 = p s := by
  constructor
  · intro h s
    exact (congrArg (fun z => (z.1.2,z.2)) (congrFun h s)).symm
  · intro h
    funext s
    simp only [share,twice,h s]

theorem counter : share (fun n : Nat => (n,n+1)) 0 = ((0,0),1) ∧
    twice (fun n : Nat => (n,n+1)) 0 = ((0,1),2) := ⟨rfl,rfl⟩

theorem discard {S A : Type} (p : S → A × S) :
    (fun s => (p s).2) = id ↔ ∀ s, (p s).2 = s :=
  ⟨fun h s => congrFun h s, fun h => funext h⟩
end Z4
