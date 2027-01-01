import Yuta.Kernel_EvaluationUnification
import Yuta.Kernel_EnvironmentNormalization
import Yuta.Kernel_ResourceReduction

namespace Yuta.EvaluationModel.ResidualExchange
open Yuta.Term Yuta.Term.Expr

-- C is a joint assignment still visible to the client. W is private evidence.
-- R includes every check required of the assembled candidate.
def feasible {C W : Type} (R : C → W → Prop) (c : C) := ∃ w, R c w

def meets {C W : Type} (R : C → W → Prop) (P : C → Prop) :=
  ∃ c, P c ∧ feasible R c

-- Re-synthesis may change both the witness and its representation.
theorem preserve {C W V : Type} (R : C → W → Prop) (S : C → V → Prop) :
    (∀ P, meets R P → meets S P) ↔
    ∀ c, feasible R c → feasible S c := by
  constructor
  · intro h c hc
    obtain ⟨d,hd,ok⟩ := h (fun d => d = c) ⟨c,rfl,hc⟩
    exact hd ▸ ok
  · rintro h P ⟨c,hc,ok⟩
    exact ⟨c,hc,h c ok⟩

-- Fixing a witness is strictly stronger than allowing a new one.
theorem reuse {C W : Type} {R S : C → W → Prop}
    (h : ∀ c w, R c w → S c w) : ∀ P, meets R P → meets S P :=
  (preserve R S).mpr fun c ⟨w,hw⟩ => ⟨w,h c w hw⟩

theorem strict :
    let R := fun (_ : Unit) (w : Bool) => w = false
    let S := fun (_ : Unit) (w : Bool) => w = true
    (∀ P, meets R P → meets S P) ∧ ¬ (∀ c w, R c w → S c w) := by
  dsimp
  exact ⟨(preserve _ _).mpr fun _ _ => ⟨true,rfl⟩,fun h => by cases h () false rfl⟩

-- Even knowing both projections exactly cannot distinguish these two graphs.
def graph (f : Bool → Bool) (c : Bool × Bool) (w : Bool) :=
  f c.1 = c.2 ∧ w = c.2

theorem lostCorrelation :
    (∀ x, (∃ y, feasible (graph id) (x,y)) ↔ (∃ y, feasible (graph (!·)) (x,y))) ∧
    (∀ y, (∃ x, feasible (graph id) (x,y)) ↔ (∃ x, feasible (graph (!·)) (x,y))) ∧
    ¬ (∀ P, meets (graph id) P → meets (graph (!·)) P) := by
  refine ⟨?_,?_,?_⟩
  · exact fun x => ⟨fun _ => ⟨!x,!x,rfl,rfl⟩,fun _ => ⟨x,x,rfl,rfl⟩⟩
  · intro y
    cases y <;> simp [feasible,graph]
  · intro h
    obtain ⟨_,bad,_⟩ := (preserve _ _).mp h (false,false) ⟨false,rfl,rfl⟩
    cases bad

-- Generate dependent candidates, with no knowledge of the selected operation's body.
def bit := fam "B" []
def val (b : Bool) := intro "B" (if b then 1 else 0) []
def completions (inspect : Bool → Expr → E Info) (seen : List Expr)
    (law : Binder) (pool : List Expr) :=
  pool.filter fun e => (checkArgsFrom inspect true seen [law] [e]).isOk

theorem generated (inspect : Bool → Expr → E Info) (seen : List Expr)
    (law : Binder) (pool : List Expr) (e : Expr) :
    e ∈ completions inspect seen law pool ↔
    e ∈ pool ∧ ∃ u, checkArgsFrom inspect true seen [law] [e] = .ok u := by
  unfold completions
  rw [List.mem_filter]
  cases checkArgsFrom inspect true seen [law] [e] <;> simp [Except.isOk, Except.toBool]

#print axioms generated

def trial : E Unit := do
  let d ← equality (← declareData {} "B" ⟨[],List.replicate 2 ⟨[],[]⟩⟩) "EqB" bit
  let fn := pi .once lin bit bit
  let inspect := fun live => infer d 511 live []
  let field : Binder := ⟨lin,bit⟩
  let law := Binder.index (fam "EqB" [app (.var 2) (.var 1),.var 0])
  let fields := [Binder.index fn,field,field,law]
  for a in [false,true] do
    for b in [false,true] do
      let f := lam .once lin bit (elim "B" [[],[]] (lam .many .index bit bit)
        [val a,val b] (.var 0))
      discard <| Request.fill ⟨[],fn⟩ d f
      let mut hits := []
      for x in [false,true] do
        for y in [false,true] do
          let pool := [false,true].map fun w => reflAt "EqB" (val w)
          let found := completions inspect [val y,val x,f] law pool
          let expected := if (if x then b else a) == y then [reflAt "EqB" (val y)] else []
          unless found == expected do throw "wrong generated evidence"
          for w in [false,true] do
            let e := reflAt "EqB" (val w)
            let full := checkArgs inspect true fields [f,val x,val y,e]
            let rest := checkArgsFrom inspect true [val y,val x,f] [law] [e]
            if (if x then b else a) == y && w == y then
              discard <| full
              discard <| rest
              hits := (x,y)::hits
            else
              reject "full" "type mismatch" full
              reject "residual" "type mismatch" rest
      unless hits == [(true,b),(false,a)] do throw "wrong completion set"

#eval show IO Unit from do
  IO.ofExcept trial
  IO.println "UK2: 4 operations × 8 assignments, full and residual checks passed"

#print axioms preserve
#print axioms reuse
#print axioms strict
#print axioms lostCorrelation
end Yuta.EvaluationModel.ResidualExchange
