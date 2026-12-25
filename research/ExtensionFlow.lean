import Tests.Case

namespace ExtFlow
open YutaCore YutaUsage ModuleBoundary YutaRun

-- B2.2d. Control inputs are supplied separately. Each edge carries
-- a checked substitution for the whole frame (not individual values).
-- Different outgoing edges have a common interface before the join.
inductive Route : Interface → Interface → Nat → Type where
  | done : Route I I 0
  | step : Component I J → Component I J → Route J O n → Route I O (n+1)

variable {I J O : Interface} {n : Nat}

def follow {I O : Interface} {n : Nat} : Route I O n → (Fin n → Bool) → Component I O
  | .done, _ => ident _
  | .step a b k, v => chain (if v 0 then a else b) (follow k (v ∘ Fin.succ))

structure Checked (I : Interface) where
  term : Term I.n
  ty : Term I.n
  plan : Plan I.n
  ok : Accepted I.ctx term ty plan

def expand (c : Component I O) (p : Checked O) : Checked I :=
  ⟨sub c.term p.term,sub c.term p.ty,p.plan.replace c.plan,c.fill p.ok⟩

-- Extension composition: expanding after linking is identical to
-- linking an expanded client, including the executable projection.
theorem stages (a : Component I J) (b : Component J O) (p : Checked O) :
    expand (chain a b) p = expand a (expand b p) := by
  simp only [expand,chain,sub_sub,Plan.replace_comp]

theorem every (r : Route I O n) (p : Checked O) (v : Fin n → Bool) :
    Budget I.ctx (act (Plan.columns (follow r v).plan) p.plan.demand) := by
  rw [← Plan.replaceDemand]
  exact (expand (follow r v) p).ok.budget

theorem exact (r : Route I O n) (p : Checked O) (i : Fin I.n)
    (linear : (modes I.ctx i).low = (modes I.ctx i).weight) (v : Fin n → Bool) :
    (expand (follow r v) p).plan.demand i = (modes I.ctx i).weight :=
  (expand (follow r v) p).ok.exact i linear

-- B2.2e. Recheck an independently supplied elaboration. Witnesses
-- determine the same type class, plan, demand, and emitted code.
theorem replay {x y : Checked I} (e : x.term = y.term) :
    Join x.ty y.ty ∧ x.plan = y.plan ∧ x.plan.demand = y.plan.demand ∧
    emit x.plan = emit y.plan := by
  have h := x.ok.unique (show Accepted I.ctx x.term y.ty y.plan from e.symm ▸ y.ok)
  exact ⟨h.1,h.2.2,h.2.1,congrArg emit h.2.2⟩

-- Run two independent swaps over two linear slots; all paths share
-- a single packing continuation. A duplicated alias fails at its edge.
def trial : E Bool := do
  let lin := Mode.pass .linear
  let g := Ctx.bind (.bind (Family.params 1) lin (.var 0)) lin (.var 1)
  let w ← (YutaCheck.context 32 g).mapError reprStr
  let face : Interface := ⟨3,g,w.down.1,w.down.2⟩
  let swap ← (ModuleBoundary.certify 32 face face
    (fun i => if i == 0 then .var 1 else if i == 1 then .var 0 else .var 2)).mapError reprStr
  let .error (.checker (.rejected .budget)) := ModuleBoundary.certify 32 face face
    (fun i => if i == 2 then .var 2 else .var 0) | throw "alias"
  let r := Route.step swap (ident face) (.step (ident face) swap .done)
  let ty := Tests.Case.pairA 2
  let src : Term 3 := .pack ty (.var 0) (.var 1)
  let ⟨q,ok⟩ ← (YutaCheck.certify 32 g src ty).mapError reprStr
  let p : Checked face := ⟨src,ty,q,ok⟩
  for a in [false,true] do
    for b in [false,true] do
      let c := expand (follow r (fun j => if j == 0 then a else b)) p
      let ⟨u,_⟩ ← (YutaCheck.certify 32 g c.term c.ty).mapError reprStr
      unless u == c.plan do throw "plan"
      let some code := emit c.plan | throw "emit"
      let .pair (.atom _ x) (.atom _ y) ← eval 32 [.atom .left 7,.atom .right 9,.absent] code
        | throw "shape"
      unless (x,y) == (if a == b then (9,7) else (7,9)) do throw "order"
  -- Identical type and exact two-channel demand do not imply equal code.
  let q' := (expand swap p).plan
  return emit q != emit q' && (List.finRange 3).all fun i =>
    (List.finRange 2).all fun j => (q.demand i).get j == (q'.demand i).get j

#guard trial.toOption == some true

-- Erasure loses logical consumption: identical emitted programs
-- can require different erased linear variables.
def hide (i : Fin 3) : Plan 3 := .pack (.pass .erased) (.pass .linear) (.var i) (.var 2)
#guard emit (hide 0) == emit (hide 1)
#guard ((hide 0).demand 0).get 0 != ((hide 1).demand 0).get 0


-- The distinction also occurs for accepted terms under the SAME
-- context and type, with two erased linear fields consumed once each.
def eraseTrial : E Bool := do
  let er := Mode.pass .erased
  let g := Ctx.bind (.bind (.bind (Family.params 1) er (.var 0)) er (.var 1))
    (.pass .linear) (.var 2)
  let ty : Term 4 := .sigma er er (.var 3) (.var 4)
  let inner := ty
  let res : Term 4 := .sigma (.pass .linear) (.pass .linear) inner (.var 4)
  let make := fun (i j : Fin 4) => Term.pack res (.pack ty (.var i) (.var j)) (.var 0)
  let ⟨x,_⟩ ← (YutaCheck.certify 32 g (make 1 2) res).mapError reprStr
  let ⟨y,_⟩ ← (YutaCheck.certify 32 g (make 2 1) res).mapError reprStr
  return (emit x).isSome && emit x == emit y && x != y

#guard eraseTrial.toOption == some true
end ExtFlow
