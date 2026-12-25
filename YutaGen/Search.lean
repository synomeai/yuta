import YutaLang.Resolve

/-! Bounded introduction and assumption search on normalized types.
The checker, not this module, determines whether a candidate is valid. -/
namespace YutaGen
open YutaCore YutaUsage

structure PartialTerm (n : Nat) where
  term : Term n
  left : List (Fin n)

/-- Pass the residual context from the first field to the second. -/
def construct (g : Ctx n) : Nat → Term n → List (Fin n) → List (PartialTerm n)
  | 0, _, _ => []
  | d+1, goal, slots =>
    let vars := slots.filterMap fun i =>
      if lookup g i == goal then some (PartialTerm.mk (.var i) (slots.erase i)) else none
    match goal with
    | .sigma _ _ a b =>
      vars ++ (construct g d a slots).flatMap fun x =>
        (construct g d (inst b x.term) x.left).map fun y =>
          ⟨.pack goal x.term y.term,y.left⟩
    | _ => vars

def needed : Mode → Bool
  | .pass .linear | .pass .erased => true
  | _ => false

-- Eta-expand the selected function to match the surface parameter list.
def eta : {n : Nat} → Term n → Term n → Term n
  | _, .pi k b a t, f => .lam k b a (eta t (.app (wk f) (.var 0)))
  | _, _, f => f

-- The Church selector takes a result type, two identical suspended
-- alternatives, then returns that type. No access to particular reply names.
def alternatives (selector result : Term n) : Option (Term n) := do
  let .pi _ .index (.univ _) rest := selector | none
  let .pi _ (.pass .reuse) yes rest := inst rest result | none
  let .pi _ (.pass .reuse) no out := rest | none
  let .pi .many .index _ body := yes | none
  guard (body == wk result && no == wk yes && out == wk (wk result))
  return yes

def solve : Nat → {n : Nat} → Ctx n → Term n → List (Fin n) → List (Term n)
  | 0, _, _, _, _ => []
  | d+1, _, g, .pi k b a t, slots =>
    let ctx := Ctx.bind g b a
    let rest := slots.map Fin.succ
    let wrap := Term.lam k b a
    if let some branch := alternatives (wk a) t then
      if b == .pass .linear && slots.isEmpty then
        let handlers := solve d ctx branch []
        handlers.flatMap fun yes => handlers.map fun no =>
          wrap (eta t (.app (.app (.app (.var 0) t) yes) no))
      else []
    else if let .sigma l r x y := a then
      if b == .pass .linear && needed l && needed r then
        let inner := Ctx.bind (Ctx.bind ctx l (wk x)) r (ren (up Fin.succ) y)
        let resources := (rest.map fun i => i.succ.succ) ++ [1,0]
        (solve d inner (wk (wk t)) resources).map fun z =>
          wrap (.split (.var 0) (wk t) z)
      else []
    else
      (solve d ctx t (if needed b then rest ++ [0] else rest)).map wrap
  | d+1, _, g, goal, slots =>
    (construct g (d+1) goal slots).filterMap fun x =>
      if x.left.isEmpty then some x.term else none

def candidates (fuel : Nat) (ty : Term 0) : Except String (List (Term 0)) := do
  let nf ← (YutaCheck.norm fuel ty).mapError reprStr
  return solve 32 .nil nf.val []

end YutaGen
