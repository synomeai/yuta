import Yuta.Kernel.UK2.Sharing
import Yuta.Kernel.UK2.Expansion

/-! 共有されている大きな項だけをまとめて比較する。比較の結果は構造の比較と等しい。 -/
namespace Surface.Reread.BodyComparison
open UK2

-- Count leaves, so a long unary spine alone never triggers interning.
-- Stop when the unboxed counter reaches zero.
mutual
private def probe (b : UInt32) (t : @& Expr) : UInt32 :=
  if b == 0 then 0 else
  match t with
  | .var _ | .global _ | .univ _ => b - 1
  | .pi _ _ a t | .lam _ _ a t | .sigma _ _ a t | .app a t => probe (probe b a) t
  | .pack a x y | .split a x y => probe (probe (probe b a) x) y
  | .fam _ [x] | .intro _ _ [x] => probe b x
  | .fam _ xs | .intro _ _ xs => probeList b xs
  | .elim _ _ m bs x => probe (probeList (probe b m) bs) x
private def probeList (b : UInt32) (xs : @& List Expr) : UInt32 :=
  if b == 0 then 0 else
  match xs with
  | [] => b - 1
  | [x] => probe b x
  | x::xs => probeList (probe b x) xs
end

-- Only the choice of comparison may depend on ownership. Ignore the root
-- itself, since the caller already holds it.
private def Hint := Quot (fun _ _ : Bool => True)
private def hint (b : Bool) : Hint := Quot.mk _ b
private instance : Subsingleton Hint where
  allEq := by
    intro x y
    induction x using Quot.ind
    induction y using Quot.ind
    exact Quot.sound trivial

@[inline] private def choose {α : Type} [Subsingleton α] (h : Hint) (f : Bool → α) :=
  Quot.lift f (fun _ _ _ => Subsingleton.elim ..) h

@[inline] private def more (h : Hint) (k : Unit → Hint) :=
  choose h fun found => if found then h else k ()

mutual
private def below (root : Bool) (t : @& Expr) : Hint :=
  if t matches .var _ | .univ _ | .global _ then hint false else
  withIsExclusive t (fun own =>
    if !root && !own then hint true else
    match t with
    | .pi _ _ a t | .lam _ _ a t | .sigma _ _ a t | .app a t =>
      more (below false a) fun _ => below false t
    | .pack a x y | .split a x y =>
      more (below false a) fun _ => more (below false x) fun _ => below false y
    | .fam _ xs | .intro _ _ xs => belowList xs
    | .elim _ _ m bs x =>
      more (below false m) fun _ => more (belowList bs) fun _ => below false x
    | _ => hint false) (by exact Subsingleton.elim ..)
private def belowList (xs : @& List Expr) : Hint :=
  match xs with
  | [] => hint false
  | x::xs => more (below false x) fun _ => belowList xs
end

private def compareLarge (a b : @& Expr) : Shared.Result (a == b) :=
  choose (below true a) fun useTable =>
    if useTable then
      ⟨let (x,y) := ShareCommon.shareCommon' (a,b)
       withPtrEq x y (fun _ => x == y) (by intro h; simp [h]),rfl⟩
    else ⟨a == b,rfl⟩

/-- Intern the roots together only for large, shared terms.
Both comparisons return the same Boolean regardless of ownership. -/
private def compareTerms (a b : @& Expr) :=
  withPtrEq a b (fun _ =>
    if probe 16384 a == 0 then (compareLarge a b).val else a == b)
    (by intro h; subst b; simp [Shared.resultEq])

private theorem compareTerms_eq (a b) : compareTerms a b = (a == b) := by
  unfold compareTerms withPtrEq
  simp [Shared.resultEq]

/-- Expanding two copies of a call can leave the same function under
different binders. Compare that child before traversing its body. -/
private def calls (a b : Expr) :=
  match a,b with
  | .lam k m x (.app f u),.lam l n y (.app g v) =>
    k == l && m == n && compareTerms x y && (compareTerms f g && compareTerms u v)
  | _,_ => compareTerms a b

private theorem calls_eq (a b) : calls a b = (a == b) := by
  unfold calls
  split
  · simp only [compareTerms_eq]
    rfl
  · exact compareTerms_eq ..

private def equal (a b : @& Expr) :=
  withPtrEq a b (fun _ => calls a b) (by intro e; simp [calls_eq,e])

private abbrev comparison : BEq Expr := ⟨equal⟩

theorem comparison_eq : instBEqExpr = comparison :=
  congrArg BEq.mk (funext fun a => funext fun b => (calls_eq a b).symm)

attribute [local csimp] comparison_eq

def sameBody (ds : List (String × Expr)) (t u : Expr) := expand ds t == u

end Surface.Reread.BodyComparison
