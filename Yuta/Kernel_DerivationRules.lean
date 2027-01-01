import Yuta.Kernel_Primitive_Step
namespace Yuta.Foundation.Rules
open Yuta.Term Yuta.Metatheory Yuta.Term.Expr
open Yuta.Primitive (u wrap unwrapped)

/-- A fixed menu, so that deleting a rule has a precise meaning. -/
inductive Rule where
  | beta | pair | iota | piL | piR | lamL | lamR | sigmaL | sigmaR | appL | appR | packS | packL | packR | splitX | splitM | splitT | fam | intro | elimM | elimB | elimX
  deriving DecidableEq

inductive Derive (kinds : Rule → Prop) : Expr → Expr → Prop where
  | beta : kinds .beta → Derive kinds (.app (.lam k b a t) x) (Yuta.Term.subst [x] t)
  | pair : kinds .pair → Derive kinds (.split (.pack s x y) m t) (Yuta.Term.subst [y,x] t)
  | iota : kinds .iota → bs[j]? = some b → p[j]? = some bits → bits.length = xs.length → Derive kinds (.elim key p m bs (.intro key j xs)) (apps b (inputs key p m bs xs bits))
  | piL : kinds .piL → Derive kinds a a' → Derive kinds (.pi k b a t) (.pi k b a' t)
  | piR : kinds .piR → Derive kinds t t' → Derive kinds (.pi k b a t) (.pi k b a t')
  | lamL : kinds .lamL → Derive kinds a a' → Derive kinds (.lam k b a t) (.lam k b a' t)
  | lamR : kinds .lamR → Derive kinds t t' → Derive kinds (.lam k b a t) (.lam k b a t')
  | sigmaL : kinds .sigmaL → Derive kinds a a' → Derive kinds (.sigma b c a t) (.sigma b c a' t)
  | sigmaR : kinds .sigmaR → Derive kinds t t' → Derive kinds (.sigma b c a t) (.sigma b c a t')
  | appL : kinds .appL → Derive kinds f f' → Derive kinds (.app f x) (.app f' x)
  | appR : kinds .appR → Derive kinds x x' → Derive kinds (.app f x) (.app f x')
  | packS : kinds .packS → Derive kinds s s' → Derive kinds (.pack s x y) (.pack s' x y)
  | packL : kinds .packL → Derive kinds x x' → Derive kinds (.pack s x y) (.pack s x' y)
  | packR : kinds .packR → Derive kinds y y' → Derive kinds (.pack s x y) (.pack s x y')
  | splitX : kinds .splitX → Derive kinds x x' → Derive kinds (.split x m t) (.split x' m t)
  | splitM : kinds .splitM → Derive kinds m m' → Derive kinds (.split x m t) (.split x m' t)
  | splitT : kinds .splitT → Derive kinds t t' → Derive kinds (.split x m t) (.split x m t')
  | fam : kinds .fam → Derive kinds x x' → Derive kinds (.fam key (l ++ x::r)) (.fam key (l ++ x'::r))
  | intro : kinds .intro → Derive kinds x x' → Derive kinds (.intro key j (l ++ x::r)) (.intro key j (l ++ x'::r))
  | elimM : kinds .elimM → Derive kinds m m' → Derive kinds (.elim key p m bs x) (.elim key p m' bs x)
  | elimB : kinds .elimB → Derive kinds b b' → Derive kinds (.elim key p m (l ++ b::r) x) (.elim key p m (l ++ b'::r) x)
  | elimX : kinds .elimX → Derive kinds x x' → Derive kinds (.elim key p m bs x) (.elim key p m bs x')

variable {k : Rule → Prop} {x y : Expr}

theorem sound (h : Derive k x y) : Red x y := by
  induction h <;> constructor <;> assumption

theorem complete (all : ∀ i, k i) (h : Red x y) : Derive k x y := by
  induction h <;> constructor <;> first | apply all | assumption

/-- Each switch can be read using one pair of concrete raw terms.
The inner contraction used to test a position is supplied separately. -/
private abbrev z := Expr.univ 0
private abbrev w := wrap z
private theorem betaProbe : Red w z := unwrapped z

theorem needed (same : ∀ x y, Red x y → Derive k x y) : ∀ i, k i := by
  have probe {i : Rule} (a b : Expr) (r : Red a b)
      (read : ∀ x y, Derive k x y → a = x → b = y → k i) : k i :=
    read a b (same a b r) rfl rfl
  intro i
  cases i
  case' beta => refine probe (app (lam .many .index z z) z) (Yuta.Term.subst [z] z) (.beta) ?_
  case' pair => refine probe (split (pack z z z) z z) (Yuta.Term.subst [z,z] z) (.pair) ?_
  case' iota => refine probe (elim "F" [[]] z [z] (intro "F" 0 [])) (apps z (inputs "F" [[]] z [z] [] [])) (.iota (j := 0) rfl rfl rfl) ?_
  case' piL => refine probe (pi .many .index w z) (pi .many .index z z) (.piL betaProbe) ?_
  case' piR => refine probe (pi .many .index z w) (pi .many .index z z) (.piR betaProbe) ?_
  case' lamL => refine probe (lam .many .index w z) (lam .many .index z z) (.lamL betaProbe) ?_
  case' lamR => refine probe (lam .many .index z w) (lam .many .index z z) (.lamR betaProbe) ?_
  case' sigmaL => refine probe (sigma .index .index w z) (sigma .index .index z z) (.sigmaL betaProbe) ?_
  case' sigmaR => refine probe (sigma .index .index z w) (sigma .index .index z z) (.sigmaR betaProbe) ?_
  case' appL => refine probe (app w z) (app z z) (.appL betaProbe) ?_
  case' appR => refine probe (app z w) (app z z) (.appR betaProbe) ?_
  case' packS => refine probe (pack w z z) (pack z z z) (.packS betaProbe) ?_
  case' packL => refine probe (pack z w z) (pack z z z) (.packL betaProbe) ?_
  case' packR => refine probe (pack z z w) (pack z z z) (.packR betaProbe) ?_
  case' splitX => refine probe (split w z z) (split z z z) (.splitX betaProbe) ?_
  case' splitM => refine probe (split z w z) (split z z z) (.splitM betaProbe) ?_
  case' splitT => refine probe (split z z w) (split z z z) (.splitT betaProbe) ?_
  case' fam => refine probe (fam "F" [w]) (fam "F" [z]) (.fam (l := []) (r := []) betaProbe) ?_
  case' intro => refine probe (intro "F" 0 [w]) (intro "F" 0 [z]) (.intro (l := []) (r := []) betaProbe) ?_
  case' elimM => refine probe (elim "F" [] w [] z) (elim "F" [] z [] z) (.elimM betaProbe) ?_
  case' elimB => refine probe (elim "F" [] z [w] z) (elim "F" [] z [z] z) (.elimB (l := []) (r := []) betaProbe) ?_
  case' elimX => refine probe (elim "F" [] z [] w) (elim "F" [] z [] z) (.elimX betaProbe) ?_
  all_goals
    intro x y p hx hy
    cases p <;> simp [w,wrap,z,Yuta.Term.subst,mapVars,inputs,apps] at hx hy <;>
      first | assumption | grind only

theorem minimal : Derive k = Red ↔ ∀ i, k i := by
  constructor
  · intro e; apply needed; rw [e]; exact fun _ _ h => h
  · intro all; funext x y; exact propext ⟨sound,complete all⟩
end Yuta.Foundation.Rules
