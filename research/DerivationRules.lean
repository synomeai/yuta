import research.Primitive.Step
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
  induction h with
  | beta _ => exact .beta
  | pair _ => exact .pair
  | iota _ e f g => exact .iota e f g
  | piL _ _ ih => exact .piL ih
  | piR _ _ ih => exact .piR ih
  | lamL _ _ ih => exact .lamL ih
  | lamR _ _ ih => exact .lamR ih
  | sigmaL _ _ ih => exact .sigmaL ih
  | sigmaR _ _ ih => exact .sigmaR ih
  | appL _ _ ih => exact .appL ih
  | appR _ _ ih => exact .appR ih
  | packS _ _ ih => exact .packS ih
  | packL _ _ ih => exact .packL ih
  | packR _ _ ih => exact .packR ih
  | splitX _ _ ih => exact .splitX ih
  | splitM _ _ ih => exact .splitM ih
  | splitT _ _ ih => exact .splitT ih
  | fam _ _ ih => exact .fam ih
  | intro _ _ ih => exact .intro ih
  | elimM _ _ ih => exact .elimM ih
  | elimB _ _ ih => exact .elimB ih
  | elimX _ _ ih => exact .elimX ih

theorem complete (all : ∀ i, k i) (h : Red x y) : Derive k x y := by
  induction h with
  | beta => exact .beta (all _)
  | pair => exact .pair (all _)
  | iota e f g => exact .iota (all _) e f g
  | piL _ ih => exact .piL (all _) ih
  | piR _ ih => exact .piR (all _) ih
  | lamL _ ih => exact .lamL (all _) ih
  | lamR _ ih => exact .lamR (all _) ih
  | sigmaL _ ih => exact .sigmaL (all _) ih
  | sigmaR _ ih => exact .sigmaR (all _) ih
  | appL _ ih => exact .appL (all _) ih
  | appR _ ih => exact .appR (all _) ih
  | packS _ ih => exact .packS (all _) ih
  | packL _ ih => exact .packL (all _) ih
  | packR _ ih => exact .packR (all _) ih
  | splitX _ ih => exact .splitX (all _) ih
  | splitM _ ih => exact .splitM (all _) ih
  | splitT _ ih => exact .splitT (all _) ih
  | fam _ ih => exact .fam (all _) ih
  | intro _ ih => exact .intro (all _) ih
  | elimM _ ih => exact .elimM (all _) ih
  | elimB _ ih => exact .elimB (all _) ih
  | elimX _ ih => exact .elimX (all _) ih

/-- Each switch can be read using one pair of concrete raw terms.
The inner contraction used to test a position is supplied separately. -/
private abbrev z := Expr.univ 0
private abbrev w := wrap z
private theorem betaProbe : Red w z := unwrapped z

theorem needed (same : ∀ x y, Red x y → Derive k x y) : ∀ i, k i := by
  intro i
  cases i with
  | beta =>
    have p := same (app (lam .many .index z z) z) (Yuta.Term.subst [z] z) (.beta)
    generalize hx : (app (lam .many .index z z) z) = x, hy : (Yuta.Term.subst [z] z) = y at p
    cases p <;> simp [z,Yuta.Term.subst,mapVars] at hx hy <;> first | assumption | grind only
  | pair =>
    have p := same (split (pack z z z) z z) (Yuta.Term.subst [z,z] z) (.pair)
    generalize hx : (split (pack z z z) z z) = x, hy : (Yuta.Term.subst [z,z] z) = y at p
    cases p <;> simp [z,Yuta.Term.subst,mapVars] at hx hy <;> first | assumption | grind only
  | iota =>
    have p := same (elim "F" [[]] z [z] (intro "F" 0 [])) (apps z (inputs "F" [[]] z [z] [] [])) (.iota (j := 0) rfl rfl rfl)
    generalize hx : (elim "F" [[]] z [z] (intro "F" 0 [])) = x, hy : (apps z (inputs "F" [[]] z [z] [] [])) = y at p
    cases p <;> simp [z,inputs,apps] at hx hy <;> first | assumption | grind only
  | piL =>
    have p := same (pi .many .index w z) (pi .many .index z z) (.piL betaProbe)
    generalize hx : (pi .many .index w z) = x, hy : (pi .many .index z z) = y at p
    cases p <;> simp [w,wrap,z] at hx hy <;> first | assumption | grind only
  | piR =>
    have p := same (pi .many .index z w) (pi .many .index z z) (.piR betaProbe)
    generalize hx : (pi .many .index z w) = x, hy : (pi .many .index z z) = y at p
    cases p <;> simp [w,wrap,z] at hx hy <;> first | assumption | grind only
  | lamL =>
    have p := same (lam .many .index w z) (lam .many .index z z) (.lamL betaProbe)
    generalize hx : (lam .many .index w z) = x, hy : (lam .many .index z z) = y at p
    cases p <;> simp [w,wrap,z] at hx hy <;> first | assumption | grind only
  | lamR =>
    have p := same (lam .many .index z w) (lam .many .index z z) (.lamR betaProbe)
    generalize hx : (lam .many .index z w) = x, hy : (lam .many .index z z) = y at p
    cases p <;> simp [w,wrap,z] at hx hy <;> first | assumption | grind only
  | sigmaL =>
    have p := same (sigma .index .index w z) (sigma .index .index z z) (.sigmaL betaProbe)
    generalize hx : (sigma .index .index w z) = x, hy : (sigma .index .index z z) = y at p
    cases p <;> simp [w,wrap,z] at hx hy <;> first | assumption | grind only
  | sigmaR =>
    have p := same (sigma .index .index z w) (sigma .index .index z z) (.sigmaR betaProbe)
    generalize hx : (sigma .index .index z w) = x, hy : (sigma .index .index z z) = y at p
    cases p <;> simp [w,wrap,z] at hx hy <;> first | assumption | grind only
  | appL =>
    have p := same (app w z) (app z z) (.appL betaProbe)
    generalize hx : (app w z) = x, hy : (app z z) = y at p
    cases p <;> simp [w,wrap,z] at hx hy <;> first | assumption | grind only
  | appR =>
    have p := same (app z w) (app z z) (.appR betaProbe)
    generalize hx : (app z w) = x, hy : (app z z) = y at p
    cases p <;> simp [w,wrap,z] at hx hy <;> first | assumption | grind only
  | packS =>
    have p := same (pack w z z) (pack z z z) (.packS betaProbe)
    generalize hx : (pack w z z) = x, hy : (pack z z z) = y at p
    cases p <;> simp [w,wrap,z] at hx hy <;> first | assumption | grind only
  | packL =>
    have p := same (pack z w z) (pack z z z) (.packL betaProbe)
    generalize hx : (pack z w z) = x, hy : (pack z z z) = y at p
    cases p <;> simp [w,wrap,z] at hx hy <;> first | assumption | grind only
  | packR =>
    have p := same (pack z z w) (pack z z z) (.packR betaProbe)
    generalize hx : (pack z z w) = x, hy : (pack z z z) = y at p
    cases p <;> simp [w,wrap,z] at hx hy <;> first | assumption | grind only
  | splitX =>
    have p := same (split w z z) (split z z z) (.splitX betaProbe)
    generalize hx : (split w z z) = x, hy : (split z z z) = y at p
    cases p <;> simp [w,wrap,z] at hx hy <;> first | assumption | grind only
  | splitM =>
    have p := same (split z w z) (split z z z) (.splitM betaProbe)
    generalize hx : (split z w z) = x, hy : (split z z z) = y at p
    cases p <;> simp [w,wrap,z] at hx hy <;> first | assumption | grind only
  | splitT =>
    have p := same (split z z w) (split z z z) (.splitT betaProbe)
    generalize hx : (split z z w) = x, hy : (split z z z) = y at p
    cases p <;> simp [w,wrap,z] at hx hy <;> first | assumption | grind only
  | fam =>
    have p := same (fam "F" [w]) (fam "F" [z]) (.fam (l := []) (r := []) betaProbe)
    generalize hx : (fam "F" [w]) = x, hy : (fam "F" [z]) = y at p
    cases p <;> simp [w,wrap,z] at hx hy <;> first | assumption | grind only
  | intro =>
    have p := same (intro "F" 0 [w]) (intro "F" 0 [z]) (.intro (l := []) (r := []) betaProbe)
    generalize hx : (intro "F" 0 [w]) = x, hy : (intro "F" 0 [z]) = y at p
    cases p <;> simp [w,wrap,z] at hx hy <;> first | assumption | grind only
  | elimM =>
    have p := same (elim "F" [] w [] z) (elim "F" [] z [] z) (.elimM betaProbe)
    generalize hx : (elim "F" [] w [] z) = x, hy : (elim "F" [] z [] z) = y at p
    cases p <;> simp [w,wrap,z] at hx hy <;> first | assumption | grind only
  | elimB =>
    have p := same (elim "F" [] z [w] z) (elim "F" [] z [z] z) (.elimB (l := []) (r := []) betaProbe)
    generalize hx : (elim "F" [] z [w] z) = x, hy : (elim "F" [] z [z] z) = y at p
    cases p <;> simp [w,wrap,z] at hx hy <;> first | assumption | grind only
  | elimX =>
    have p := same (elim "F" [] z [] w) (elim "F" [] z [] z) (.elimX betaProbe)
    generalize hx : (elim "F" [] z [] w) = x, hy : (elim "F" [] z [] z) = y at p
    cases p <;> simp [w,wrap,z] at hx hy <;> first | assumption | grind only

theorem minimal : Derive k = Red ↔ ∀ i, k i := by
  constructor
  · intro e; apply needed; rw [e]; exact fun _ _ h => h
  · intro all; funext x y; exact propext ⟨sound,complete all⟩
end Yuta.Foundation.Rules
