import Yuta.Kernel.Families

/-! Reduction as a relation: one step `Red`, parallel steps `Par`, joinable
terms `Join`, and strong normalization `SN`. -/

namespace Yuta.Metatheory
open Yuta.Term Expr

abbrev Sub := Nat → Expr

/-- The newest variable denotes x, and the older variables retain their images. -/
def Sub.put (s : Sub) (x : Expr) : Sub
  | 0 => x
  | i+1 => s i

def up (s : Sub) : Sub
  | 0 => .var 0
  | i+1 => lift 1 (s i)

abbrev Routes := List (List Bool)

def inputs (id : String) (p : Routes) (m : Expr) (bs xs : List Expr) (bits : List Bool) :=
  (xs.zip bits).flatMap fun (x,r) =>
    if r then [x,Expr.elim id p m bs x] else [x]

/-- Mapping a branch input list only needs the action on the recursive call. -/
theorem mapInputs (f : Expr → Expr) {k p m bs k' p' m' bs'}
    (step : ∀ x, f (.elim k p m bs x) = .elim k' p' m' bs' (f x))
    (xs : List Expr) (bits : List Bool) :
    (inputs k p m bs xs bits).map f = inputs k' p' m' bs' (xs.map f) bits := by
  unfold inputs
  rw [List.map_flatMap,List.zip_map_left,List.flatMap_map]
  congr 1
  funext ⟨x,b⟩
  cases b <;> simp [step]

mutual
inductive Par : Expr → Expr → Prop where
  | univ : Par (.univ l) (.univ l)
  | var : Par (.var i) (.var i)
  | global : Par (.global key) (.global key)
  | pi : Par a a' → Par t t' → Par (.pi k b a t) (.pi k b a' t')
  | sigma : Par a a' → Par t t' → Par (.sigma b c a t) (.sigma b c a' t')
  | lam : Par a a' → Par t t' → Par (.lam k b a t) (.lam k b a' t')
  | app : Par f f' → Par x x' → Par (.app f x) (.app f' x')
  | pack : Par s s' → Par x x' → Par y y' → Par (.pack s x y) (.pack s' x' y')
  | split : Par x x' → Par m m' → Par t t' → Par (.split x m t) (.split x' m' t')
  | fam : Pars X X' → Par (.fam key X) (.fam key X')
  | intro : Pars X X' → Par (.intro key j X) (.intro key j X')
  | elim : Par m m' → Pars B B' → Par x x' → Par (.elim key p m B x) (.elim key p m' B' x')
  | beta : Par t t' → Par x x' → Par (.app (.lam k b a t) x) (Yuta.Term.subst [x'] t')
  | pair : Par t t' → Par x x' → Par y y' → Par (.split (.pack S x y) M t) (Yuta.Term.subst [y',x'] t')
  | iota : Par m m' → Pars bs bs' → Pars xs xs' → bs'[j]? = some b' → p[j]? = some bits →
      bits.length = xs'.length → Par (.elim key p m bs (.intro key j xs)) (apps b' (inputs key p m' bs' xs' bits))
inductive Pars : List Expr → List Expr → Prop where
  | nil : Pars [] []
  | cons : Par x x' → Pars X X' → Pars (x::X) (x'::X')
end

inductive Star : Expr → Expr → Prop where
  | refl : Star t t
  | cons : Par t u → Star u w → Star t w

def Join (a b : Expr) := ∃ z, Star a z ∧ Star b z

inductive Red : Expr → Expr → Prop where
  | beta : Red (.app (.lam k b a t) x) (Yuta.Term.subst [x] t)
  | pair : Red (.split (.pack s x y) m t) (Yuta.Term.subst [y,x] t)
  | iota : bs[j]? = some b → p[j]? = some bits → bits.length = xs.length →
      Red (.elim key p m bs (.intro key j xs)) (apps b (inputs key p m bs xs bits))
  | piL : Red a a' → Red (.pi k b a t) (.pi k b a' t)
  | piR : Red t t' → Red (.pi k b a t) (.pi k b a t')
  | lamL : Red a a' → Red (.lam k b a t) (.lam k b a' t)
  | lamR : Red t t' → Red (.lam k b a t) (.lam k b a t')
  | sigmaL : Red a a' → Red (.sigma b c a t) (.sigma b c a' t)
  | sigmaR : Red t t' → Red (.sigma b c a t) (.sigma b c a t')
  | appL : Red f f' → Red (.app f x) (.app f' x)
  | appR : Red x x' → Red (.app f x) (.app f x')
  | packS : Red s s' → Red (.pack s x y) (.pack s' x y)
  | packL : Red x x' → Red (.pack s x y) (.pack s x' y)
  | packR : Red y y' → Red (.pack s x y) (.pack s x y')
  | splitX : Red x x' → Red (.split x m t) (.split x' m t)
  | splitM : Red m m' → Red (.split x m t) (.split x m' t)
  | splitT : Red t t' → Red (.split x m t) (.split x m t')
  | fam : Red x x' → Red (.fam key (l ++ x::r)) (.fam key (l ++ x'::r))
  | intro : Red x x' → Red (.intro key j (l ++ x::r)) (.intro key j (l ++ x'::r))
  | elimM : Red m m' → Red (.elim key p m bs x) (.elim key p m' bs x)
  | elimB : Red b b' → Red (.elim key p m (l ++ b::r) x) (.elim key p m (l ++ b'::r) x)
  | elimX : Red x x' → Red (.elim key p m bs x) (.elim key p m bs x')

-- Strong normalization: every reduction sequence is finite.
abbrev SN (t : Expr) := Acc (fun u t => Red t u) t

end Yuta.Metatheory
