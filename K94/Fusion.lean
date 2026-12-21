import K92.Check
import K94.Move

namespace Yuta.K94
open K92

variable {e : Env}

private theorem flatMap (xs : List T) (f : T → T) :
    xs.mapIdx (fun _ => f) = xs.map f := by
  induction xs <;> simp_all

private theorem comp {s r u : Action} {k : Nat}
    (a : ∀ d i, walk e r (k+d) (s d i) = u d i) (t : T) (d : Nat) :
    walk e r (k+d) (walk e s d t) = walk e u d t := by
  induction t using T.rec (motive_2 := fun ts => ∀ (g : Nat → Nat),
      (ts.mapIdx fun i x => walk e s (g i) x).mapIdx (fun i x => walk e r (k+g i) x) =
      ts.mapIdx (fun i x => walk e u (g i) x)) generalizing d with
  | v i =>
    simp only [walk]
    split
    · rw [walk,ite_eq_left (by omega)]
    · exact a _ _
  | nil => rfl
  | cons x xs h ih g =>
    simp only [List.mapIdx_cons,h,ih _]
  | fam _ _ _ p q | mk _ _ _ _ p q =>
    have b := p (fun _ => d)
    have c := q (fun _ => d)
    simp only [flatMap] at b c
    simp only [walk,List.attach_map_val,b,c]
  | elim i f x y bs hx hy hb =>
    simp only [walk,attachedI,Nat.add_assoc,hx,hy,hb _]
  | _ => simp only [walk,Nat.add_assoc, *]

private def plus (n : Nat) : Action := fun d i => .v (i+n+d)
private def sub (e : Env) (σ : Nat → T) : Action := fun d i => liftT e d (σ i)

private theorem raised (e : Env) (d k : Nat) (x : T) :
    walk e (plus k) d (liftT e d x) = liftT e (k+d) x := by
  apply comp (s := plus d) (u := plus (k+d)) (k := d) (d := 0)
  intro j i
  unfold plus
  rw [walk,ite_eq_right (by omega)]
  congr 1; omega

private theorem under (e : Env) (σ : Nat → T) (k : Nat) (x : T) :
    walk e (sub e σ) k (liftT e k x) = liftT e k (substT e σ x) := by
  let u : Action := fun d i => liftT e (k+d) (σ i)
  refine Eq.trans (b := walk e u 0 x) ?_ ?_
  · apply comp (s := plus k) (k := k) (d := 0)
    intro d i
    unfold plus
    rw [walk,ite_eq_right (by omega),show i+k+d-(k+d) = i by omega]
    rfl
  · symm
    apply comp (s := sub e σ) (r := plus k) (k := 0) (d := 0)
    intro d i
    rw [Nat.zero_add]
    exact raised e d k (σ i)

theorem fusion (e : Env) (σ τ : Nat → T) (t : T) :
    substT e τ (substT e σ t) = substT e (fun i => substT e τ (σ i)) t := by
  apply comp (s := sub e σ) (r := sub e τ) (k := 0) (d := 0)
  intro d i
  rw [Nat.zero_add]
  exact under e τ d (σ i)

end Yuta.K94

namespace Yuta.K94
open K92

def images (xs : List T) (i : Nat) := xs.reverse[i]?.getD (.v (i-xs.length))

-- In a fixed environment even failed runs agree, including budget errors.
-- This concerns two orders of constructing the closed term, not the claim
-- that a successful open check implies success of the closed check.
theorem staged (e : Env) (xs ys : List T) (t : T) :
    plug e ys (plug e xs t) =
      substT e (fun i => plug e ys (images xs i)) t :=
  fusion e (images xs) (images ys) t

theorem sameCheck (e : Env) (n : Nat) (g : Context) (xs ys : List T) (t : T) :
    judge e n g (plug e ys (plug e xs t)) =
      judge e n g (substT e (fun i => plug e ys (images xs i)) t) := by
  rw [staged]
end Yuta.K94
