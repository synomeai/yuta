import Yuta.Kernel.Syntax
namespace Yuta.Metatheory
open Yuta.Term Expr
abbrev Action := Nat → Nat → Expr

theorem fusion (f g h : Action) (n : Nat)
    (rule : ∀ d i, mapVars g (d+n) (f d i) = h d i)
    (t : Expr) (d : Nat) :
    mapVars g (d+n) (mapVars f d t) = mapVars h d t := by
  induction t using Expr.rec
    (motive_2 := fun xs => ∀ d, (xs.map (mapVars f d)).map (mapVars g (d+n)) =
        xs.map (mapVars h d)) generalizing d with
  | var i =>
    by_cases hi : i < d
    · have hn : i < d+n := by omega
      simp [mapVars, hi, hn]
    · simp [mapVars, hi, rule]
  | _ => simp_all only [mapVars, List.map_nil, List.map_cons, Nat.add_right_comm _ n]

def shift (n : Nat) : Action := fun d i => .var (i+n+d)
def replace (xs : List Expr) : Action := fun d i =>
  match xs[i]? with
  | some x => lift d x
  | none => .var (i-xs.length+d)

theorem cancel (xs : List Expr) (k : Nat) (t : Expr) :
    mapVars (replace xs) k (lift (xs.length+k) t) = lift k t := by
  suffices H : ∀ d i, mapVars (replace xs) (d+k) (shift (xs.length+k) d i) = shift k d i by
    have F := fusion (shift (xs.length+k)) (replace xs) (shift k) k H t 0
    rw [Nat.zero_add] at F
    exact F
  intro d i
  have h : ¬ i+(xs.length+k)+d < d+k := by omega
  have e : i+(xs.length+k)+d-(d+k) = i+xs.length := by omega
  simp [shift,mapVars,h,e,replace] <;> omega

theorem unpack_expose (s x y m : Expr) :
    Yuta.Term.subst [y,x] (exposePair s m) = Yuta.Term.subst [.pack s x y] m := by
  refine fusion (fun d i => if i = 0 then .pack (lift (2+d) s) (.var (1+d)) (.var d)
    else .var (i+1+d)) (replace [y,x]) (replace [.pack s x y]) 0 ?_ m 0
  intro d i
  cases i with
  | zero =>
    have hc : mapVars (replace [y,x]) d (lift (2+d) s) = lift d s := cancel [y,x] d s
    simp only [Nat.add_zero, ite_true, mapVars, hc]
    simp [replace, lift, mapVars, show ¬1+d < d by omega]
  | succ i =>
    have h : ¬ i.succ+1+d < d := by omega
    have e : i.succ+1+d-d = i+2 := by omega
    simp [mapVars,h,e,replace]

#print axioms unpack_expose

theorem lift_zero (t : Expr) : lift 0 t = t := by
  suffices H : ∀ d, mapVars (shift 0) d t = t from H 0
  induction t using Expr.rec
    (motive_2 := fun xs => ∀ d, xs.map (mapVars (shift 0) d) = xs) with
  | var i =>
    intro d
    by_cases h : i < d
    · simp [mapVars,h]
    · simp [mapVars,h,shift,Nat.sub_add_cancel (Nat.le_of_not_gt h)]
  | _ => simp_all only [mapVars,List.map_nil,List.map_cons, implies_true]

theorem lift_add (a b : Nat) (t : Expr) : lift b (lift a t) = lift (a+b) t := by
  refine fusion (shift a) (shift b) (shift (a+b)) 0 ?_ t 0
  intro d i
  simp [shift,mapVars,show ¬ i+a+d < d by omega] <;> omega

def atDepth (s : Nat → Expr) : Action := fun d i => lift d (s i)
def run (s : Nat → Expr) := mapVars (atDepth s) 0
def plug (xs : List Expr) : Nat → Expr := fun i => (xs[i]?).getD (.var (i-xs.length))

theorem mapPlug (f : Expr → Expr) (fix : ∀ i, f (.var i) = .var i) (xs : List Expr) :
    f ∘ plug xs = plug (xs.map f) := by
  funext i
  simp only [Function.comp_apply,plug,List.getElem?_map,List.length_map]
  cases xs[i]? <;> simp [fix]

theorem atDepth_plug (xs) : atDepth (plug xs) = replace xs := by
  funext d i
  unfold atDepth plug replace
  cases xs[i]? <;> simp [lift,mapVars]

theorem runPlug (xs) : run (plug xs) = Yuta.Term.subst xs := by
  unfold run
  rw [atDepth_plug]
  rfl

theorem under (s : Nat → Expr) (k : Nat) (t : Expr) :
    mapVars (atDepth s) k (lift k t) = lift k (run s t) := by
  let h : Action := fun d i => atDepth s (d+k) i
  have a : ∀ d i, mapVars (atDepth s) (d+k) (shift k d i) = h d i := by
    intro d i
    simp [shift,mapVars,show ¬i+k+d < d+k by omega,show i+k+d-(d+k) = i by omega,h]
  have b : ∀ d i, mapVars (shift k) (d+0) (atDepth s d i) = h d i := by
    intro d i
    have eq : ∀ j l, mapVars (shift k) (j+d) (shift d j l) = shift (d+k) j l := by
      intro j l
      simp [shift,mapVars,show ¬l+d+j < j+d by omega,show l+d+j-(j+d) = l by omega]
      <;> omega
    have F := fusion (shift d) (shift k) (shift (d+k)) d eq (s i) 0
    rw [Nat.zero_add] at F
    exact F
  have F := fusion (shift k) (atDepth s) h k a t 0
  rw [Nat.zero_add] at F
  exact F.trans (fusion (atDepth s) (shift k) h 0 b t 0).symm

/-- List substitution is the action of the corresponding finite prefix. -/
theorem beneath (xs : List Expr) (k : Nat) (t : Expr) :
    mapVars (replace xs) k (lift k t) = lift k (Yuta.Term.subst xs t) := by
  rw [← atDepth_plug,under,runPlug]

end Yuta.Metatheory
