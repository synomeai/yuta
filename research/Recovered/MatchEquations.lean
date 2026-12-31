import Yuta.Kernel.Conversion
import Yuta.Kernel.CanonicalValues
import Yuta.Kernel.TypeUniqueness
import Yuta.Kernel.RelationalConversion
import Yuta.Surface.World

/-! Local equations obtained from a match. Membership alone determines the
generated congruence, but the equations need not preserve inhabitants,
terminate as rewrite rules, or admit finite complete normalization. -/
namespace Research.MatchEquations
open Yuta.Term Yuta.Typing Yuta.Metatheory
open Yuta.Decision Yuta.Admission.Many

abbrev Equations := List (Expr × Expr)

/-- Equal by calculation and by the equations of `E`. Constructors may be
taken off, as `inject` does. -/
inductive Conv (E : Equations) : Expr → Expr → Prop
  | red : Red a b → Conv E a b
  | known : (a,b) ∈ E → Conv E a b
  | inside : Conv E a b → Conv E (Yuta.Term.subst [a] t) (Yuta.Term.subst [b] t)
  | field {xs ys : List Expr} {i : Nat} : Conv E (.intro k j xs) (.intro k j ys) →
      xs[i]? = some x → ys[i]? = some y → Conv E x y
  | refl : Conv E a a
  | symm : Conv E a b → Conv E b a
  | trans : Conv E a b → Conv E b c → Conv E a c

/-- A branch that cannot be reached. -/
def Clash (E : Equations) := ∃ k i j xs ys, i ≠ j ∧ Conv E (.intro k i xs) (.intro k j ys)

/-- What stands still because of a variable. -/
inductive Stuck : Expr → Prop
  | var : Stuck (.var i)
  | app : Stuck f → Stuck (.app f x)
  | split : Stuck x → Stuck (.split x m t)
  | elim : Stuck x → Stuck (.elim k p m bs x)

/-- The equations that `match` adds: a stuck value is a constructor applied to
variables that are all newer than those of the value. A newer variable has a
smaller number. -/
def Matched (d : Sig) (g : Ctx) (E : Equations) := ∀ e ∈ E,
  (∃ a, Types d g e.1 a ∧ Types d g e.2 a) ∧ Stuck e.1 ∧ Total.Irreducible e.1 ∧
  ∃ k j, ∃ js : List Nat, e.2 = .intro k j (js.map .var) ∧
    ∀ i ∈ js, ∀ n, Surface.uses n e.1 = true → i < n

/-- A step of calculation, also with an equation from left to right, at any place. -/
inductive Step (E : Equations) : Nat → Expr → Expr → Prop
  | red : Red a b → Step E n a b
  | known : (a,b) ∈ E → Step E n (Yuta.Term.lift n a) (Yuta.Term.lift n b)
  | piL : Step E n a b → Step E n (.pi k m a t) (.pi k m b t)
  | piR : Step E (n+1) a b → Step E n (.pi k m t a) (.pi k m t b)
  | lamL : Step E n a b → Step E n (.lam k m a t) (.lam k m b t)
  | lamR : Step E (n+1) a b → Step E n (.lam k m t a) (.lam k m t b)
  | sigmaL : Step E n a b → Step E n (.sigma k m a t) (.sigma k m b t)
  | sigmaR : Step E (n+1) a b → Step E n (.sigma k m t a) (.sigma k m t b)
  | appL : Step E n a b → Step E n (.app a t) (.app b t)
  | appR : Step E n a b → Step E n (.app t a) (.app t b)
  | packS : Step E n a b → Step E n (.pack a x y) (.pack b x y)
  | packL : Step E n a b → Step E n (.pack s a y) (.pack s b y)
  | packR : Step E n a b → Step E n (.pack s x a) (.pack s x b)
  | splitX : Step E n a b → Step E n (.split a m t) (.split b m t)
  | splitM : Step E (n+1) a b → Step E n (.split x a t) (.split x b t)
  | splitT : Step E (n+2) a b → Step E n (.split x m a) (.split x m b)
  | fam : Step E n a b → Step E n (.fam k (l ++ a::r)) (.fam k (l ++ b::r))
  | intro : Step E n a b → Step E n (.intro k j (l ++ a::r)) (.intro k j (l ++ b::r))
  | elimM : Step E n a b → Step E n (.elim k p a bs x) (.elim k p b bs x)
  | elimB : Step E n a b → Step E n (.elim k p m (l ++ a::r) x) (.elim k p m (l ++ b::r) x)
  | elimX : Step E n a b → Step E n (.elim k p m bs a) (.elim k p m bs b)

/-- Every calculation with the equations is finite. -/
abbrev Ends (E : Equations) (t : Expr) := Acc (fun u t => Step E 0 t u) t

/-- Some steps, or none. -/
abbrev Steps (E : Equations) := StepsOf (Step E 0)

/-- A proof about `a` gives one about `b`. -/
def Moves (d : Sig) (g : Ctx) (a b : Expr) := ∀ A P l p, Types d g a A → Types d g b A →
  Types d g P (.pi .many .index A (.univ l)) → Types d g p (.app P a) → ∃ q, Types d g q (.app P b)

namespace Checked


/-- Universal property: any interpretation closed under the generators
contains all consequences. No termination, typing or choice of orientation. -/
structure Model (E : Equations) (r : Expr → Expr → Prop) : Prop where
  red : Red a b → r a b
  known : (a,b) ∈ E → r a b
  inside : r a b → r (Yuta.Term.subst [a] t) (Yuta.Term.subst [b] t)
  field {xs ys : List Expr} {i : Nat} : r (.intro k j xs) (.intro k j ys) →
    xs[i]? = some x → ys[i]? = some y → r x y
  refl : r a a
  symm : r a b → r b a
  trans : r a b → r b c → r a c

theorem least {E r} (m : Model E r) (h : Conv E a b) : r a b := by
  induction h with
  | red j => exact m.red j
  | known e => exact m.known e
  | inside _ ih => exact m.inside ih
  | field _ x y ih => exact m.field ih x y
  | refl => exact m.refl
  | symm _ ih => exact m.symm ih
  | trans _ _ ih jh => exact m.trans ih jh

theorem entails {E F} (sub : ∀ e ∈ E, Conv F e.1 e.2) : Conv E a b → Conv F a b :=
  least (E := E) (r := Conv F)
    ⟨.red,fun {x y} h => sub (x,y) h,.inside,.field,.refl,.symm,.trans⟩

theorem order {E F} (same : ∀ e, e ∈ E ↔ e ∈ F) : Conv E a b ↔ Conv F a b :=
  ⟨entails fun _ m => .known ((same _).mp m),entails fun _ m => .known ((same _).mpr m)⟩

#print axioms order
end Checked

namespace Witness


def void : Decl := ⟨"V",0,none,⟨[],[]⟩⟩
def d : Sig := ({} : Sig).data void
def V := Expr.fam "V" []
def I := Expr.pi .many .index V V
def ident := Expr.lam .many .index V (.var 0)
def predTy := Expr.lam .many .index (.univ 0) (.var 0)

theorem decl : Declared d := by
  refine .data .nil (f := void) ⟨by decide,rfl,rfl⟩ (by decide) (by simp [void,familyScoped,scopedTel,fixedAt,Yuta.Term.motiveTy,mapVars]) ?_ ?_ ?_
  · exact True.intro
  · exact True.intro
  · intro row mem; cases mem

theorem voidType (g) : Types d g V (.univ 0) := .fam (f := void) rfl .nil
theorem inhabitedType : Types d [] I (.univ 0) := .pi (voidType _) (voidType _)

theorem cannotMove {d : Sig} (decl : Declared d) (full : d.holes = []) (found : d.find "V" = some void) :
    ¬ Moves d [] I V := by
  have vt (g) : Types d g V (.univ 0) := .fam (f := void) found .nil
  have it : Types d [] I (.univ 0) := .pi (vt _) (vt _)
  intro h
  have p : Types d [] predTy (.pi .many .index (.univ 0) (.univ 0)) :=
    .lam .univ (by simpa [Binder.index,lift,mapVars] using (Derivation.var (resolve := Selected) (conversion := true) (d := d) (g := [.index (.univ 0)]) (i := 0) (b := .index (.univ 0)) rfl))
  have j : Types d [] ident I := .lam (vt _) (by simpa [Binder.index,V,lift,mapVars] using (Derivation.var (resolve := Selected) (conversion := true) (d := d) (g := [.index V]) (i := 0) (b := .index V) rfl))
  have beta (a : Expr) : Join (.app predTy a) a := by
    have r : Red (.app predTy a) (Yuta.Term.subst [a] (.var 0)) := .beta
    simpa [Yuta.Term.subst,mapVars,lift_zero] using r.par.join
  obtain ⟨q,t⟩ := h _ _ _ _ it (vt _) p (j.conv (beta I).symm)
  exact decl.consistent (f := void) (key := "V") (xs := []) full found rfl (t.conv (beta V))

theorem noMove : ¬ Moves d [] I V := cannotMove decl rfl rfl

theorem different {x y : Expr} {i j} (a : Types d [] x (.univ i))
    (b : Types d [] y (.univ j)) (ne : i ≠ j) : Moves d [] x y := by
  intro A P l p f g
  exact (ne (Join.levels ((typeUnique a f).trans (typeUnique g b)))).elim

def gap : Equations := [(I,.univ 0),(.univ 0,V)]

theorem movesCounterexample :
    Declared d ∧ Formed d [] ∧ (∀ e ∈ gap, Moves d [] e.1 e.2) ∧
    Conv gap I V ∧ ¬ Moves d [] I V := by
  refine ⟨decl,.nil,?_,.trans (.known (b := .univ 0) (.head _)) (.known (.tail _ (.head _))),noMove⟩
  intro e m
  simp only [gap,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl
  · exact different inhabitedType .univ (by decide)
  · exact different .univ (voidType _) (by decide)

-- A single equation also suffices if the outer constructor is undeclared.
def wrap (x : Expr) := Expr.intro "W" 0 [x]
def bad : Equations := [(wrap I,wrap V)]

theorem fieldCounterexample :
    Declared d ∧ Formed d [] ∧ (∀ e ∈ bad, Moves d [] e.1 e.2) ∧
    Conv bad I V ∧ ¬ Moves d [] I V := by
  refine ⟨decl,.nil,?_,.field (i := 0) (xs := [I]) (ys := [V]) (k := "W") (j := 0)
    (.known (.head _)) rfl rfl,noMove⟩
  intro e m
  obtain rfl := List.mem_singleton.mp m
  intro A P l p t
  obtain ⟨_,h,_⟩ := t.origin
  cases h with
  | intro found _ _ => cases found

-- A single edge with two well-typed closed endpoints. Their types
-- themselves become convertible using the very same edge.
def tagRow : Row := ⟨[.stored (.index (.univ 0))],[.var 0]⟩
def tagged : Decl := ⟨"W",1,none,⟨[.univ 0],[tagRow]⟩⟩
def dW := d.data tagged
def W (a) := Expr.fam "W" [a]

theorem declaredW : Declared dW := by
  refine .data decl (f := tagged) ⟨by decide,rfl,rfl⟩ (by decide) ?_
    ⟨⟨_,.univ⟩,True.intro⟩ True.intro ?_
  · simp [tagged,tagRow,familyScoped,scopedTel,fixedAt,Yuta.Term.motiveTy,mapVars,Field.binding,
      rowClosed,Binder.index,restrictVars]
  · intro row m
    obtain rfl := List.mem_singleton.mp m
    refine .cons ?_ .nil
    simpa [tagged,context,Binder.index,Yuta.Term.subst,mapVars,lift] using
      (Derivation.var (resolve := Selected) (conversion := true) (d := d) (g := [.index (.univ 0)]) (i := 0) (b := .index (.univ 0)) rfl)

theorem wrapTy {a} (h : Types dW [] a (.univ 0)) : Types dW [] (wrap a) (W a) := by
  have p := Derivation.intro (resolve := Selected) (conversion := true) (d := dW) (g := []) (key := "W") (f := tagged)
    (j := 0) (row := tagRow) (xs := [a]) rfl rfl (.cons (by
      simpa [Field.binding,Binder.index,Yuta.Term.subst,mapVars] using h) .nil)
  simpa [wrap,W,tagRow,Yuta.Term.subst,mapVars,lift_zero] using p

theorem indexedCounterexample :
    Declared dW ∧ Formed dW [] ∧ Types dW [] (wrap I) (W I) ∧ Types dW [] (wrap V) (W V) ∧
    Conv bad (W I) (W V) ∧ (∀ e ∈ bad, Moves dW [] e.1 e.2) ∧
    Conv bad I V ∧ ¬ Moves dW [] I V := by
  have v (g) : Types dW g V (.univ 0) := .fam (f := void) rfl .nil
  have wi := wrapTy (a := I) (.pi (v _) (v _))
  have wv := wrapTy (v [])
  have edge : Conv bad I V := .field (i := 0) (xs := [I]) (ys := [V]) (k := "W") (j := 0)
    (.known (.head _)) rfl rfl
  refine ⟨declaredW,.nil,wi,wv,?_,?_,edge,cannotMove declaredW rfl rfl⟩
  · simpa [W,Yuta.Term.subst,mapVars,lift_zero] using (Conv.inside (t := W (.var 0)) edge)
  · intro e m
    obtain rfl := List.mem_singleton.mp m
    intro A P l p h j
    have eq := (typeUnique wi h).trans (typeUnique j wv)
    have ne := Yuta.Metatheory.Compute.unique eq (by simp [W,I,V,Yuta.Metatheory.Compute.settled])
      (by simp [W,V,Yuta.Metatheory.Compute.settled])
    cases ne

#print axioms indexedCounterexample
#print axioms movesCounterexample
#print axioms fieldCounterexample
end Witness

namespace Choice


def bits : Decl := ⟨"B",0,none,⟨[],[⟨[],[]⟩,⟨[],[]⟩]⟩⟩
def d : Sig := ({} : Sig).data bits
def B := Expr.fam "B" []
def bit (i) := Expr.intro "B" i []
def g := [Binder.index B]
def E : Equations := [(.var 0,bit 0),(.var 0,bit 1)]

theorem declared : Declared d := by
  refine .data .nil (f := bits) ⟨by decide,rfl,rfl⟩ (by decide) ?_ True.intro True.intro ?_
  · simp [bits,familyScoped,scopedTel,fixedAt,Yuta.Term.motiveTy,mapVars,rowClosed]
  · intro r m
    simp [bits] at m
    subst r
    exact .nil

def arr (a b) := Expr.pi .many .index a b
def fn (a b) := Expr.lam .many .index a b
def F := arr B B
def idAt (a) := fn a (.var 0)
def U := Expr.univ 0
def test (x m p q) := Expr.elim "B" [[],[]] (fn B m) [p,q] x
def pick (x) := test x U B F

variable {G : Ctx} {x : Expr}
theorem typeB (G) : Types d G B U := .fam (f := bits) rfl .nil
theorem typeF (G) : Types d G F U := .pi (typeB _) (typeB _)
theorem zero (G) : Types d G (bit 0) B := .intro (f := bits) (row := ⟨[],[]⟩) rfl rfl .nil
theorem one (G) : Types d G (bit 1) B := .intro (f := bits) (row := ⟨[],[]⟩) rfl rfl .nil
theorem atB {i : Nat} (h : G[i]? = some (Binder.index B)) : Types d G (.var i) B := by
  simpa [lift,mapVars,B,Binder.index] using (Derivation.var (resolve := Selected) (conversion := true) (d := d) h)

theorem matched : Matched d g E := by
  intro p h
  simp [E] at h
  rcases h with rfl|rfl
  · exact ⟨⟨B,atB rfl,zero _⟩,.var,(by intro _ r; cases r),"B",0,[],rfl,by simp⟩
  · exact ⟨⟨B,atB rfl,one _⟩,.var,(by intro _ r; cases r),"B",1,[],rfl,by simp⟩

theorem testTy {m p q l} (h : Types d G x B) (t : Types d (.index B::G) m (.univ l))
    (a : Types d G p (Yuta.Term.subst [bit 0] m)) (b : Types d G q (Yuta.Term.subst [bit 1] m)) :
    Types d G (test x m p q) (Yuta.Term.subst [x] m) := by
  have beta (y) : Join (.app (fn B m) y) (Yuta.Term.subst [y] m) := Red.par (Red.beta) |>.join
  have mot : Types d G (fn B m) (.pi .many .index B (.univ l)) := .lam (typeB G) t
  refine Derivation.conv (.elim (f := bits) (ix := []) (l := l) rfl rfl rfl
    h (.refl _) rfl .zero (by simpa [bits,given,Yuta.Typing.motiveTy,B] using mot)
    (.branch (s := {}) rfl .zero ?_ (.branch (s := {}) rfl .zero ?_ .empty))) (beta x)
  · simpa [Branch.expected,Branch.goal,bits,given,apps,lift_zero,bit] using a.conv (beta _).symm
  · simpa [Branch.expected,Branch.goal,bits,given,apps,lift_zero,bit] using b.conv (beta _).symm

theorem pickTy (h : Types d G x B) : Types d G (pick x) U := by
  have m : Types d (.index B::G) U (.univ 1) := .univ
  simpa [pick,U,Yuta.Term.subst,mapVars] using
    (testTy h m (p := B) (q := F) (by simpa [U,Yuta.Term.subst,mapVars] using typeB G)
      (by simpa [U,Yuta.Term.subst,mapVars] using typeF G))

theorem left (m p q) : Red (test (bit 0) m p q) p :=
  .iota (b := p) (bits := []) rfl rfl rfl
theorem right (m p q) : Red (test (bit 1) m p q) q :=
  .iota (b := q) (bits := []) rfl rfl rfl

-- The input is constant, and the result type is chosen by the bit.
def into (A p q x) := test x (arr A (pick (.var 1))) p q
-- The domain is chosen by the bit, and the result is constant.
def out (A p q x) := test x (arr (pick (.var 0)) A) p q

def Closed (a : Expr) := ∀ s, run s a = a
theorem cb : Closed B := by intro s; simp [B]
theorem cf : Closed F := by intro s; simp [F,arr,B]

theorem intoTy {A p q} (cl : Closed A) (ty : ∀ G, Types d G A U) (h : Types d G x B)
    (a : Types d G p (arr A B)) (b : Types d G q (arr A F)) :
    Types d G (into A p q x) (arr A (pick (lift 1 x))) := by
  have mot : Types d (.index B::G) (arr A (pick (.var 1))) U :=
    .pi (ty _) (pickTy (atB rfl))
  have eq (y) : Yuta.Term.subst [y] (arr A (pick (.var 1))) = arr A (pick (lift 1 y)) := by
    simp [← runPlug,arr,pick,test,fn,B,F,U,up,plug]; exact cl _
  rw [← eq]
  apply testTy h mot
  · rw [eq]; simp only [bit,lift,mapVars,List.map_nil]; exact a.conv ((left U B F).par.join.symm.map (arr A) fun i => .pi (.same _) i)
  · rw [eq]; simp only [bit,lift,mapVars,List.map_nil]; exact b.conv ((right U B F).par.join.symm.map (arr A) fun i => .pi (.same _) i)

theorem outTy {A p q} (cl : Closed A) (ty : ∀ G, Types d G A U) (h : Types d G x B)
    (a : Types d G p (arr B A)) (b : Types d G q (arr F A)) :
    Types d G (out A p q x) (arr (pick x) A) := by
  have mot : Types d (.index B::G) (arr (pick (.var 0)) A) U :=
    .pi (pickTy (atB rfl)) (ty _)
  have eq (y) : Yuta.Term.subst [y] (arr (pick (.var 0)) A) = arr (pick y) A := by
    simp [← runPlug,arr,pick,test,fn,B,F,U,plug]; exact cl _
  rw [← eq]
  apply testTy h mot
  · rw [eq]; exact a.conv ((left U B F).par.join.symm.map (fun t => arr t A) fun i => .pi i (.same _))
  · rw [eq]; exact b.conv ((right U B F).par.join.symm.map (fun t => arr t A) fun i => .pi i (.same _))

def bf := fn B (idAt B)
def fb := fn F (bit 0)
def upCast (x z) := Expr.app (out F bf (idAt F) x) (.app (into B (idAt B) bf x) z)
def downCast (x z) := Expr.app (out B (idAt B) fb x) (.app (into F fb (idAt F) x) z)

theorem idB (G) : Types d G (idAt B) F := .lam (typeB G) (atB rfl)
theorem idF (G) : Types d G (idAt F) (arr F F) := by
  apply Derivation.lam (typeF G)
  simpa [lift,mapVars,F,B,arr,Binder.index] using
    (Derivation.var (resolve := Selected) (conversion := true) (d := d) (g := Binder.index F::G) (b := Binder.index F) (i := 0) rfl)
theorem tyBF (G) : Types d G bf (arr B F) := .lam (typeB G) (idB _)
theorem tyFB (G) : Types d G fb (arr F B) := .lam (typeF G) (zero _)

theorem call {a b f z} (cl : Closed b) (k : Types d G f (arr a b)) (j : Types d G z a) :
    Types d G (.app f z) b := by
  have h := Derivation.app (resolve := Selected) (conversion := true) k (Join.refl _) (.cons (by simpa [runEmpty] using j) .nil)
  rw [← runPlug,cl _] at h; exact h

theorem enter {A f z} (k : Types d G f (arr A (pick (lift 1 x)))) (j : Types d G z A) :
    Types d G (.app f z) (pick x) := by
  have h := Derivation.app (resolve := Selected) (conversion := true) k (Join.refl _) (.cons (by simpa [runEmpty] using j) .nil)
  have eq : pick (lift 1 x) = lift 1 (pick x) := by
    simp [pick,test,fn,B,F,arr,U,lift,mapVars]
  rw [eq,dropOne] at h; exact h

theorem castUp {z} (k : Types d G x B) (j : Types d G z B) : Types d G (upCast x z) F :=
  call cf (outTy cf typeF k (tyBF _) (idF _)) (enter (intoTy cb typeB k (idB _) (tyBF _)) j)
theorem castDown {z} (k : Types d G x B) (j : Types d G z F) : Types d G (downCast x z) B :=
  call cb (outTy cb typeB k (idB _) (tyFB _)) (enter (intoTy cf typeF k (tyFB _) (idF _)) j)

def delta := fn B (.app (upCast (.var 1) (.var 0)) (.var 0))
def loop := Expr.app delta (downCast (.var 0) delta)
def dup := fn B (.app (.var 0) (.var 0))
def omega := Expr.app dup dup

theorem deltaTy : Types d g delta F :=
  .lam (typeB _) (call cb (castUp (atB rfl) (atB rfl)) (atB rfl))
theorem loopTy : Types d g loop B := call cb deltaTy (castDown (atB rfl) deltaTy)

abbrev Path (n : Nat) := StepsOf (Step E n)

theorem chooseL (n m p q) : Path n (test (.var n) m p q) p := by
  have k := Step.known (E := E) (n := n) (a := .var 0) (b := bit 0) (.head _)
  simp [bit,lift,mapVars] at k
  exact .cons (.elimX k) (.cons (.red (left m p q)) .refl)

theorem chooseR (n m p q) : Path n (test (.var n) m p q) q := by
  have k := Step.known (E := E) (n := n) (a := .var 0) (b := bit 1) (.tail _ (.head _))
  simp [bit,lift,mapVars] at k
  exact .cons (.elimX k) (.cons (.red (right m p q)) .refl)

theorem applyId {n a f} (p : Path n f (idAt a)) (z) : Path n (.app f z) z := by
  have r : Red (.app (idAt a) z) (Yuta.Term.subst [z] (.var 0)) := .beta
  simp [Yuta.Term.subst,mapVars,lift_zero] at r
  exact (p.map (fun t => .app t z) Step.appL).trans (.cons (.red r) .refl)

theorem dupPath : Path 0 delta dup := by
  have q : Path 1 (upCast (.var 1) (.var 0)) (.var 0) :=
    (applyId (chooseR _ _ _ _) _).trans (applyId (chooseL _ _ _ _) _)
  have under {a b} (p : Path 1 a b) : Path 0 (fn B a) (fn B b) := by
    induction p with
    | refl => exact .refl
    | cons h _ ih => exact .cons (.lamR h) ih
  exact under (q.map (fun t => .app t (.var 0)) Step.appL)

theorem reachesLoop : Path 0 loop omega := by
  have q : Path 0 (downCast (.var 0) delta) delta :=
    (applyId (chooseL _ _ _ _) _).trans (applyId (chooseR _ _ _ _) _)
  exact (dupPath.map (fun t => .app t (downCast (.var 0) delta)) Step.appL).trans
    ((q.trans dupPath).map (Expr.app dup) Step.appR)

theorem spin : Step E 0 omega omega := by
  have r : Red omega (Yuta.Term.subst [dup] (.app (.var 0) (.var 0))) := .beta
  simpa [omega,Yuta.Term.subst,mapVars,lift_zero] using (Step.red (E := E) (n := 0) r)

theorem endsCounterexample : Declared d ∧ Formed d g ∧ Matched d g E ∧
    Types d g loop B ∧ ¬ Ends E loop := by
  refine ⟨declared,.cons .nil (typeB _),matched,loopTy,?_⟩
  have pass {a b} (p : Path 0 a b) : Ends E a → Ends E b := by
    induction p with
    | refl => exact id
    | cons r _ ih => exact fun h => ih (h.inv r)
  have stop {a} (h : Ends E a) : ¬ Step E 0 a a := by
    induction h with
    | intro t _ ih => exact fun r => ih t r r
  exact fun h => stop (pass reachesLoop h) spin

#print axioms endsCounterexample
end Choice

namespace Cycle


/-- An untyped substitution is enough for ruling out a syntactic Clash. -/
theorem models {E : Equations} {s : Sub} (m : ∀ e ∈ E, Join (run s e.1) (run s e.2))
    {a b} (c : Conv E a b) : Join (run s a) (run s b) := by
  refine Checked.least (r := fun a b => Join (run s a) (run s b)) (E := E) ?_ c
  constructor
  · exact fun r => (r.run s).par.join
  · exact fun h => m _ h
  · intro a b t h
    rw [runSub,runSub,List.map_singleton,List.map_singleton]
    exact joinOpen (.refl _) h
  · intro k j x y xs ys i h a b
    rw [runIntro,runIntro] at h
    exact Yuta.Admission.Many.meetAt (i := i) (meetIntro h).2.2 (by simp [a]) (by simp [b])
  · exact .refl _
  · exact Join.symm
  · exact Join.trans

def N := Expr.fam "N" []
def S (x : Expr) := Expr.intro "N" 0 [x]
def row : Row := ⟨[.child .index []],[]⟩
def family : Decl := ⟨"N",0,none,⟨[],[row]⟩⟩
def d : Sig := ({} : Sig).data family
def g : Ctx := [.index N,.index N]
def motive (a : Expr) := Expr.lam .many .index N a
def predArm := Expr.lam .once .index N (.var 0)
def predN (x : Expr) := Expr.elim "N" [[false]] (motive N) [predArm] x
def E : Equations := [(.var 1,S (.var 0)), (predN (.var 1), S (.var 0))]

theorem predRed (x) : Conv F (predN (S x)) x := by
  refine .trans (.red (.iota (b := predArm) (bits := [false]) rfl rfl rfl)) ?_
  have b : Red (.app predArm x) (Yuta.Term.subst [x] (.var 0)) := .beta
  simp [Yuta.Term.subst,mapVars,lift_zero] at b
  exact .red b

theorem cycle : Conv E (.var 0) (S (.var 0)) := by
  have h : Conv E (.var 1) (S (.var 0)) := .known (.head _)
  have u := Conv.inside (t := predN (.var 0)) h
  simp [predN,motive,predArm,N,S,Yuta.Term.subst,mapVars,lift_zero] at u
  exact .trans (.symm (predRed _)) (.trans (.symm u) (.known (.tail _ (.head _))))

def delta := Expr.lam .many .index N (S (.app (.var 0) (.var 0)))
def infN := Expr.app delta delta

theorem infUnfold : Join infN (S infN) := by
  have r : Red infN (Yuta.Term.subst [delta] (S (.app (.var 0) (.var 0)))) := .beta
  simpa [Yuta.Term.subst,S,mapVars,lift_zero,infN] using r.par.join

theorem noClash : ¬ Clash E := by
  have ok : ∀ e ∈ E, Join (run (fun _ => infN) e.1) (run (fun _ => infN) e.2) := by
    intro e h
    simp only [E,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl
    · simpa [S] using infUnfold
    · have p : Join (predN infN) (predN (S infN)) :=
        infUnfold.map predN fun h => .elim (.same _) (.same _) h
      have a : Red (predN (S infN)) (.app predArm infN) :=
        .iota (b := predArm) (bits := [false]) rfl rfl rfl
      have b : Red (.app predArm infN) (Yuta.Term.subst [infN] (.var 0)) := .beta
      simp [Yuta.Term.subst,mapVars,lift_zero] at b
      simpa [predN,motive,N,predArm,S,up] using
        p.trans (a.par.join.trans (b.par.join.trans infUnfold))
  rintro ⟨k,i,j,xs,ys,ne,c⟩
  have h := models ok c
  rw [runIntro,runIntro] at h
  exact ne (meetIntro h).2.1

theorem declared : Declared d := by
  refine .data .nil (f := family) ⟨by decide,rfl,rfl⟩ (by decide) ?_ True.intro True.intro ?_
  · simp [family,row,familyScoped,scopedTel,fixedAt,Yuta.Term.motiveTy,mapVars,Field.binding,rowClosed]
  · intro r m
    obtain rfl := List.mem_singleton.mp m
    exact ⟨.nil,.nil⟩

theorem typeN (g) : Types d g N (.univ 0) := .fam (f := family) rfl .nil
theorem formed : Formed d g := .cons (.cons .nil (typeN _)) (typeN _)
theorem atN {g i} (e : g[i]? = some (Binder.index N)) : Types d g (.var i) N := by
  simpa [N,lift,mapVars,Binder.index] using Derivation.var (resolve := Selected) (conversion := true) (d := d) e
theorem succN {g x} (h : Types d g x N) : Types d g (S x) N :=
  .intro (f := family) (row := row) rfl rfl (.cons (by simpa [N,Field.binding,runEmpty] using h) .nil)

theorem constBeta (a x : Expr) (cl : Yuta.Term.subst [x] a = a) : Join (.app (motive a) x) a := by
  have r : Red (.app (motive a) x) (Yuta.Term.subst [x] a) := .beta
  rw [cl] at r
  exact r.par.join

theorem predType : Types d g (predN (.var 1)) N := by
  have br : Types d g predArm (.pi .once .index N N) :=
    .lam (typeN _) (atN rfl)
  have mot : Types d g (motive N) (.pi .many .index N (.univ 0)) :=
    .lam (typeN _) (typeN _)
  refine Derivation.conv (.elim (f := family) (ix := []) (l := 0) rfl rfl rfl
    (atN rfl) (.refl _) rfl .zero (by simpa [family,given,Yuta.Typing.motiveTy,N] using mot) (.branch (s := ({} : Branch).push
      [({} : Branch).arg ⟨.index,N⟩] []) rfl .zero ?_ .empty))
    (constBeta N _ (by simp [N,Yuta.Term.subst,mapVars]))
  refine br.conv ?_
  simp [Branch.expected,Branch.goal,Branch.push,Branch.arg,row,given,apps,N,motive,lift,Yuta.Term.subst,mapVars]
  exact (Join.refl _).trans
    ((constBeta N _ (by simp [N,Yuta.Term.subst,mapVars])).symm.map
      (fun t => .pi .once .index N t) (fun h => .pi (.same _) h))

theorem matched : Matched d g E := by
  intro e mem
  simp only [E,List.mem_cons,List.not_mem_nil,or_false] at mem
  have age : ∀ i ∈ [0], ∀ n, Surface.uses n (.var 1) = true → i < n := by
    simp [Surface.uses,Surface.anyVar,mapVars]
  have ir {t} (j : Types d g t N) (n : Yuta.Metatheory.Compute.settled t = true) : Total.Irreducible t := by
    intro u r
    cases Yuta.Metatheory.Compute.stable r.par n
    exact Total.noSelf (strong declared formed j) r
  rcases mem with rfl|rfl
  · exact ⟨⟨_,atN rfl,succN (atN rfl)⟩,.var,ir (atN rfl) (by simp [Compute.settled]),_,_,[0],rfl,age⟩
  · refine ⟨⟨_,predType,succN (atN rfl)⟩,.elim .var,ir predType (by simp [Compute.settled,step,predArm,predN,N,motive]),_,_,[0],rfl,?_⟩
    simp [Surface.uses,Surface.anyVar,predN,motive,predArm,N,mapVars]
end Cycle

namespace Cycle


-- The binder is fresh with respect to every rule, even rules whose
-- endpoints are not typed. No ground rule can touch its bound variable.
def arrow (l) := Expr.pi .many .index (.univ l) (.univ l)
def bind (l) (x) := Expr.lam .many .index (arrow l) x
def push : Nat → Expr → Expr
  | 0,x => x
  | n+1,x => .app (.var 0) (push n x)
def arm (l) := Expr.lam .once .index N
  (.lam .once .index (.univ l) (.app (.var 2) (.var 0)))
def foldN (l) (x) := Expr.elim "N" [[true]] (motive (.univ l)) [arm l] x
def iter (l n) := bind l (push n (foldN l (.var 1)))
def ctx (l) := Binder.index (arrow l) :: g

theorem arrowTy (l) : Types d g (arrow l) (.univ (l+1)) := by
  rw [← Nat.max_self (l+1)]
  exact .pi .univ .univ

theorem applyVar {G i l x} (h : G[i]? = some (Binder.index (arrow l)))
    (j : Types d G x (.univ l)) : Types d G (.app (.var i) x) (.univ l) := by
  have b : Types d G (.var i) (arrow l) := by
    simpa [lift,mapVars,Binder.index,arrow] using (Derivation.var (resolve := Selected) (conversion := true) (d := d) h)
  have a : Types d G (.app (.var i) x) (Yuta.Term.subst [x] (.univ l)) :=
    .app b (.refl _) (.cons (by simpa [runEmpty] using j) .nil)
  simpa [Yuta.Term.subst,mapVars] using a

theorem foldType (l) : Types d (ctx l) (foldN l (.var 1)) (.univ l) := by
  have br : Types d (ctx l) (arm l)
      (.pi .once .index N (.pi .once .index (.univ l) (.univ l))) := by
    refine .lam (typeN _) (.lam .univ (applyVar rfl ?_))
    simpa [lift,mapVars,Binder.index] using (Derivation.var (resolve := Selected) (conversion := true) (d := d) (i := 0)
      (b := .index (.univ l)) (g := (.index (.univ l))::(.index N)::ctx l) rfl)
  have mot : Types d (ctx l) (motive (.univ l)) (.pi .many .index N (.univ (l+1))) :=
    .lam (typeN _) .univ
  let start : Branch := {}
  let scope := start.push ((start.arg ⟨.index,N⟩).descend (start.ih (motive (.univ l)) [])) [.index]
  refine Derivation.conv (.elim (f := family) (ix := []) (l := l+1) rfl rfl rfl
    (atN rfl) (.refl _) rfl .zero (by simpa [family,given,Yuta.Typing.motiveTy,N] using mot)
    (.branch (s := scope) rfl .zero ?_ .empty))
    (constBeta (.univ l) _ (by simp [Yuta.Term.subst,mapVars]))
  refine br.conv ?_
  simp [scope,start,Branch.expected,Branch.goal,Branch.push,Branch.arg,Branch.ih,
    Binder.descend,keep,row,given,apps,N,motive,lift,Yuta.Term.subst,mapVars]
  apply Join.symm
  apply Par.join
  refine .pi (.same _) (.pi ?_ ?_)
  all_goals
    have beta (x : Expr) : Par (.app (motive (.univ l)) x) (Expr.univ l) := by
      have h : Red (.app (motive (.univ l)) x) (Yuta.Term.subst [x] (.univ l)) := .beta
      simpa [Yuta.Term.subst,mapVars] using h.par
    exact beta _

theorem iterType (l n) : Types d g (iter l n) (.pi .many .index (arrow l) (.univ l)) := by
  refine .lam (arrowTy l) ?_
  induction n with
  | zero => exact foldType l
  | succ n ih => exact applyVar rfl ih

theorem iterNext (l n) : Conv E (iter l n) (iter l (n+1)) := by
  have c := Conv.inside (t := bind l (push n (foldN l (.var 1)))) cycle
  have sub (x : Expr) (j : Nat) :
      Yuta.Term.subst [x] (bind l (push j (foldN l (.var 1)))) =
        bind l (push j (foldN l (lift 1 x))) := by
    simp only [Yuta.Term.subst,bind,arrow,mapVars]
    induction j with
    | zero => simp [push,foldN,motive,arm,N,mapVars]
    | succ j ih => simp only [push,mapVars, Nat.zero_lt_succ,ite_true] at *
                   simp_all
  rw [sub,sub] at c
  simp [lift,mapVars,S] at c
  refine .trans c ?_
  have pushRed {a b} (r : Red a b) (j) : Red (bind l (push j a)) (bind l (push j b)) := by
    apply Red.lamR
    induction j with
    | zero => exact r
    | succ j ih => exact .appR ih
  have iota : Red (foldN l (S (.var 1))) (.app (.app (arm l) (.var 1)) (foldN l (.var 1))) :=
    .iota (b := arm l) (bits := [true]) rfl rfl rfl
  have b : Red (.app (arm l) (.var 1))
      (Yuta.Term.subst [.var 1] (.lam .once .index (.univ l) (.app (.var 2) (.var 0)))) := .beta
  have r : Red (.app (.lam .once .index (.univ l) (.app (.var 1) (.var 0))) (foldN l (.var 1)))
      (Yuta.Term.subst [foldN l (.var 1)] (.app (.var 1) (.var 0))) := .beta
  simp [Yuta.Term.subst,mapVars,lift_zero] at b r
  have eq : ∀ j, push j (.app (.var 0) (foldN l (.var 1))) = push (j+1) (foldN l (.var 1)) := by
    intro j; induction j with
    | zero => rfl
    | succ j ih => exact congrArg (Expr.app (.var 0)) ih
  unfold iter
  rw [← eq]
  exact .trans (.red (pushRed iota n)) (.trans (.red (pushRed (.appL b) n)) (.red (pushRed r n)))

def level : Expr → Nat
  | .univ i | .pi _ _ (.univ i) _ | .lam _ _ (.pi _ _ (.univ i) _) _ => i
  | _ => 0

def FreshAt (R : Equations) (l : Nat) := ∀ e ∈ R, level e.1 < l

theorem fresh (R) : ∃ l, FreshAt R l := by
  induction R with
  | nil => exact ⟨0,by intro _ m; cases m⟩
  | cons e R ih =>
    obtain ⟨l,h⟩ := ih
    refine ⟨max (level e.1 + 1) l,?_⟩
    intro p m
    rcases List.mem_cons.mp m with rfl|m
    · omega
    · have := h p m; omega

variable {R : Equations} {l : Nat}

theorem noUniv (f : FreshAt R l) {n w} : ¬ Step R n (.univ l) w := by
  intro s
  generalize e : Expr.univ l = z at s
  cases s <;> try contradiction
  · subst z; rename_i h; cases h
  · rename_i a b m
    have lt := f _ m
    cases a <;> simp [lift,mapVars] at e
    rcases e with rfl
    exact Nat.lt_irrefl _ lt

theorem noArrow (f : FreshAt R l) {w} : ¬ Step R 0 (arrow l) w := by
  intro s
  generalize e : arrow l = z at s
  cases s <;> try contradiction
  · subst z; rename_i h; cases h <;> rename_i r <;> cases r
  · rename_i a b m
    rw [lift_zero] at e
    subst a
    exact Nat.lt_irrefl _ (f _ m)
  · cases e; exact noUniv f (by assumption)
  · cases e; exact noUniv f (by assumption)

theorem underBind (f : FreshAt R l) {t w} (s : Step R 0 (bind l t) w) :
    ∃ u, w = bind l u ∧ Step R 1 t u := by
  generalize e : bind l t = z at s
  cases s <;> try contradiction
  · subst z; rename_i h
    cases h with
    | lamL r => exact (noArrow f (.red r)).elim
    | lamR r => exact ⟨_,rfl,.red r⟩
  · rename_i a b m
    rw [lift_zero] at e
    subst a
    exact (Nat.lt_irrefl _ (f _ m)).elim
  · cases e; exact (noArrow f (by assumption)).elim
  · cases e; exact ⟨_,rfl,by assumption⟩

theorem noBound {w} : ¬ Step R 1 (.var 0) w := by
  intro s
  generalize e : Expr.var 0 = z at s
  cases s <;> try contradiction
  · subst z; rename_i h; cases h
  · rename_i a b m
    cases a <;> simp [lift,mapVars] at e

theorem underApp {t w} (s : Step R 1 (.app (.var 0) t) w) :
    ∃ u, w = .app (.var 0) u ∧ Step R 1 t u := by
  generalize e : Expr.app (.var 0) t = z at s
  cases s <;> try contradiction
  · subst z; rename_i h
    cases h with
    | appL r => cases r
    | appR r => exact ⟨_,rfl,.red r⟩
  · rename_i a b m
    cases a <;> simp [lift,mapVars] at e
    rename_i a b
    cases a <;> simp [mapVars] at e
  · cases e; exact (noBound (by assumption)).elim
  · cases e; exact ⟨_,rfl,by assumption⟩

theorem guardStep {n t w} (s : Step R 1 (push n t) w) : ∃ u, w = push n u := by
  induction n generalizing w with
  | zero => exact ⟨_,rfl⟩
  | succ n ih =>
    obtain ⟨_,rfl,q⟩ := underApp s
    obtain ⟨u,rfl⟩ := ih q
    exact ⟨_,rfl⟩

theorem guardSteps (f : FreshAt R l) {n t w} (s : Steps R (bind l (push n t)) w) :
    ∃ u, w = bind l (push n u) := by
  generalize e : bind l (push n t) = z at s
  induction s generalizing t with
  | refl => exact ⟨_,e.symm⟩
  | cons a _ ih =>
    subst e
    obtain ⟨_,rfl,q⟩ := underBind f a
    obtain ⟨_,rfl⟩ := guardStep q
    exact ih rfl

theorem large (l n t) : n < sizeOf (bind l (push n t)) := by
  suffices n < sizeOf (push n t) by simp [bind]; omega
  induction n with
  | zero => cases t <;> simp [push] <;> omega
  | succ n ih => simp [push]; omega

theorem normal {t} (s : Ends R t) : ∃ v, Steps R t v ∧ ∀ w, ¬ Step R 0 v w := by
  induction s with
  | intro t _ ih =>
    by_cases ex : ∃ u, Step R 0 t u
    · obtain ⟨u,h⟩ := ex
      obtain ⟨v,p,k⟩ := ih u h
      exact ⟨_,.cons h p,k⟩
    · exact ⟨_,.refl,fun w r => ex ⟨w,r⟩⟩

theorem closureCounterexample :
    Declared d ∧ Formed d g ∧ Matched d g E ∧
    ¬ (Clash E ∨ ∃ R : Equations, (∀ a b, Conv R a b ↔ Conv E a b) ∧
      (∀ t a, Types d g t a → Ends R t) ∧
      ∀ t u v a b, Types d g t a → Types d g u b → Steps R t v → (∀ w, ¬ Step R 0 v w) →
        (Conv E t u ↔ Steps R u v)) := by
  refine ⟨declared,formed,matched,?_⟩
  rintro (c|⟨R,_,sn,complete⟩)
  · exact noClash c
  obtain ⟨l,f⟩ := fresh R
  obtain ⟨v,p,k⟩ := normal (sn _ _ (iterType l 0))
  have all : ∀ n, Conv E (iter l 0) (iter l n) := by
    intro n; induction n with
    | zero => exact .refl
    | succ n ih => exact .trans ih (iterNext l n)
  have q := (complete _ _ _ _ _ (iterType l 0) (iterType l (sizeOf v)) p k).mp (all _)
  obtain ⟨u,h⟩ := guardSteps f q
  have lt := large l (sizeOf v) u
  rw [← h] at lt
  exact Nat.lt_irrefl _ lt

#print axioms closureCounterexample
end Cycle

end Research.MatchEquations
