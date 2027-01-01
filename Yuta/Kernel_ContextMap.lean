import Yuta.Kernel_SubstitutionAction

/-! Context maps use only the variable rule and weakening of the target judgment. -/
namespace Yuta.Metatheory
open Yuta.Term

theorem wkType (s : Sub) (n : Nat) (a : Expr) :
    run (up s) (lift (n+1) a) = lift 1 (run s (lift n a)) := by
  rw [← lift_add]
  exact runLift s 1 _

variable {J : Ctx → Expr → Expr → Prop} {s : Sub} {g h : Ctx}

/-- The image of a variable has the substituted type of its declaration. -/
def ImageAt (J : Ctx → Expr → Expr → Prop) (s : Sub) (g h : Ctx) (i : Nat) :=
  ∀ b, g[i]? = some b → J h (s i) (run s (lift (i+1) b.ty))

/-- Every variable has an image in the target judgment. -/
def ContextMap (J : Ctx → Expr → Expr → Prop) (s : Sub) (g h : Ctx) :=
  ∀ i, ImageAt J s g h i

theorem ContextMap.empty : ContextMap J s [] h :=
  fun i b e => by simp at e

/-- Removing a source binder shifts both the lookup and its type. -/
theorem ImageAt.succ_iff {b : Binder} {i : Nat} :
    ImageAt J s (b :: g) h (i+1) ↔ ImageAt J (s ∘ Nat.succ) g h i := by
  unfold ImageAt
  simp only [List.getElem?_cons_succ, ← lift_add (i+1) 1, runTail, Function.comp_apply]

/-- A dependent tuple is determined by its tail and its head at the
type instantiated by that tail. No closure property of J is required. -/
theorem ContextMap.cons_iff {b : Binder} :
    ContextMap J s (b :: g) h ↔
      ContextMap J (s ∘ Nat.succ) g h ∧ J h (s 0) (run (s ∘ Nat.succ) b.ty) := by
  constructor
  · intro m
    exact ⟨fun i => ImageAt.succ_iff.mp (m (i+1)), by simpa only [Nat.zero_add,runTail] using m 0 b rfl⟩
  · rintro ⟨tail,head⟩ (_|i)
    · intro c e; cases e; rw [runTail]; exact head
    · exact ImageAt.succ_iff.mpr (tail i)

theorem ContextMap.push_iff {b : Binder} {x : Expr} :
    ContextMap J (Sub.put s x) (b :: g) h ↔ ContextMap J s g h ∧ J h x (run s b.ty) :=
  ContextMap.cons_iff

theorem ContextMap.snoc {b : Binder} {x : Expr} (m : ContextMap J s g h) (t : J h x (run s b.ty)) :
    ContextMap J (Sub.put s x) (b :: g) h :=
  ContextMap.push_iff.mpr ⟨m,t⟩

theorem ContextMap.comp {r : Sub} {k : Ctx} (m : ContextMap J s g h)
    (move : ∀ {t a}, J h t a → J k (run r t) (run r a)) :
    ContextMap J (run r ∘ s) g k := by
  intro i b e
  rw [← runRun]
  exact move (m i b e)

/-- A renaming requires an actual variable with exactly the declared type.
This judgment needs no typing or conversion theorem. -/
def VarAt (h : Ctx) (t a : Expr) :=
  ∃ j c, h[j]? = some c ∧ t = .var j ∧ a = lift (j+1) c.ty

def Ren := ContextMap VarAt

theorem Ren.shift (g : Ctx) (b : Binder) : Ren (fun i => .var (i+1)) g (b::g) :=
  fun i c e => ⟨i+1,c,by simpa using e,rfl,by rw [runShift,lift_add]⟩

section
variable (var : ∀ {g : Ctx} {i : Nat} {b}, g[i]? = some b → J g (.var i) (lift (i+1) b.ty))
variable (wk : ∀ {g t a}, J g t a → ∀ b, J (b::g) (lift 1 t) (lift 1 a))
include var

theorem ContextMap.refl : ContextMap J Expr.var g g := by
  intro i b e
  rw [idRun]
  exact var e

theorem ContextMap.single_iff {b : Binder} {x : Expr} :
    ContextMap J (plug [x]) (b :: g) g ↔ J g x b.ty := by
  have nil : plug [] = Expr.var := by funext i; simp [plug]
  rw [← plugSnoc,nil,ContextMap.push_iff,idRun]
  exact and_iff_right (ContextMap.refl var)

theorem VarAt.toJudgment {t a} (v : VarAt g t a) : J g t a := by
  obtain ⟨_,_,found,rfl,rfl⟩ := v
  exact var found

theorem Ren.images (r : Ren s g h) : ContextMap J s g h :=
  fun i b e => VarAt.toJudgment var (r i b e)

/-- Opening a pair replaces the head by a pair of variables and shifts the tail. -/
theorem ContextMap.expose {P : Expr} {x y : Binder}
    (pk : J (y::x::g) (.pack (lift 2 P) (.var 1) (.var 0)) (lift 2 P)) :
    ContextMap J (openPair P) (.index P::g) (y::x::g) := by
  intro i v e
  cases i with
  | zero =>
    simp at e; subst v
    rw [openPair_lift]; exact pk
  | succ i =>
    rw [← lift_add (i+1) 1,openPair_lift,lift_add]
    exact var (i := i+2) e

include wk

/-- The two cases also apply when only the free variables require images. -/
theorem ImageAt.bind (a : Binder) :
    ImageAt J (up s) (a::g) (onBinder s a::h) 0 ∧
    ∀ i, ImageAt J s g h i → ImageAt J (up s) (a::g) (onBinder s a::h) (i+1) := by
  constructor
  · intro b e
    simp at e
    subst b
    rw [up,show run (up s) (lift 1 a.ty) = lift 1 (run s a.ty) from runLift s 1 _]
    exact var (b := onBinder s a) rfl
  · intro i w b e
    rw [up,wkType]
    exact wk (w b (by simpa using e)) _

theorem ContextMap.bind (w : ContextMap J s g h) (a : Binder) :
    ContextMap J (up s) (a::g) (onBinder s a::h) := by
  obtain ⟨first,next⟩ := ImageAt.bind (s := s) (g := g) (h := h) var wk a
  exact fun i => Nat.casesOn i first (fun j => next j (w j))
end

theorem VarAt.here {i : Nat} {b} (e : g[i]? = some b) :
    VarAt g (.var i) (lift (i+1) b.ty) := ⟨i,b,e,rfl,rfl⟩

theorem VarAt.weaken {t a} (v : VarAt g t a) (b : Binder) :
    VarAt (b::g) (lift 1 t) (lift 1 a) := by
  obtain ⟨j,c,e,rfl,rfl⟩ := v
  exact ⟨j+1,c,by simpa using e,by simp [lift,mapVars],by rw [lift_add]⟩

theorem renNext (w : Ren s g h) (a : Binder) :
    Ren (up s) (a::g) (onBinder s a::h) :=
  ContextMap.bind VarAt.here VarAt.weaken w a

end Yuta.Metatheory
