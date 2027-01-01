import Yuta.Kernel_CoGeneration_Observation

namespace HoleOrigin
open CoGeneration
variable {I : Type} {S : Sig I} {X Y Z : I → Type} {i : I}

/-- Stop generation at a required judgment and name its supplier.
Different outstanding premises may be assigned the same name. -/
inductive Part (S : Sig I) (X : I → Type) : I → Type where
  | stop {i : I} (x : X i) : Part S X i
  | step {i : I} (a : S.Rule i) (k : ∀ p, Part S X (S.next i a p)) : Part S X i

def extend {A : I → Type} (b : Alg S A) (f : ∀ i, X i → A i) :
    ∀ i, Part S X i → A i
  | i, .stop x => f i x
  | i, .step a k => b i a (fun p => extend b f _ (k p))

theorem unique {A : I → Type} (b : Alg S A) (f : ∀ i, X i → A i)
    (h : ∀ i, Part S X i → A i) (z : ∀ i x, h i (.stop x) = f i x)
    (s : ∀ i a k, h i (.step a k) = b i a (fun p => h _ (k p))) :
    h = extend b f := by
  funext i t
  induction t with
  | stop x => exact z _ x
  | step a k ih => rw [s,extend]; exact congrArg _ (funext ih)

def graft (f : ∀ i, X i → Part S Y i) := extend (S := S) (A := Part S Y)
  (fun _ a k => .step a k) f

def finish (S : Sig I) (f : ∀ i, X i → Tree S i) := extend (S := S) (A := Tree S)
  (fun _ a k => .node a k) f

theorem unit (t : Part S X i) : graft (fun _ x => .stop x) i t = t := by
  induction t with
  | stop => rfl
  | step a k ih => exact congrArg (Part.step a) (funext ih)

theorem fusion {A : I → Type} (b : Alg S A) (f : ∀ i, X i → Part S Y i)
    (g : ∀ i, Y i → A i) (t : Part S X i) :
    extend b g i (graft f i t) = extend b (fun j x => extend b g j (f j x)) i t := by
  induction t with
  | stop => rfl
  | step a k ih => exact congrArg (b _ a) (funext ih)

theorem assoc (f : ∀ i, X i → Part S Y i) (g : ∀ i, Y i → Part S Z i)
    (t : Part S X i) :
    graft g i (graft f i t) = graft (fun j x => graft g j (f j x)) i t :=
  fusion (A := Part S Z) (fun _ a k => .step a k) f g t

/-- Eliminate an actual subset of subderivations by stopping at the
first marked node. Names are the removed trees themselves. -/
def cut (mark : ∀ i, Tree S i → Bool) : ∀ i, Tree S i → Part S (Tree S) i
  | i, .node a k => if mark i (.node a k) then .stop (.node a k)
      else .step a (fun p => cut mark _ (k p))

theorem restore (mark : ∀ i, Tree S i → Bool) (t : Tree S i) :
    finish S (fun _ x => x) i (cut mark i t) = t := by
  induction t with
  | node a k ih =>
    rw [cut]
    split
    · rfl
    · exact congrArg (Tree.node a) (funext ih)

/-- Outstanding occurrences retain the entire path of premise positions. -/
def Occ : ∀ {i}, Part S X i → Type
  | _, .stop _ => Unit
  | _, .step _ k => Σ p, Occ (k p)

def label : ∀ {i} (t : Part S X i), Occ t → Sigma X
  | i, .stop x, _ => ⟨i,x⟩
  | _, .step _ k, z => label (k z.1) z.2

def Uses (t : Part S X i) (j : I) (x : X j) := ∃ u, label t u = ⟨j,x⟩

theorem stopUses {j : I} (x : X i) (y : X j) :
    Uses (S := S) (.stop x) j y ↔ (⟨i,x⟩ : Sigma X) = ⟨j,y⟩ :=
  ⟨fun ⟨_,e⟩ => e,fun e => ⟨(),e⟩⟩

theorem stepUses (a : S.Rule i) (k : ∀ p, Part S X (S.next i a p)) (j : I) (x : X j) :
    Uses (.step a k) j x ↔ ∃ p, Uses (k p) j x :=
  ⟨fun ⟨⟨p,u⟩,e⟩ => ⟨p,u,e⟩,fun ⟨p,u,e⟩ => ⟨⟨p,u⟩,e⟩⟩

theorem chain (f : ∀ i, X i → Part S Y i) (t : Part S X i) (j : I) (y : Y j) :
    Uses (graft f i t) j y ↔ ∃ k x, Uses t k x ∧ Uses (f k x) j y := by
  induction t with
  | stop x =>
    simp only [stopUses]
    constructor
    · exact fun e => ⟨_,x,rfl,e⟩
    · rintro ⟨k,z,e,h⟩; cases e; exact h
  | step a k ih =>
    change Uses (.step a (fun p => graft f _ (k p))) j y ↔ _
    simp only [stepUses,ih]
    exact ⟨fun ⟨p,l,x,e,h⟩ => ⟨l,x,⟨p,e⟩,h⟩,fun ⟨l,x,⟨p,e⟩,h⟩ => ⟨p,l,x,e,h⟩⟩
end HoleOrigin
