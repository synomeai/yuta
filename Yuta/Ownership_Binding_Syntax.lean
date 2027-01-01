import Yuta.Ownership_Binding_Account

/-! An intrinsically typed telescope fragment. Pure expressions and
indices are represented in Lean. Computations have explicit syntax.
A newly bound value lives in the second projection of the extended
environment. An effectful result can escape in a dependent pair. -/
namespace Binding
abbrev Ty (G : Type) := G → Type
abbrev Val {G : Type} (A : Ty G) := ∀ g, A g
abbrev Ext (G : Type) (A : Ty G) := Sigma A
abbrev lift {G D : Type} (s : D → G) (A : Ty G) : Ext D (A ∘ s) → Ext G A :=
  fun z => ⟨s z.1,z.2⟩
abbrev inst {G : Type} {A : Ty G} (v : Val A) (g : G) : Ext G A := ⟨g,v g⟩

structure Packet (X : Type) where
  value : X
  events : List Event

abbrev PiT {G : Type} (A : Ty G) (B : Ty (Ext G A)) (g : G) :=
  (x : A g) → Packet (B ⟨g,x⟩)
abbrev SumT {G : Type} (A : Ty G) (B : Ty (Ext G A)) (g : G) :=
  (x : A g) × B ⟨g,x⟩

inductive Code : (G : Type) → Ty G → Type 1 where
  | ret {G : Type} {A : Ty G} (v : Val A) : Code G A
  | act {G : Type} {A : Ty G} (e : G → Event) (t : Code G A) : Code G A
  | bind {G : Type} {A : Ty G} {B : Ty (Ext G A)}
      (a : Code G A) (b : Code (Ext G A) B) : Code G (SumT A B)
  | lam {G : Type} {A : Ty G} {B : Ty (Ext G A)}
      (b : Code (Ext G A) B) : Code G (PiT A B)
  | app {G : Type} {A : Ty G} {B : Ty (Ext G A)}
      (f : Code G (PiT A B)) (x : Val A) : Code G (B ∘ inst x)
  | map {G : Type} {A B : Ty G} (f : ∀ g, A g → B g) (a : Code G A) : Code G B

namespace Code
variable {G D E : Type} {A : Ty G} {B : Ty (Ext G A)}

/-- A substitution changes the result family as well as the term. -/
def sub {G D : Type} {A : Ty G} (s : D → G) : Code G A → Code D (A ∘ s)
  | .ret v => .ret (fun d => v (s d))
  | .act e t => .act (e ∘ s) (sub s t)
  | .bind a b => .bind (sub s a) (sub (lift s _) b)
  | .lam b => .lam (sub (lift s _) b)
  | @Code.app _ A B f x => @Code.app D (A ∘ s) (B ∘ lift s A) (sub s f) (fun d => x (s d))
  | .map f a => .map (fun d => f (s d)) (sub s a)

theorem sub_id (t : Code G A) : sub id t = t := by
  induction t <;> simp only [sub,Function.comp_id] <;> congr

theorem sub_comp (t : Code G A) (s : D → G) (u : E → D) :
    sub u (sub s t) = sub (s ∘ u) t := by
  induction t generalizing D E with
  | ret => rfl
  | act _ _ ih => exact congrArg (act _) (ih s u)
  | bind _ _ i j => simp only [sub,i,j]; rfl
  | lam _ ih => simp only [sub,ih]; rfl
  | app _ _ ih => simp only [sub,ih]; rfl
  | map _ _ ih => simp only [sub,ih]; rfl

theorem under_binder (t : Code (Ext G A) B) (s : D → G) (x : Val (A ∘ s)) :
    sub (inst x) (sub (lift s A) t) = sub (fun d => ⟨s d,x d⟩) t :=
  sub_comp t _ _

/-- Effect-free calculation of a result and its ordered demands.
Constructing a lambda charges nothing. Applying it runs its latent events. -/
def plan {G : Type} {A : Ty G} : Code G A → (g : G) → Packet (A g)
  | .ret v, g => ⟨v g,[]⟩
  | .act e t, g => ⟨(plan t g).value,e g :: (plan t g).events⟩
  | .bind a b, g =>
      let x := plan a g
      let y := plan b ⟨g,x.value⟩
      ⟨⟨x.value,y.value⟩,x.events ++ y.events⟩
  | .lam b, g => ⟨fun x => plan b ⟨g,x⟩,[]⟩
  | .app f x, g =>
      let c := plan f g
      let y := c.value (x g)
      ⟨y.value,c.events ++ y.events⟩
  | .map f a, g => ⟨f g (plan a g).value,(plan a g).events⟩

theorem natural (t : Code G A) (s : D → G) (d : D) :
    plan (sub s t) d = plan t (s d) := by
  induction t generalizing D with
  | ret => rfl
  | lam _ ih =>
    simp only [sub,plan]
    congr 1
    funext x
    exact ih _ _
  | bind a b i j =>
    simp only [sub,plan]
    rw [i s d, j (lift s _)]
  | _ => simp only [sub,plan, *] <;> rfl

theorem beta (b : Code (Ext G A) B) (x : Val A) (g : G) :
    plan (.app (.lam b) x) g = plan (sub (inst x) b) g := by
  rw [natural]; rfl
end Code
end Binding
