import YutaB9

namespace Yuta.R1
namespace Ability
variable {X Y Z : Type}
abbrev Pred (X : Type) := X → Prop
abbrev Menu (X : Type) := Pred X → Prop
def sub (a b : Pred X) := ∀ x, a x → b x
def win (m : Menu X) (g : Pred X) := ∃ a, m a ∧ sub a g
def improves (m n : Menu X) := ∀ g, win m g → win n g

theorem criterion (m n : Menu X) :
    improves m n ↔ ∀ a, m a → ∃ b, n b ∧ sub b a := by
  constructor
  · exact fun h a u => h a ⟨a,u,fun _ e => e⟩
  · rintro h g ⟨a,v,t⟩
    obtain ⟨b,u,s⟩ := h a v
    exact ⟨b,u,fun x e => t x (s x e)⟩

def minimal (m : Menu X) (a : Pred X) :=
  m a ∧ ∀ b, m b → sub b a → sub a b
def based (m : Menu X) := ∀ a, m a → ∃ b, minimal m b ∧ sub b a
theorem recover (m : Menu X) (a : Pred X) : minimal (win m) a ↔ minimal m a := by
  constructor
  · rintro ⟨⟨b,t,u⟩,h⟩
    have e := h b ⟨b,t,fun _ v => v⟩ u
    have eq : a = b := funext fun x => propext ⟨e x,u x⟩
    exact ⟨eq.symm ▸ t,fun c w => h c ⟨c,w,fun _ v => v⟩⟩
  · rintro ⟨t,h⟩
    refine ⟨⟨a,t,fun _ v => v⟩,?_⟩
    rintro b ⟨c,w,s⟩ u x e
    exact s x (h c w (fun y v => u y (s y v)) x e)

theorem normal (m : Menu X) (h : based m) : win (minimal m) = win m := by
  funext g
  apply propext
  constructor
  · rintro ⟨a,t,u⟩
    exact ⟨a,t.1,u⟩
  · exact (criterion m (minimal m)).mpr h g

theorem complete (m n : Menu X) (h : based m) (k : based n) :
    win m = win n ↔ minimal m = minimal n := by
  constructor
  · intro e
    funext a
    apply propext
    rw [← recover,← recover n,e]
  · intro e
    exact (normal m h).symm.trans ((congrArg win e).trans (normal n k))

-- Always a smaller tail, so an infinite menu can lose all generators.
def tails : Menu Nat := fun a => ∃ k : Nat, a = fun i => k ≤ i
theorem noBase : (win tails (fun _ => True)) ∧ ¬ ∃ a, minimal tails a := by
  constructor
  · exact ⟨_,⟨0,rfl⟩,fun _ _ => trivial⟩
  · rintro ⟨a,⟨k,rfl⟩,h⟩
    have e : k+1 ≤ k := h _ ⟨k+1,rfl⟩ (fun _ l => Nat.le_trans (Nat.le_succ _) l) k (Nat.le_refl _)
    omega

-- Concrete continuation policy sees the intermediate value.
def bind (m : Menu X) (n : X → Menu Y) : Menu Y :=
  fun b => ∃ a, m a ∧ ∃ p : X → Pred Y, (∀ x, a x → n x (p x)) ∧
    b = fun y => ∃ x, a x ∧ p x y
theorem bindLaw (m : Menu X) (n : X → Menu Y) (g : Pred Y) :
    win (bind m n) g ↔ win m (fun x => win (n x) g) := by
  constructor
  · rintro ⟨_,⟨a,t,p,l,rfl⟩,h⟩
    exact ⟨a,t,fun x v => ⟨p x,l x v,fun y w => h y ⟨x,v,w⟩⟩⟩
  · rintro ⟨a,t,h⟩
    classical
    let p := fun x => if v : a x then (h x v).choose else fun _ : Y => False
    have ok (x : X) (v : a x) : n x (p x) ∧ sub (p x) g := by
      simp only [p,dite_eq_left v]
      exact (h x v).choose_spec
    refine ⟨_,⟨a,t,p,fun x v => (ok x v).1,rfl⟩,?_⟩
    rintro y ⟨x,v,w⟩
    exact (ok x v).2 y w
end Ability
end Yuta.R1
namespace Yuta.R1
namespace Probe
open B8.Contract
variable {W O : Type}
def realizable (view : W → O) (goal : W → Bool → Prop) :=
  ∃ p : O → Bool, ∀ w, goal w (p (view w))
def separate (u v w : W) (a : Bool) :=
  (w = u → a = false) ∧ (w = v → a = true)
theorem distinguish (view : W → O) (u v : W) :
    realizable view (separate u v) ↔ view u ≠ view v := by
  classical
  constructor
  · rintro ⟨p,h⟩ e
    have f := (h u).1 rfl
    rw [e] at f
    exact Bool.false_ne_true (f.symm.trans ((h v).2 rfl))
  · intro e
    refine ⟨fun o => decide (o = view v),fun w => ⟨?_,?_⟩⟩
    · intro h; subst w; simp [e]
    · intro h; subst w; simp

theorem exactView {P : Type} (x : W → O) (y : W → P) :
    realizable x = realizable y ↔ ∀ u v, x u = x v ↔ y u = y v := by
  constructor
  · intro h u v
    have e : x u ≠ x v ↔ y u ≠ y v := by rw [← distinguish,← distinguish y,h]
    exact ⟨fun p => Classical.byContradiction fun n => e.mpr n p,
      fun p => Classical.byContradiction fun n => e.mp n p⟩
  · intro h
    have carry {U V : Type} (a : W → U) (b : W → V)
        (l : ∀ u v, b u = b v → a u = a v) (g : W → Bool → Prop) :
        realizable a g → realizable b g := by
      rintro ⟨p,t⟩
      obtain ⟨q,k⟩ := (factor b (fun w => p (a w))).mpr
        (fun u v e => congrArg p (l u v e))
      exact ⟨q,fun w => (k w) ▸ t w⟩
    exact funext fun g => propext ⟨carry x y (fun u v => (h u v).mpr) g,
      carry y x (fun u v => (h u v).mp) g⟩

def locked (view : W → O) (g : W → Bool → Prop) :=
  realizable view (fun w b => b = false ∧ g w b)
theorem masked (view : W → O) (g : W → Bool → Prop) :
    locked view g ↔ ∀ w, g w false := by
  constructor
  · rintro ⟨p,h⟩ w
    exact (h w).1 ▸ (h w).2
  · exact fun h => ⟨fun _ => false,fun w => ⟨rfl,h w⟩⟩
theorem hidden : (∀ w : Bool, ∃ b, b = w) ∧
    ¬ realizable (fun _ : Bool => ()) (fun w b => b = w) := by
  refine ⟨fun w => ⟨w,rfl⟩,?_⟩
  rintro ⟨p,h⟩
  exact Bool.false_ne_true ((h false).symm.trans (h true))
end Probe

namespace Ability
variable {X Y Z : Type}
theorem congrBind (m m' : Menu X) (n n' : X → Menu Y)
    (e : win m = win m') (d : ∀ x, win (n x) = win (n' x)) :
    win (bind m n) = win (bind m' n') := by
  funext g
  apply propext
  rw [bindLaw,bindLaw,e]
  simp only [d]
theorem assoc (m : Menu X) (n : X → Menu Y) (r : Y → Menu Z) :
    win (bind (bind m n) r) = win (bind m (fun x => bind (n x) r)) := by
  funext g
  apply propext
  simp only [bindLaw]
end Ability
end Yuta.R1
namespace Yuta.R1.Ability
variable {W O : Type}
def joint (m : Menu W) (view : W → O) (g : W → Bool → Prop) :=
  ∃ a, m a ∧ ∃ p : O → Bool, ∀ w, a w → g w (p (view w))
def pointwise (m : Menu W) (g : W → Bool → Prop) :=
  win m (fun w => ∃ b, g w b)
def faithful (m : Menu W) (view : W → O) :=
  ∀ a, minimal m a → ∀ u v, a u → a v → view u = view v → u = v

-- The downstream decision can use just one bit. It must be shared on each fiber.
theorem exactBoundary (m : Menu W) (h : based m) (view : W → O) :
    (∀ g, pointwise m g ↔ joint m view g) ↔ faithful m view := by
  classical
  constructor
  · intro e a t u v hu hv same
    let g := fun w b => a w ∧ b = decide (w = u)
    have z : pointwise m g := ⟨a,t.1,fun w s => ⟨_,s,rfl⟩⟩
    obtain ⟨b,mb,p,d⟩ := (e g).mp z
    have inc := t.2 b mb (fun w s => (d w s).1)
    have tu := (d u (inc u hu)).2
    have tv := (d v (inc v hv)).2
    rw [same,tv] at tu
    exact (of_decide_eq_true (by simpa using tu : decide (v = u) = true)).symm
  · intro k g
    constructor
    · rintro ⟨a,ma,l⟩
      obtain ⟨b,t,i⟩ := h a ma
      have z : Probe.realizable view (fun w r => b w → g w r) := by
        apply (B8.Contract.localRule view (fun w r => b w → g w r)).mpr
        intro o
        by_cases e : ∃ w, b w ∧ view w = o
        · obtain ⟨w,hb,rfl⟩ := e
          obtain ⟨r,u⟩ := l w (i w hb)
          exact ⟨r,fun v s hv => (k b t v w hv hb s).symm ▸ u⟩
        · exact ⟨false,fun w s hb => False.elim (e ⟨w,hb,s⟩)⟩
      obtain ⟨p,d⟩ := z
      exact ⟨b,t.1,p,d⟩
    · rintro ⟨a,t,p,d⟩
      exact ⟨a,t,fun w s => ⟨_,d w s⟩⟩
end Yuta.R1.Ability
namespace Yuta.R1.Ability
variable {W O : Type}
theorem withView (m : Menu W) (view : W → O) (g : W → Bool → Prop) :
    joint m view g ↔ ∃ p : O → Bool, win m (fun w => g w (p (view w))) := by
  constructor
  · rintro ⟨a,t,p,d⟩
    exact ⟨p,a,t,d⟩
  · rintro ⟨p,a,t,d⟩
    exact ⟨a,t,p,d⟩
theorem jointCongr (m n : Menu W) (e : win m = win n) (view : W → O) :
    joint m view = joint n view := by
  funext g
  apply propext
  rw [withView,withView,e]

def conflict (m : Menu W) (u v : W) :=
  u ≠ v ∧ ∃ a, minimal m a ∧ a u ∧ a v
theorem coloring (m : Menu W) (h : based m) (view : W → O) :
    (∀ g, pointwise m g ↔ joint m view g) ↔
      ∀ u v, conflict m u v → view u ≠ view v := by
  rw [exactBoundary m h]
  constructor
  · rintro f u v ⟨d,a,t,l,r⟩ e
    exact d (f a t u v l r e)
  · intro k a t u v l r e
    exact Classical.byContradiction (fun d => k u v ⟨d,a,t,l,r⟩ e)
end Yuta.R1.Ability
namespace Yuta.R1.Ability
variable {W : Type}
theorem finiteBase (xs : List (Pred W)) : based (fun a => a ∈ xs) := by
  classical
  have trans {a b c : Pred W} (p : sub a b) (q : sub b c) : sub a c :=
    fun x e => q x (p x e)
  have refl (a : Pred W) : sub a a := fun _ e => e
  induction xs with
  | nil => intro a h; cases h
  | cons z xs ih =>
    intro a ha
    change a ∈ z :: xs at ha
    by_cases ex : ∃ u ∈ xs, sub u a
    · obtain ⟨u,v,t⟩ := ex
      obtain ⟨b,⟨mb,l⟩,r⟩ := ih u v
      by_cases e : sub z b ∧ ¬ sub b z
      · refine ⟨z,⟨List.mem_cons_self,?_⟩,trans e.1 (trans r t)⟩
        intro c hc d
        rcases List.mem_cons.mp hc with rfl|h
        · exact refl _
        · exact False.elim (e.2 (trans (l c h (trans d e.1)) d))
      · refine ⟨b,⟨List.mem_cons_of_mem _ mb,?_⟩,trans r t⟩
        intro c hc d
        rcases List.mem_cons.mp hc with rfl|h
        · exact Classical.byContradiction (fun k => e ⟨d,k⟩)
        · exact l c h d
    · refine ⟨a,⟨ha,?_⟩,refl a⟩
      have eq : a = z := (List.mem_cons.mp ha).resolve_right (fun h => ex ⟨a,h,refl a⟩)
      subst a
      intro c hc d
      rcases List.mem_cons.mp hc with rfl|h
      · exact refl _
      · exact False.elim (ex ⟨c,h,d⟩)
end Yuta.R1.Ability
namespace Yuta.R1.Ability

theorem infiniteFailure :
    (∀ u v, conflict tails u v → (fun _ : Nat => ()) u ≠ ()) ∧
    ∃ g, pointwise tails g ∧ ¬ joint tails (fun _ => ()) g := by
  constructor
  · rintro u v ⟨_,a,t,_⟩
    exact False.elim (noBase.2 ⟨a,t⟩)
  · refine ⟨fun i b => b = decide (i % 2 = 0),⟨_,⟨0,rfl⟩,fun i _ => ⟨_,rfl⟩⟩,?_⟩
    rintro ⟨a,⟨k,rfl⟩,p,h⟩
    have e := (h k (Nat.le_refl _)).symm.trans (h (k+1) (Nat.le_succ k))
    by_cases d : k % 2 = 0
    · simp [d,show (k+1) % 2 ≠ 0 by omega] at e
    · simp [d,show (k+1) % 2 = 0 by omega] at e
end Yuta.R1.Ability
namespace Yuta.R1.Ability
variable {W O : Type}
def refineFor (m : Menu W) (view : W → O) :=
  ∀ a, m a → ∀ label : W → Bool, ∃ b, m b ∧ sub b a ∧
    ∃ p : O → Bool, ∀ w, b w → p (view w) = label w

theorem generalBoundary (m : Menu W) (view : W → O) :
    (∀ g, pointwise m g ↔ joint m view g) ↔ refineFor m view := by
  classical
  constructor
  · intro h a t label
    let g := fun w b => a w ∧ b = label w
    obtain ⟨b,u,p,d⟩ := (h g).mp ⟨a,t,fun w e => ⟨_,e,rfl⟩⟩
    exact ⟨b,u,fun w e => (d w e).1,p,fun w e => (d w e).2⟩
  · intro h g
    constructor
    · rintro ⟨a,t,f⟩
      let label := fun w => if v : a w then (f w v).choose else false
      obtain ⟨b,u,s,p,d⟩ := h a t label
      refine ⟨b,u,p,fun w e => ?_⟩
      rw [d w e]
      simp only [label,dite_eq_left (s w e)]
      exact (f w (s w e)).choose_spec
    · rintro ⟨a,t,p,d⟩
      exact ⟨a,t,fun w e => ⟨_,d w e⟩⟩
end Yuta.R1.Ability
