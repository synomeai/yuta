import research.kernel.Usage.Matrix

namespace Boundary
variable {A G O : Type} (F : List A → G → O)

def touches (a : A) (g : G) :=
  ∃ p q : List A, F (p ++ a :: q) g ≠ F (p ++ q) g

def conflict (a b : A) :=
  ∃ p q : List A, F (p ++ a :: b :: q) ≠ F (p ++ b :: a :: q)

def Local (k : A → Bool) (g : G) := ∀ w, F w g = F (w.filter k) g

theorem support (k : A → Bool) (g : G) :
    Local F k g ↔ ∀ a, touches F a g → k a = true := by
  constructor
  · rintro h a ⟨p,q,ne⟩
    apply Classical.byContradiction; intro bad
    apply ne
    rw [h (p ++ a :: q), h (p ++ q)]
    simp [bad]
  · intro h
    suffices ∀ w p, F (p ++ w) g = F (p ++ w.filter k) g by
      intro w
      simpa using this w []
    intro w
    induction w with
    | nil => intro p; rfl
    | cons a w ih =>
      intro p
      cases e : k a with
      | true => simpa [e] using ih (p ++ [a])
      | false =>
        have eq : F (p ++ a :: w) g = F (p ++ w) g := by
          apply Classical.byContradiction; intro ne
          exact Bool.false_ne_true (e.symm.trans (h a ⟨p,w,ne⟩))
        simpa [e] using eq.trans (ih p)

def other (k : A → Bool) := fun a => !(k a)
def Joint (k : A → Bool) :=
  ∃ read : List A → List A → G → O, ∀ w, F w = read (w.filter k) (w.filter (other k))

theorem split (k : A → Bool) :
    Joint F k ↔ ∀ a b, conflict F a b → k a = k b := by
  constructor
  · rintro ⟨read,h⟩ a b ⟨p,q,ne⟩
    apply Classical.byContradiction; intro bad
    apply ne
    rw [h (p ++ a :: b :: q), h (p ++ b :: a :: q)]
    cases ha : k a <;> cases hb : k b <;> simp_all [other]
  · intro h
    have move (a : A) (ha : k a = false) (l : List A) (p q : List A) :
        F (p ++ a :: (l.filter k ++ q)) = F (p ++ l.filter k ++ a :: q) := by
      induction l generalizing p with
      | nil => simp
      | cons b l ih =>
        cases hb : k b with
        | false => simpa [hb] using ih p
        | true =>
          have swap : F (p ++ a :: b :: (l.filter k ++ q)) =
              F (p ++ b :: a :: (l.filter k ++ q)) := by
            apply Classical.byContradiction; intro ne
            exact Bool.false_ne_true (ha.symm.trans ((h a b ⟨p,_,ne⟩).trans hb))
          simp [hb] at swap ⊢
          exact swap.trans (by simpa using ih (p ++ [b]))
    refine ⟨fun x y => F (x ++ y), ?_⟩
    suffices ∀ w p, F (p ++ w) = F (p ++ w.filter k ++ w.filter (other k)) by
      intro w
      simpa using this w []
    intro w
    induction w with
    | nil => intro p; simp
    | cons a w ih =>
      intro p
      cases ha : k a with
      | true => simpa [other,ha] using ih (p ++ [a])
      | false =>
        have t := ih (p ++ [a])
        simp at t
        simpa [other,ha] using t.trans (move a ha w p (w.filter (other k)))

-- Least equivalence containing all forced identifications.
inductive Together {V : Type} (edge : V → V → Prop) : V → V → Prop
  | one {x y} : edge x y → Together edge x y
  | refl (x) : Together edge x x
  | sym {x y} : Together edge x y → Together edge y x
  | seq {x y z} : Together edge x y → Together edge y z → Together edge x z

theorem forced {V : Type} (edge : V → V → Prop) (x y : V) :
    Together edge x y ↔ ∀ c : V → Bool, (∀ a b, edge a b → c a = c b) → c x = c y := by
  classical
  constructor
  · intro e c ok
    induction e with
    | one h => exact ok _ _ h
    | refl => rfl
    | sym _ ih => exact ih.symm
    | seq _ _ h i => exact h.trans i
  · intro h
    have t := h (fun v => decide (Together edge x v)) (by
      intro a b e
      have step := Together.one e
      exact congrArg (fun p : Prop => @decide p (Classical.propDecidable p))
        (propext ⟨fun u => .seq u step,fun u => .seq u (.sym step)⟩))
    simpa [Together.refl] using t

def edge : A ⊕ G → A ⊕ G → Prop
  | .inl a, .inr g => touches F a g
  | _, _ => False

def Private (c : A ⊕ G → Bool) :=
  ∀ g, Local F (fun a => c (.inl a) == c (.inr g)) g

theorem privateCut (c : A ⊕ G → Bool) :
    Private F c ↔ ∀ x y, edge F x y → c x = c y := by
  constructor
  · intro h x y
    cases x <;> cases y <;> simp [edge]
    rename_i a g
    intro e
    exact eq_of_beq ((support F _ g).mp (h g) a e)
  · intro h g
    apply (support F _ _).mpr
    intro a e
    exact beq_iff_eq.mpr (h (.inl a) (.inr g) e)

theorem stronger (c : A ⊕ G → Bool) (ok : Private F c) :
    Joint F (fun a => c (.inl a)) := by
  refine ⟨fun l r g => if c (.inr g) then F l g else F r g, ?_⟩
  intro w
  funext g
  cases t : c (.inr g) <;> simpa +unfoldPartialApp [t,other] using ok g w

end Boundary

namespace Boundary
variable {A B O X Y : Type}
-- D is the joint verdict for two local logs, including all public probes.
def view (D : List A → List B → O) (x : List A) :=
  fun (u : List A) (y : List B) => D (x ++ u) y

def sufficient (D : List A → List B → O) (s : List A → X) :=
  (∀ x z, s x = s z → ∀ a, s (x ++ [a]) = s (z ++ [a])) ∧
  (∀ x z, s x = s z → ∀ y, D x y = D z y)

variable (D : List A → List B → O)
theorem least (s : List A → X) (h : sufficient D s) (x z : List A)
    (e : s x = s z) : view D x = view D z := by
  funext u y
  apply h.2
  induction u generalizing x z with
  | nil => simpa
  | cons a u ih => simpa using ih (x ++ [a]) (z ++ [a]) (h.1 x z e a)

theorem attainable : sufficient D (view D) := by
  constructor
  · intro x z h a
    funext u y
    simpa [view] using congrFun (congrFun h (a::u)) y
  · intro x z h y
    simpa [view] using congrFun (congrFun h []) y

theorem paired (x z : List A) (y w : List B)
    (l : view D x = view D z)
    (r : view (fun b a => D a b) y = view (fun b a => D a b) w) :
    D x y = D z w :=
  ((attainable D).2 _ _ l y).trans
    ((attainable (fun b a => D a b)).2 _ _ r z)

-- Common information derivable locally on both sides, with no communication.
variable {S : Type} (l : S → X) (r : S → Y)
def determined (p : S → X) (v : S → O) := ∀ x y, p x = p y → v x = v y
def link (x y : S) := l x = l y ∨ r x = r y
theorem common (v : S → O) :
    determined l v ∧ determined r v ↔
    ∀ x y, Together (link l r) x y → v x = v y := by
  constructor
  · rintro ⟨hl,hr⟩ x y e
    induction e with
    | one h => exact h.elim (hl _ _) (hr _ _)
    | refl => rfl
    | sym _ ih => exact ih.symm
    | seq _ _ a b => exact a.trans b
  · intro h
    exact ⟨fun x y e => h x y (.one (.inl e)),fun x y e => h x y (.one (.inr e))⟩

theorem fullProduct (v : S → O) (both : determined l v ∧ determined r v)
    (mix : ∀ x y, ∃ z, l x = l z ∧ r z = r y) (x y : S) : v x = v y := by
  obtain ⟨z,a,b⟩ := mix x y
  exact (both.1 x z a).trans (both.2 z y b)

-- A forecast at a boundary must survive any future expansion of the local log.
theorem nowInsufficient :
    let d := fun (x : List Unit) (_ : List Unit) => decide (x.length ≥ 2)
    (∀ y, d [] y = d [()] y) ∧ view d [] ≠ view d [()] := by
  refine ⟨fun _ => rfl,fun e => ?_⟩
  exact Bool.false_ne_true (congrFun (congrFun e [()]) [])

end Boundary

namespace Boundary
variable {A G O : Type} (F : List A → G → O) (can : List A → A → Bool)
def bound (a b : A) := conflict F a b ∨ touches can a b
def autonomous (k : A → Bool) := Joint F k ∧
  ∀ b, Local can (fun a => k a == k b) b

theorem autonomousCut (k : A → Bool) :
    autonomous F can k ↔ ∀ a b, bound F can a b → k a = k b := by
  constructor
  · rintro ⟨j,l⟩ a b (e|e)
    · exact (split F k).mp j a b e
    · exact eq_of_beq ((support can _ b).mp (l b) a e)
  · intro h
    exact ⟨(split F k).mpr (fun a b e => h a b (.inl e)),
      fun b => (support can _ b).mpr fun a e => beq_iff_eq.mpr (h a b (.inr e))⟩

theorem inseparable (x y : A) :
    Together (bound F can) x y ↔ ∀ k, autonomous F can k → k x = k y := by
  simp only [forced, autonomousCut]

-- Rejections are observable via can. A history is legal if every step is enabled.
def Legal (w : List A) :=
  ∀ p a q, w = p ++ a :: q → can p a = true

theorem legalSplit (k : A → Bool) (h : autonomous F can k) (w : List A) :
    Legal can w ↔ Legal can (w.filter k) ∧ Legal can (w.filter (other k)) := by
  have part (s : Bool) (ok : Legal can w) :
      Legal can (w.filter fun a => k a == s) := by
    intro p a q e
    obtain ⟨u,v,raw,pre,post⟩ := List.filter_eq_append_iff.mp e
    obtain ⟨z,b,tail,none,ha,_⟩ := List.filter_eq_cons_iff.mp post
    have zero : z.filter (fun a => k a == s) = [] := List.filter_eq_nil_iff.mpr none
    have t := ok (u ++ z) a b (by simp [raw,tail])
    rw [h.2 a (u ++ z)] at t
    rw [eq_of_beq ha, List.filter_append, pre, zero, List.append_nil] at t
    exact t
  constructor
  · intro ok
    exact ⟨by simpa using part true ok,by simpa +unfoldPartialApp [other] using part false ok⟩
  · rintro ⟨l,r⟩ p a q rfl
    rw [h.2 a p]
    cases e : k a with
    | true =>
      simpa [e] using l (p.filter k) a (q.filter k) (by simp [e])
    | false =>
      simpa +unfoldPartialApp [other,e] using
        r (p.filter (other k)) a (q.filter (other k)) (by simp [other,e])

end Boundary
