import Std

namespace Z5
variable {X Y Z W I B : Type}

abbrev Pred (A : Type) := A → Prop
abbrev Rel (A B : Type) := A → B → Prop

-- The strongest pointwise envelope. Equality precisely when allowed
-- individual observations suffice, even for a restricted implementation space.
def hull (obs : Rel I B) (P : Pred I) (b : B) := ∃ i, P i ∧ obs i b
def only (obs : Rel I B) (Q : Pred B) (i : I) := ∀ b, obs i b → Q b

theorem adj (obs : Rel I B) (P : Pred I) (Q : Pred B) :
    (∀ b, hull obs P b → Q b) ↔ ∀ i, P i → only obs Q i := by
  constructor
  · exact fun h i hi b hb => h b ⟨i,hi,hb⟩
  · rintro h b ⟨i,hi,hb⟩; exact h i hi b hb

theorem localizable (obs : Rel I B) (P : Pred I) :
    (∃ Q, ∀ i, P i ↔ only obs Q i) ↔ ∀ i, only obs (hull obs P) i → P i := by
  constructor
  · rintro ⟨Q,e⟩ i h
    exact (e i).mpr fun b hb => (adj obs P Q).mpr (fun j => (e j).mp) b (h b hb)
  · exact fun h => ⟨_,fun i => ⟨fun hi b hb => ⟨i,hi,hb⟩,h i⟩⟩

-- Any family of constraints is a predicate. Restricting the language matters.
def allOf (q : I → Pred X) (x : X) := ∀ i, q i x
theorem singleton (p : Pred X) : allOf (fun _ : Unit => p) = p :=
  funext fun _ => propext ⟨fun h => h (),fun h _ => h⟩

structure Contract (X Y : Type) where
  req : Pred X
  allow : Rel X Y

namespace Contract
def ok (s : Contract X Y) (r : Rel X Y) :=
  ∀ x, s.req x → (∃ y, r x y) ∧ ∀ y, r x y → s.allow x y
def feasible (s : Contract X Y) := ∀ x, s.req x → ∃ y, s.allow x y

theorem possible (s : Contract X Y) : (∃ r, s.ok r) ↔ s.feasible := by
  constructor
  · rintro ⟨r,h⟩ x hx
    obtain ⟨⟨y,hy⟩,k⟩ := h x hx
    exact ⟨y,k y hy⟩
  · exact fun h => ⟨s.allow,fun x hx => ⟨h x hx,fun _ a => a⟩⟩

-- All partial relations are candidates. A missing output is observable.
def refines (s t : Contract X Y) := ∀ r, s.ok r → t.ok r
theorem refinement (s t : Contract X Y) (f : s.feasible) :
    s.refines t ↔ ∀ x, t.req x → s.req x ∧ ∀ y, s.allow x y → t.allow x y := by
  constructor
  · intro h x hx
    have a : s.ok (fun i j => s.req i ∧ s.allow i j) := by
      intro i hi
      obtain ⟨j,hj⟩ := f i hi
      exact ⟨⟨j,hi,hj⟩,fun _ z => z.2⟩
    obtain ⟨⟨_,hi,_⟩,k⟩ := h _ a x hx
    exact ⟨hi,fun j hj => k j ⟨hi,hj⟩⟩
  · intro h r hr x hx
    obtain ⟨hi,k⟩ := h x hx
    exact ⟨(hr x hi).1,fun j hj => k j ((hr x hi).2 j hj)⟩

def seq (r : Rel X Y) (u : Rel Y Z) : Rel X Z := fun x z => ∃ y, r x y ∧ u y z
def link (s : Contract X Y) (t : Contract Y Z) : Contract X Z :=
  ⟨fun x => s.req x ∧ ∀ y, s.allow x y → t.req y, seq s.allow t.allow⟩

theorem compose {s : Contract X Y} {t : Contract Y Z} {r : Rel X Y} {u : Rel Y Z}
    (a : s.ok r) (b : t.ok u) : (s.link t).ok (seq r u) := by
  rintro x ⟨hx,safe⟩
  obtain ⟨⟨y,hy⟩,k⟩ := a x hx
  obtain ⟨z,hz⟩ := (b y (safe y (k y hy))).1
  refine ⟨⟨z,y,hy,hz⟩,?_⟩
  rintro z' ⟨v,hv,hw⟩
  exact ⟨v,k v hv,(b v (safe v (k v hv))).2 _ hw⟩

theorem assoc (s : Contract X Y) (t : Contract Y Z) (u : Contract Z W) :
    (s.link t).link u = s.link (t.link u) := by
  unfold link
  congr 1
  · funext x; apply propext
    constructor
    · rintro ⟨⟨a,b⟩,c⟩
      exact ⟨a,fun y h => ⟨b y h,fun z k => c z ⟨y,h,k⟩⟩⟩
    · rintro ⟨a,b⟩
      refine ⟨⟨a,fun y h => (b y h).1⟩,?_⟩
      rintro z ⟨y,h,k⟩; exact (b y h).2 z k
  · funext x w; apply propext
    constructor
    · rintro ⟨z,⟨y,h,k⟩,l⟩; exact ⟨y,h,z,k,l⟩
    · rintro ⟨y,h,z,k,l⟩; exact ⟨z,⟨y,h,k⟩,l⟩

-- A reachable intermediate input cannot silently violate the next precondition.
theorem boundary (s : Contract X Y) (t : Contract Y Z) (f : s.feasible) (x : X) :
    (s.link t).req x ↔ s.req x ∧ ∀ r, s.ok r → ∀ y, r x y → t.req y := by
  constructor
  · exact fun h => ⟨h.1,fun _ hr y hy => h.2 y ((hr x h.1).2 y hy)⟩
  · exact fun h => ⟨h.1,h.2 s.allow (fun i hi => ⟨f i hi,fun _ a => a⟩)⟩
end Contract
end Z5

namespace Z5
variable {C B : Type}
-- No choice or decidability needed for a Prop-valued behavior test.
theorem shape (run : C → B) (p : Pred C) :
    (∃ q : Pred B, ∀ c, p c ↔ q (run c)) ↔
    ∀ c d, run c = run d → p c → p d := by
  constructor
  · rintro ⟨q,h⟩ c d e pc
    apply (h d).mpr
    rw [← e]; exact (h c).mp pc
  · intro h
    exact ⟨fun b => ∃ c, p c ∧ run c = b,fun d =>
      ⟨fun hd => ⟨d,hd,rfl⟩,fun ⟨c,hc,e⟩ => h c d e hc⟩⟩

-- Separate existential witnesses for shape and behavior are insufficient.
theorem incoherent :
    let design := fun c : Bool => c = false
    let law := fun c : Bool => c = true
    (∃ c, design c) ∧ (∃ c, law c) ∧ ¬ ∃ c, design c ∧ law c := by decide

-- A sound but incomplete recognizer may reject a true obligation.
theorem reject :
    ∃ (P : Pred Bool) (k : Bool → Bool),
      (∀ x, k x = true → P x) ∧ ∃ x, P x ∧ k x = false :=
  ⟨fun _ => True,id,fun _ _ => trivial,false,trivial,rfl⟩
end Z5
