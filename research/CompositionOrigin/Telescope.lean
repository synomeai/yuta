import Std

/-! Dependent version of the projection construction in Extension.
A column may depend on every earlier column. There is no field for
substitution, weakening, or an arbitrary action on types or terms. -/
namespace CompositionOrigin.Telescope

inductive Tel : Type → Type 1 where
  | nil : Tel Unit
  | snoc {G : Type} (t : Tel G) (A : G → Type) : Tel (Sigma A)

variable {D E G F : Type}
structure Table (D G : Type) where
  Columns : Type
  read : Columns → D → G

def table (D : Type) : {G : Type} → Tel G → Table D G
  | _, .nil => ⟨Unit, fun _ _ => ()⟩
  | _, .snoc t A =>
    let r := table D t
    ⟨(c : r.Columns) × (∀ d, A (r.read c d)), fun c d => ⟨r.read c.1 d,c.2 d⟩⟩

abbrev Col (D : Type) (t : Tel G) := (table D t).Columns
abbrev read (t : Tel G) (c : Col D t) := (table D t).read c

def tabulate {D : Type} : {G : Type} → (t : Tel G) → (f : D → G) →
    { c : Col D t // read t c = f }
  | _, .nil, _ => ⟨(),rfl⟩
  | _, .snoc t A, f => by
    obtain ⟨p,h⟩ := tabulate t (fun d => (f d).1)
    exact ⟨⟨p,fun d => cast (congrArg A (congrFun h d).symm) (f d).2⟩,by
      funext d
      apply Sigma.ext (congrFun h d)
      exact cast_heq ..⟩

theorem unique (t : Tel G) (p q : Col D t) (e : read t p = read t q) : p = q := by
  induction t with
  | nil => exact Subsingleton.elim (α := Unit) p q
  | snoc t A ih =>
    change Sigma (fun c : Col D t => ∀ d, A (read t c d)) at p q
    obtain ⟨p,x⟩ := p
    obtain ⟨q,y⟩ := q
    have a : p = q := ih p q (funext fun d => congrArg Sigma.fst (congrFun e d))
    subst q
    have b : x = y := funext fun d => eq_of_heq (Sigma.mk.inj (congrFun e d)).2
    cases b
    rfl

def unit (t : Tel G) : Col G t := (tabulate t id).val
def route (t : Tel G) (u : Tel D) (p : Col D t) (q : Col E u) : Col E t :=
  (tabulate t (read t p ∘ read u q)).val

def extend (t : Tel G) (p : Col D t) (A : G → Type) :
    Col (Sigma (A ∘ read t p)) (t.snoc A) :=
  (tabulate (t.snoc A) (fun z => ⟨read t p z.1,z.2⟩)).val

theorem square (t : Tel G) (p : Col D t) (A : G → Type)
    (q : Col (Sigma (A ∘ read t p)) (t.snoc A)) :
    q = extend t p A ↔ ∀ z, (read (t.snoc A) q z).1 = read t p z.1 ∧
      HEq (read (t.snoc A) q z).2 z.2 := by
  have h : read (t.snoc A) (extend t p A) = fun z => ⟨read t p z.1,z.2⟩ :=
    (tabulate ..).property
  constructor
  · rintro rfl z
    rw [h]
    exact ⟨rfl,HEq.rfl⟩
  · intro e
    apply unique
    rw [h]
    exact funext fun z => Sigma.ext (e z).1 (e z).2

@[simp] theorem readUnit (t : Tel G) : read t (unit t) = id := (tabulate ..).property
@[simp] theorem readRoute (t : Tel G) (u : Tel D) (p : Col D t) (q : Col E u) :
    read t (route t u p q) = read t p ∘ read u q := (tabulate ..).property
@[simp] theorem readExtend (t : Tel G) (p : Col D t) (A : G → Type) :
    read (t.snoc A) (extend t p A) = fun z => ⟨read t p z.1,z.2⟩ :=
  (tabulate ..).property

theorem units (t : Tel G) (u : Tel D) (p : Col D t) :
    route t t (unit t) p = p ∧ route t u p (unit u) = p := by
  constructor <;> apply unique <;> simp

theorem assoc (t : Tel G) (u : Tel D) (v : Tel E)
    (p : Col D t) (q : Col E u) (r : Col F v) :
    route t v (route t u p q) r = route t u p (route u v q r) := by
  apply unique
  simp only [readRoute]
  rfl

end CompositionOrigin.Telescope
