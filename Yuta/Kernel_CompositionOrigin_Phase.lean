import Yuta.Kernel_CompositionOrigin_Incidence
import Yuta.Kernel_CompositionOrigin_Safety

/-! Phase semantics from successful frames. The carrier is the existing
closed predicates ordered by inclusion. No downward closure or totality of
the partial resource join is needed: the underlying product is append. -/
namespace CompositionOrigin.Phase
open Compatibility (Policy)
open Incidence
open scoped Yuta.Minimality.Facts
variable {X I : Type} (P : Policy X)

local notation "j" => cl (fits P)
local notation "Fact" => Closed (fits P)
variable (A B C : List X → Prop)

abbrev perp := Yuta.Minimality.required A (fits P)

theorem antitone (h : A ≤ B) : perp P B ≤ perp P A :=
  fun _ k x a => k x (h x a)

theorem polarity : A ≤ perp P B ↔ B ≤ perp P A :=
  ⟨fun h y b x a => (P.perm List.perm_append_comm).mp (h x a y b),
   fun h x a y b => (P.perm List.perm_append_comm).mp (h y b x a)⟩

theorem doublePerp : perp P (perp P A) = j A := by
  funext x
  exact propext ⟨fun h y f => (P.perm List.perm_append_comm).mp (h y f),
    fun h y f => (P.perm List.perm_append_comm).mp (h y f)⟩

theorem perp_closed : Fact (perp P A) := by
  rw [closed_iff, ← doublePerp, doublePerp P A]
  exact Std.le_antisymm (fun x h y a => h y (unit _ a)) (fun x h y a => a x h)

-- The ordinary powerset product, before closing observations.
abbrev mul := Relation.sep (fun x y z : List X => x ++ y = z) A B
abbrev tensor := j (mul A B)
abbrev one := j (fun x => x = [])

theorem mul_le : mul A B ≤ C ↔ ∀ x y, A x → B y → C (x ++ y) :=
  ⟨fun h x y a b => h _ ⟨x,y,rfl,a,b⟩,fun h _ ⟨x,y,e,a,b⟩ => e ▸ h x y a b⟩

theorem tensor_le (h : Fact C) :
    tensor P A B ≤ C ↔ ∀ x y, A x → B y → C (x ++ y) :=
  (cl_le (fits P) _ _ h).trans (mul_le ..)

/-- The quantic nucleus inequality is exactly the closed-target frame rule. -/
theorem nucleus : mul (j A) (j B) ≤ j (mul A B) :=
  (mul_le ..).mpr ((combine P A B _ (closed _ _)).mp
    ((mul_le ..).mp fun _ => unit _))

theorem tensor_mono {D E : List X → Prop} (a : A ≤ D) (b : B ≤ E) :
    tensor P A B ≤ tensor P D E :=
  cl_mono (fits P) _ _ fun _ ⟨x,y,e,u,v⟩ => ⟨x,y,e,a x u,b y v⟩

theorem close_left : tensor P (j A) B = tensor P A B := by
  apply Std.le_antisymm
  · exact (cl_le (fits P) _ _ (closed _ _)).mpr fun _ ⟨x,y,e,u,v⟩ =>
      nucleus P A B _ ⟨x,y,e,u,unit _ v⟩
  · exact tensor_mono P _ _ (fun _ => unit _) (fun _ => id)

theorem comm : tensor P A B = tensor P B A := by
  have swap (U V : List X → Prop) : tensor P U V ≤ tensor P V U := by
    apply (tensor_le P _ _ _ (closed _ _)).mpr
    exact fun x y a b z k => (P.permSame List.perm_append_comm z).mp
      (k _ ⟨y,x,rfl,b,a⟩)
  exact Std.le_antisymm (swap A B) (swap B A)

theorem close_right : tensor P A (j B) = tensor P A B := by
  rw [comm,close_left,comm]

theorem mul_assoc : mul (mul A B) C = mul A (mul B C) := by
  funext w
  apply propext
  constructor
  · rintro ⟨_,z,rfl,⟨x,y,rfl,a,b⟩,c⟩
    exact ⟨x,y ++ z,(List.append_assoc ..).symm,a,y,z,rfl,b,c⟩
  · rintro ⟨x,_,rfl,a,y,z,rfl,b,c⟩
    exact ⟨x ++ y,z,List.append_assoc ..,⟨x,y,rfl,a,b⟩,c⟩

theorem mul_unit : mul (fun x => x = []) A = A ∧ mul A (fun x => x = []) = A := by
  constructor
  · exact Std.le_antisymm (by rintro _ ⟨_,y,rfl,rfl,a⟩; exact a)
      (fun y a => ⟨[],y,rfl,rfl,a⟩)
  · exact Std.le_antisymm (by rintro _ ⟨x,_,rfl,a,rfl⟩; simpa using a)
      (fun x a => ⟨x,[],List.append_nil _,a,rfl⟩)

theorem mul_union (F : I → List X → Prop) :
    mul A (fun y => ∃ i, F i y) = (fun z => ∃ i, mul A (F i) z) ∧
    mul (fun x => ∃ i, F i x) A = (fun z => ∃ i, mul (F i) A z) := by
  constructor <;> funext z <;> apply propext
  · exact ⟨fun ⟨x,y,e,a,i,b⟩ => ⟨i,x,y,e,a,b⟩,fun ⟨i,x,y,e,a,b⟩ => ⟨x,y,e,a,i,b⟩⟩
  · exact ⟨fun ⟨x,y,e,⟨i,a⟩,b⟩ => ⟨i,x,y,e,a,b⟩,fun ⟨i,x,y,e,a,b⟩ => ⟨x,y,e,⟨i,a⟩,b⟩⟩

theorem assoc : tensor P (tensor P A B) C = tensor P A (tensor P B C) :=
  (close_left P (mul A B) C).trans
    ((congrArg (cl (fits P)) (mul_assoc A B C)).trans (close_right P A (mul B C)).symm)

theorem one_tensor : tensor P (one P) A = j A :=
  (close_left P _ A).trans (congrArg (cl (fits P)) (mul_unit A).1)

/-- The separating implication already defined by the relational frame action. -/
abbrev lolli := Yuta.Relational.box
  (Relation.extend (fun x y z : List X => x ++ y = z) A) B

theorem residuation (h : Fact C) :
    tensor P A B ≤ C ↔ A ≤ lolli B C :=
  (cl_le (fits P) _ _ h).trans (Relation.wand _ B A C)

theorem lolli_closed (h : Fact B) : Fact (lolli A B) := by
  apply (residuation P _ _ _ h).mp
  rw [close_left]
  exact (residuation P _ _ _ h).mpr fun _ => id

theorem evaluation (h : Fact B) : tensor P (lolli A B) A ≤ B :=
  (residuation P _ _ _ h).mpr fun _ => id

-- Arbitrary additives include the two nullary cases.
abbrev sup (F : I → List X → Prop) := j (fun x => ∃ i, F i x)

theorem sup_le (F : I → List X → Prop) (h : Fact A) :
    sup P F ≤ A ↔ ∀ i, F i ≤ A := by
  refine (cl_le (fits P) _ _ h).trans ?_
  exact ⟨fun k i x a => k x ⟨i,a⟩,fun k x ⟨i,a⟩ => k i x a⟩

theorem le_sup (F : I → List X → Prop) (i : I) : F i ≤ sup P F :=
  fun _ h => unit _ ⟨i,h⟩

theorem inf_closed (F : I → List X → Prop) (h : ∀ i, Fact (F i)) :
    Fact (fun x => ∀ i, F i x) :=
  fun x k i => h i x (cl_mono (fits P) _ _ (fun _ a => a i) x k)

theorem le_inf (F : I → List X → Prop) :
    A ≤ (fun x => ∀ i, F i x) ↔ ∀ i, A ≤ F i :=
  ⟨fun h i x a => h x a i,fun h x a i => h i x a⟩

/-- Arbitrary joins distribute in the first slot by residuation. -/
theorem sup_tensor (F : I → List X → Prop) :
    tensor P (sup P F) A = sup P (fun i => tensor P (F i) A) := by
  apply Std.le_antisymm
  · apply (residuation P _ _ _ (closed _ _)).mpr
    apply (sup_le P _ _ (lolli_closed P _ _ (closed _ _))).mpr
    intro i
    exact (residuation P _ _ _ (closed _ _)).mp
      (le_sup P (fun k => tensor P (F k) A) i)
  · exact (sup_le P _ _ (closed _ _)).mpr fun i =>
      tensor_mono P _ _ (le_sup P F i) (fun _ => id)

theorem tensor_sup (F : I → List X → Prop) :
    tensor P A (sup P F) = sup P (fun i => tensor P A (F i)) := by
  rw [comm,sup_tensor]
  exact congrArg (sup P) (funext fun i => comm P (F i) A)

/-- The pole is the original success predicate, including on the empty list. -/
theorem perp_one : perp P (one P) = P.ok := by
  funext z
  exact propext ⟨fun h => h [] (unit _ rfl),fun h _ a => a z (fun _ e => e ▸ h)⟩

theorem dualizing : lolli A P.ok = perp P A := by
  funext x
  apply propext
  exact ⟨fun h y a => (P.perm List.perm_append_comm).mp (h _ ⟨y,a,rfl⟩),
    fun h _ ⟨y,a,e⟩ => e ▸ (P.perm List.perm_append_comm).mp (h y a)⟩

theorem curry (h : Fact C) : lolli (tensor P A B) C = lolli A (lolli B C) := by
  apply (Yuta.Relational.entails_ext _ _).mp
  intro U
  change U ≤ lolli A (lolli B C) ↔ U ≤ lolli (tensor P A B) C
  rw [← residuation P _ _ _ (lolli_closed P B C h),← residuation P _ _ _ h,
      ← residuation P U _ _ h,assoc]

theorem perpendicular_tensor : perp P (tensor P A B) = lolli A (perp P B) := by
  have h : Fact P.ok := perp_one P ▸ perp_closed P (one P)
  rw [← dualizing,← dualizing,curry P A B P.ok h]

abbrev par := perp P (tensor P (perp P A) (perp P B))

theorem involution (h : Fact A) : perp P (perp P A) = A :=
  (doublePerp P A).trans ((closed_iff (fits P) A).mp h)

theorem par_comm : par P A B = par P B A := by
  unfold par
  rw [comm]

theorem par_assoc : par P (par P A B) C = par P A (par P B C) := by
  unfold par
  rw [involution P _ (closed _ _),involution P _ (closed _ _),assoc]

theorem par_unit (h : Fact A) : par P P.ok A = A := by
  unfold par
  rw [← perp_one,involution P _ (closed _ _),one_tensor,
      (closed_iff (fits P) _).mp (perp_closed P A),involution P A h]

theorem linear_implication (a : Fact A) (b : Fact B) :
    par P (perp P A) B = lolli A B := by
  rw [par,perpendicular_tensor,doublePerp,doublePerp,(closed_iff (fits P) A).mp a,(closed_iff (fits P) B).mp b]

theorem cut (b : Fact B) (c : Fact C) :
    tensor P (lolli A B) (lolli B C) ≤ lolli A C := by
  apply (residuation P _ _ _ c).mp
  rw [comm P (lolli A B),assoc]
  exact fun x u => evaluation P B C c x
    (tensor_mono P _ _ (fun _ => id) (evaluation P A B b) x u)

theorem deMorgan (F : I → List X → Prop) :
    perp P (sup P F) = fun x => ∀ i, perp P (F i) x := by
  funext x
  exact propext ⟨fun h i y a => h y (le_sup P F i y a),
    fun h _ c => c x (fun y ⟨i,a⟩ => h i y a)⟩

/-- The largest discardable, duplicable fact below a closed contract.
We take the join of all candidates, so no choice of a submonoid is required. -/
abbrev bang := sup P (fun u : {U : List X → Prop //
  U ≤ A ∧ U ≤ one P ∧ U ≤ tensor P U U} => u.val)

theorem promote (ab : A ≤ B) (w : A ≤ one P) (c : A ≤ tensor P A A) :
    A ≤ bang P B := fun _ a => unit _ ⟨⟨A,ab,w,c⟩,a⟩

theorem dereliction (a : Fact A) : bang P A ≤ A :=
  (sup_le P _ _ a).mpr fun u => u.property.1

theorem weakening : bang P A ≤ one P :=
  (sup_le P _ _ (closed _ _)).mpr fun u => u.property.2.1

theorem contraction : bang P A ≤ tensor P (bang P A) (bang P A) := by
  unfold bang
  apply (sup_le P _ _ (closed _ _)).mpr
  intro u
  exact fun x a => tensor_mono P _ _ (le_sup P _ u) (le_sup P _ u) x (u.property.2.2 x a)

theorem digging : bang P (bang P A) = bang P A :=
  Std.le_antisymm (dereliction P _ (closed _ _))
    (promote P _ _ (fun _ => id) (weakening P A) (contraction P A))

theorem bang_mono (h : A ≤ B) : bang P A ≤ bang P B :=
  (sup_le P _ _ (closed _ _)).mpr fun u =>
    promote P _ _ (fun x a => h x (u.property.1 x a)) u.property.2.1 u.property.2.2

theorem bang_top : bang P (fun _ => True) = one P := by
  refine Std.le_antisymm (weakening P _) (promote P _ _ (fun _ _ => trivial) (fun _ => id) ?_)
  rw [one_tensor,(closed_iff (fits P) _).mp (closed _ _)]
  exact fun _ => id

theorem seely (a : Fact A) (b : Fact B) :
    bang P (fun x => A x ∧ B x) = tensor P (bang P A) (bang P B) := by
  apply Std.le_antisymm
  · exact fun x u => tensor_mono P _ _
      (bang_mono P _ A (fun _ h => h.1)) (bang_mono P _ B (fun _ h => h.2))
      x (contraction P _ x u)
  · have drop (U V : List X → Prop) : tensor P (bang P U) (bang P V) ≤ bang P V := by
      have k := tensor_mono P _ (bang P V) (weakening P U) (fun _ => id)
      rw [one_tensor,(closed_iff (fits P) _).mp (closed _ _)] at k
      exact k
    have left := drop B A
    rw [comm] at left
    refine promote P _ _ (fun x u =>
      ⟨dereliction P A a x (left x u),dereliction P B b x (drop A B x u)⟩)
      (fun x u => weakening P A x (left x u)) ?_
    have k := tensor_mono P _ _ (contraction P A) (contraction P B)
    conv at k => rhs; rw [assoc,← assoc P (bang P A) (bang P B) (bang P B),
      comm P (bang P A) (bang P B),assoc P (bang P B),← assoc]
    exact k

/-- Promotion under two reusable hypotheses, by Seely's isomorphism. -/
theorem promotion (a : Fact A) (b : Fact B)
    (h : tensor P (bang P A) (bang P B) ≤ C) :
    tensor P (bang P A) (bang P B) ≤ bang P C := by
  rw [← seely P A B a b] at h ⊢
  have k := bang_mono P _ _ h
  rw [digging] at k
  exact k

abbrev whyNot := perp P (bang P (perp P A))

theorem whyNot_rules :
    A ≤ whyNot P A ∧ P.ok ≤ whyNot P A ∧
    par P (whyNot P A) (whyNot P A) ≤ whyNot P A := by
  refine ⟨(polarity P _ _).mpr (dereliction P _ (perp_closed P A)),?_,?_⟩
  · rw [← perp_one]
    exact antitone P _ _ (weakening P _)
  · unfold par whyNot
    rw [involution P _ (closed _ _)]
    exact antitone P _ _ (contraction P _)

/-- Embed the existing resource quotient as principal facts. Entailment
reverses the order on success profiles, since a larger profile imposes
more conditions on possible replacements. -/
abbrev principalFact (r : P.Resource) (y : List X) :=
  ∀ f, P.valid (P.plus r f) → P.valid (P.plus (P.obs y) f)

theorem of_list (x : List X) :
    principalFact P (P.obs x) = j (fun t => t = x) := by
  funext y
  apply propext
  rw [principal]
  constructor
  · exact fun h z => h (P.obs z)
  · intro h f
    induction f using Quotient.inductionOn with
    | _ z => exact h z

theorem principal_closed (r : P.Resource) : Fact (principalFact P r) := by
  induction r using Quotient.inductionOn with
  | _ x => exact (of_list P x).symm ▸ closed (fits P) (fun t => t = x)

theorem principal_zero : principalFact P P.zero = one P := of_list P []

/-- The quotient generates every contract under arbitrary closed joins. -/
theorem density (a : Fact A) :
    sup P (fun x : {x // A x} => principalFact P (P.obs x.val)) = A := by
  apply Std.le_antisymm
  · apply (sup_le P _ _ a).mpr
    intro x
    rw [of_list]
    exact (cl_le (fits P) _ _ a).mpr fun _ e => e.symm ▸ x.property
  · exact fun x h => unit _ ⟨⟨x,h⟩,fun _ => id⟩

theorem principal_le (r s : P.Resource) :
    principalFact P s ≤ principalFact P r ↔
    ∀ f, P.valid (P.plus r f) → P.valid (P.plus s f) := by
  constructor
  · intro h
    induction s using Quotient.inductionOn with
    | _ x => exact h x (fun _ => id)
  · exact fun k _ a f b => a f (k f b)

theorem faithful : Function.Injective (principalFact P) := by
  intro r s e
  apply (P.distinguish r s).mpr
  have a := (principal_le P r s).mp (by rw [e]; exact fun _ => id)
  have b := (principal_le P s r).mp (by rw [e]; exact fun _ => id)
  exact fun f => ⟨a f,b f⟩

theorem principal_tensor (r s : P.Resource) :
    tensor P (principalFact P r) (principalFact P s) = principalFact P (P.plus r s) := by
  induction r using Quotient.inductionOn with
  | _ x =>
    induction s using Quotient.inductionOn with
    | _ y =>
      change tensor P (principalFact P (P.obs x)) (principalFact P (P.obs y)) =
        principalFact P (P.obs (x ++ y))
      rw [of_list,of_list,of_list,close_left,close_right]
      apply congrArg (cl (fits P))
      funext z
      exact propext ⟨by rintro ⟨_,_,rfl,rfl,rfl⟩; rfl,
        by rintro rfl; exact ⟨x,y,rfl,rfl,rfl⟩⟩

theorem permits (r : P.Resource) (n : Nat) :
    P.permits r n ↔ principalFact P (P.copies r n) ≤ principalFact P r :=
  (principal_le P r _).symm

end CompositionOrigin.Phase
