import Yuta.Kernel_Information
import Yuta.Kernel_DeclarationMorphismLaws

namespace Yuta.Decision.Partition
variable {I V : Type} (ok : (I → V) → Prop)

def mix (s : I → Bool) (x y : I → V) (i : I) := if s i then x i else y i
def Cut (s : I → Bool) := ∀ x y, ok x → ok y → ok (mix s x y)

-- Arbitrarily chosen legal parts can be assembled iff every pair of projections
-- that occurs separately also occurs together.
def Occurs (s : I → Bool) (x : I → V) :=
  ∃ y, ok y ∧ ∀ i, s i = true → x i = y i

theorem product (s : I → Bool) : Cut ok s ↔
    ∀ x, ok x ↔ Occurs ok s x ∧ Occurs ok (fun i => !s i) x := by
  constructor
  · intro c x
    refine ⟨fun h => ⟨⟨x,h,fun _ _ => rfl⟩,⟨x,h,fun _ _ => rfl⟩⟩,?_⟩
    rintro ⟨⟨y,hy,a⟩,⟨z,hz,b⟩⟩
    have e : x = mix s y z := by
      funext i
      cases h : s i with
      | true => simpa [mix,h] using a i h
      | false => simpa [mix,h] using b i (by simp [h])
    rw [e]; exact c y z hy hz
  · intro h x y a b
    apply (h _).mpr
    exact ⟨⟨x,a,fun i e => by simp [mix,e]⟩,
      ⟨y,b,fun i e => by simp at e; simp [mix,e]⟩⟩

theorem complement {s} (c : Cut ok s) : Cut ok (fun i => !s i) := by
  intro x y a b
  have e : mix (fun i => !s i) x y = mix s y x := by
    funext i; cases h : s i <;> simp [mix,h]
  rw [e]; exact c y x b a

theorem inter {s t} (c : Cut ok s) (d : Cut ok t) :
    Cut ok (fun i => s i && t i) := by
  intro x y a b
  have e : mix (fun i => s i && t i) x y = mix s (mix t x y) y := by
    funext i; cases h : s i <;> simp [mix,h]
  rw [e]; exact c _ _ (d x y a b) b

def Together (i j : I) := ∀ s, Cut ok s → s i = s j

theorem equivalence : Equivalence (Together ok) :=
  ⟨fun _ _ _ => rfl,fun h s c => (h s c).symm,fun e f s c => (e s c).trans (f s c)⟩

-- Construct a cut that separates the chosen index from every separable index.
theorem isolate (i : I) (todo : List I) :
    ∃ s, Cut ok s ∧ s i = true ∧ ∀ j ∈ todo, s j = true → Together ok i j := by
  classical
  induction todo with
  | nil =>
    refine ⟨fun _ => true,?_,rfl,by simp⟩
    intro x y a _
    rw [show mix (fun _ => true) x y = x from funext fun j => by simp [mix]]; exact a
  | cons j js ih =>
    obtain ⟨s,c,u,v⟩ := ih
    by_cases h : Together ok i j
    · refine ⟨s,c,u,?_⟩
      intro k m z
      rcases List.mem_cons.mp m with rfl|m
      · exact h
      · exact v k m z
    · have sep : ∃ t, Cut ok t ∧ t i = true ∧ t j = false := by
        apply Classical.byContradiction
        intro no
        apply h
        intro t ct
        cases a : t i <;> cases b : t j
        · rfl
        · exact False.elim (no ⟨_,complement ok ct,by simp [a],by simp [b]⟩)
        · exact False.elim (no ⟨t,ct,a,b⟩)
        · rfl
      obtain ⟨t,d,r,w⟩ := sep
      refine ⟨_,inter ok c d,by simp [u,r],?_⟩
      intro k m z
      rcases List.mem_cons.mp m with rfl|m
      · simp [w] at z
      · exact v k m (Bool.and_eq_true _ _ |>.mp z).1

theorem finest (all : List I) (cover : ∀ j, j ∈ all) (i : I) :
    ∃ s, Cut ok s ∧ ∀ j, s j = true ↔ Together ok i j := by
  obtain ⟨s,c,u,v⟩ := isolate ok i all
  exact ⟨s,c,fun j => ⟨v j (cover j),fun h => (h s c).symm.trans u⟩⟩

#print axioms product
#print axioms finest
#print axioms Yuta.Information.decode_iff

-- A witness is needed for the empty product too.
theorem assemble (all : List I) (cover : ∀ j, j ∈ all) (inh : ∃ x, ok x)
    (goal : I → V) :
    ok goal ↔ ∀ i, ∃ x, ok x ∧ ∀ j, Together ok i j → goal j = x j := by
  refine ⟨fun h _ => ⟨goal,h,fun _ _ => rfl⟩,?_⟩
  intro localOK
  have patch (todo : List I) : ∃ x, ok x ∧ ∀ j ∈ todo, goal j = x j := by
    induction todo with
    | nil => obtain ⟨x,h⟩ := inh; exact ⟨x,h,by simp⟩
    | cons i is ih =>
      obtain ⟨x,h,e⟩ := ih
      obtain ⟨y,k,f⟩ := localOK i
      obtain ⟨s,c,v⟩ := finest ok all cover i
      refine ⟨_,c y x k h,?_⟩
      intro j mem
      by_cases z : s j = true
      · simpa [mix,z] using f j ((v j).mp z)
      · rcases List.mem_cons.mp mem with rfl|m
        · exact False.elim (z ((v _).mpr ((equivalence ok).refl _)))
        · simpa [mix,z] using e j m
  obtain ⟨x,h,e⟩ := patch all
  rw [show goal = x from funext fun i => e i (cover i)]
  exact h
#print axioms assemble
end Yuta.Decision.Partition
