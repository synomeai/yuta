import Yuta.Kernel.UK3.Principal
import Yuta.Kernel.UK3.Reduction
import Yuta.Kernel.UK3.IotaUsage
namespace UK3
open UK2
open YutaUsage (D Q Mode Fits Rig rank)
namespace Usage

variable {d : Env} {g h : Ctx} {u v w z : Uses} {b : Binder}

abbrev Small (x y : Q) := rank x ≤ rank y ∧ (rank y ≤ 1 → x = y)
theorem smaller {x y a b} (h : Small x y) (k : Small a b) : Small (x+a) (y+b) := by
  revert h k; cases x <;> cases y <;> cases a <;> cases b <;> decide +revert
theorem scaled (x) {a b} (k : Small a b) : Small (x*a) (x*b) := by
  revert k; cases x <;> cases a <;> cases b <;> decide +revert

theorem self (u : Uses) : Within u u := fun _ _ => ⟨Nat.le_refl _,fun _ => rfl⟩
theorem trans (a : Within u v) (b : Within v w) : Within u w := by
  intro i c
  exact ⟨Nat.le_trans (a i c).1 (b i c).1,fun h => ((a i c).2 (Nat.le_trans (b i c).1 h)).trans ((b i c).2 h)⟩
theorem add (a : Within u v) (b : Within w z) : Within (plus u w) (plus v z) :=
  fun i c => smaller (a i c) (b i c)
theorem scale (x : D) (a : Within u v) : Within (times x u) (times x v) :=
  fun i c => scaled (x.get c) (a i c)
theorem down (a : Within u v) : Within (tail u) (tail v) := fun i => a (i+1)
theorem fits {m : Mode} (a : Within u v) (i) (k : Fits m (v i)) : Fits m (u i) := by
  intro c
  have hp : ∀ x y : Q, Small x y → rank (m.low.get c) ≤ rank y →
      rank y ≤ rank (m.weight.get c) → rank (m.low.get c) ≤ rank x := by
    intro x y
    match c with
    | 0 | 1 => cases m with
      | index | copied => cases x <;> cases y <;> decide
      | pass l => cases l <;> cases x <;> cases y <;> decide
  exact ⟨hp _ _ (a i c) (k c).1 (k c).2,Nat.le_trans (a i c).1 (k c).2⟩
theorem cap (a : Within u v) (k : Capture g v) : Capture g u := by
  intro i c f
  rcases k i c f with e|e
  · exact .inl e
  · exact .inr (((a i 0).2 (by rw [e]; decide)).trans e)
theorem pays {ms} (a : Within u v) (k : Pays ms v w) : Pays ms u w := by
  intro i c small
  have h := k i c small
  rw [(a i c).2 (by omega)]
  exact h

-- Only the logical upper bound is needed to rule out capture.
def Upper (frame : Ctx) (u : Uses) := ∀ i b, frame[i]? = some b →
  rank ((u i).get 0) ≤ rank (b.mode.weight.get 0)
theorem upperBudget (a : InBudget g u) : Upper g u := by
  intro i b e
  obtain ⟨p,rfl⟩ := List.getElem?_eq_some_iff.mp e
  exact (a ⟨i,p⟩ 0).2
theorem Upper.lower (h : Upper g v) (e : Within u v) : Upper g u :=
  fun i b f => Nat.le_trans (e i 0).1 (h i b f)
theorem Upper.left (h : Upper g (plus u v)) : Upper g u := by
  intro i b f
  have le : ∀ x y : Q, rank x ≤ rank (x+y) := by intro x y; cases x <;> cases y <;> decide
  exact Nat.le_trans (le _ _) (h i b f)
theorem Upper.right (h : Upper g (plus u v)) : Upper g v := by rw [plusComm] at h; exact h.left
theorem Upper.arg {m : Mode} (h : Upper g (times m.weight u)) (c : m.consumes = true) : Upper g u := by
  intro i b f
  have le : ∀ x : Q, rank x ≤ rank (m.weight.get 0 * x) := by
    cases m with
    | index | copied => contradiction
    | pass k => cases k <;> intro x <;> cases x <;> decide
  exact Nat.le_trans (le _) (h i b f)
theorem Upper.arm {ms} (h : Upper g v) (p : Pays ms u v) : Upper g u := by
  intro i b f
  have h1 := h i b f
  by_cases l : rank ((v i).get 0) ≤ 1
  · have a := p i 0 l; omega
  · have le : ∀ x : Q, rank x ≤ 2 := by intro x; cases x <;> decide
    have := le ((u i).get 0)
    omega

theorem Upper.bind (h : Upper g (tail u)) (f : Fits b.mode (u 0)) : Upper (b::g) u := by
  intro i z e
  cases i with
  | zero => simp at e; subst z; exact (f 0).2
  | succ i => exact h i z e

theorem Upper.reusable (h : Upper g (times b.mode.weight u)) (he : b.mode.weight.get 0 = .many) :
    Capture g u := by
  intro i c f
  have le := h i c f
  change rank (b.mode.weight.get 0 * (u i).get 0) ≤ _ at le
  rw [he] at le
  revert le
  cases (u i).get 0 <;> cases c.mode.weight.get 0 <;> decide

/-- The resources that are not type-only. -/
def Paid (frame : Ctx) (i : Nat) := ∀ b, frame[i]? = some b → b.mode.consumes = true

theorem Upper.live (h : Upper g u) : Live (Paid g) u := by
  intro i n b e
  have k := h i b e
  cases m : b.mode with
  | pass => rfl
  | index | copied =>
    rw [m] at k
    revert k n
    cases (u i).get 0 <;> decide

variable {s : Sub} {F : Uses → Uses}

def replaceTop (x u : Uses) := plus (times (u 0) x) (tail u)
theorem replaceLinear (x) : Linear (replaceTop x) where
  empty := by funext i; change 0 * x i + 0 = (0:D); rw [Rig.zm,Rig.za]
  add := by
    intro u v; funext i
    change (u 0 + v 0) * x i + (u (i+1) + v (i+1)) = _
    rw [Rig.mc,Rig.dist,Rig.mc (x i),Rig.mc (x i),Rig.aa,← Rig.aa (v 0 * x i),
      Rig.ac (v 0 * x i),Rig.aa,← Rig.aa]
    rfl
  scale := by
    intro a u; funext i
    change (a * u 0) * x i + a * u (i+1) = a * (u 0 * x i + u (i+1))
    rw [Rig.ma,Rig.dist]
  arms := by
    intro J ms u v k i c
    have e := ((k 0 c).scale ((x i).get c)).add (k (i+1) c)
    simp only [Rig.mc ((x i).get c)] at e
    exact e

theorem replaceInsert (x u) : replaceTop x (insert u) = u := by
  funext i; change 0 * x i + u i = _; rw [Rig.zm,Rig.za]
theorem replaceFirst (x) : replaceTop x (delta 0) = x := by
  funext i; change 1 * x i + 0 = _
  rw [Rig.om,Rig.ac,Rig.za]

theorem weight {m : Mode} {x} (a : Fits m x) (u) : Within (times x u) (times m.weight u) := by
  intro i c
  change Small (x.get c * (u i).get c) (m.weight.get c * (u i).get c)
  rw [Rig.mc,Rig.mc (m.weight.get c)]
  apply scaled
  refine ⟨(a c).2,?_⟩
  have h := a c
  revert h
  match c with
  | 0 | 1 =>
    cases m with
    | index | copied => first | cases x.get 0 <;> decide | cases x.get 1 <;> decide
    | pass l => cases l <;> first | cases x.get 0 <;> decide | cases x.get 1 <;> decide

/-- The bills of the arms after a step: the same slots, each using less. -/
inductive Lighter : Bills → Bills → Prop where
  | nil : Lighter [] []
  | cons {ms : List Mode} {a b : Uses} {ps qs : Bills} : Within a b → Lighter ps qs →
      Lighter ((ms,a)::ps) ((ms,b)::qs)

theorem Lighter.back {ps qs} (h : Lighter ps qs) {p} (m : p ∈ ps) :
    ∃ u, (p.1,u) ∈ qs ∧ Within p.2 u := by
  induction h with
  | nil => contradiction
  | cons a _ ih =>
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨_,List.mem_cons_self ..,a⟩
    · obtain ⟨u,m,w⟩ := ih m; exact ⟨u,List.mem_cons_of_mem _ m,w⟩
theorem Lighter.forth {ps qs} (h : Lighter ps qs) {q} (m : q ∈ qs) :
    ∃ v, (q.1,v) ∈ ps ∧ Within v q.2 := by
  induction h with
  | nil => contradiction
  | cons a _ ih =>
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨_,List.mem_cons_self ..,a⟩
    · obtain ⟨u,m,w⟩ := ih m; exact ⟨u,List.mem_cons_of_mem _ m,w⟩

/-- A step in an arm leaves the total of the elimination as it was. -/
theorem Lighter.bill {ps qs k} (h : Lighter ps qs) (b : Bill qs k) : Bill ps k := by
  intro i c
  refine ⟨fun ⟨p,m⟩ => ?_,fun one => ?_⟩
  · obtain ⟨u,m,w⟩ := h.back m
    exact pays w (b.pays m) i c
  · obtain ⟨⟨q,m⟩,e⟩ := (b i c).2 one
    obtain ⟨v,m,w⟩ := h.forth m
    refine ⟨⟨_,m⟩,?_⟩
    simp only at e ⊢
    rw [(w i c).2 (by rw [e]; decide),e]

end Usage

end UK3
