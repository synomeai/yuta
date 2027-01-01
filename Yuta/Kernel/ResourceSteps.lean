import Yuta.Kernel.Principal
import Yuta.Kernel.Conservation

namespace Yuta.Metatheory
open Yuta.Term
open YutaUsage (D Q Grant Fits Rig rank)
/-- Retyping preserves local modes and leaves every global at the same offset. -/
theorem _root_.Yuta.Typing.Retypes.policy {g h : Ctx} (w : Yuta.Typing.Retypes g h)
    (len : h.length = g.length) {α : Type} (xs : List α) (binding : α → Binder) :
    Policy xs binding g h id := by
  refine ⟨Yuta.Typing.idLinear,fun _ _ _ => by rw [len]; rfl,?_⟩
  intro v k i b e
  by_cases l : i < h.length
  · rw [List.getElem?_append_left l] at e
    have m : i < g.length := len ▸ l
    obtain ⟨_,x,y,_⟩ := w i _ (List.getElem?_eq_getElem m)
    rw [e] at x; cases x
    rw [y]
    exact k i _ (by rw [List.getElem?_append_left m]; exact List.getElem?_eq_getElem m)
  · rw [List.getElem?_append_right (by omega)] at e
    exact k i b (by rw [List.getElem?_append_right (by omega),← len]; exact e)

namespace Usage

variable {d : Env} {g h : Ctx} {u v w z : Uses} {b : Binder}

theorem smaller {x y a b} (h : Small x y) (k : Small a b) : Small (x+a) (y+b) := by
  revert h k; cases x <;> cases y <;> cases a <;> cases b <;> decide +revert
theorem scaled (x) {a b} (k : Small a b) : Small (x*a) (x*b) := by
  revert k; cases x <;> cases a <;> cases b <;> decide +revert

/-- Per-channel budget, including weights that have no binder mode. -/
def Admits (w x : D) := ∀ c, Small (x.get c) (w.get c)

/-- Exactly the extra demands that preserve every legal bill. -/
theorem absorb_budget {w x : D} :
    w + x = w ↔ ∀ y, Admits w y → Admits w (x+y) := by
  constructor
  · intro h y ok c
    rcases (absorb_iff (w.get c) (x.get c)).mp (congrArg (fun d : D => d.get c) h) with many|z
    · exact (small_iff ..).mpr (.inr many)
    · change Small (x.get c + y.get c) _
      rw [z,Rig.za]; exact ok c
  · intro h
    have k := h w (fun _ => ⟨Nat.le_refl _,fun _ => rfl⟩)
    rw [Rig.ac] at k
    exact YutaUsage.Grade.ext fun c =>
      YutaUsage.rank_injective (Nat.le_antisymm (k c).1 (Q.le_add _ _))

/-- Logical absorption and a legal bill imply full absorption for every
bill precisely outside the live-once, logically unrestricted weight. -/
theorem capture_general (w : D) :
    (∀ x : D, w.get 0 + x.get 0 = w.get 0 →
      Admits w x → w + x = w) ↔ w ≠ Grant.mixed.weight := by
  constructor
  · rintro safe rfl
    have eq := safe _ rfl (fun _ => ⟨Nat.le_refl _,fun _ => rfl⟩)
    exact absurd (congrArg (fun d : D => d.get 1) eq) (by decide)
  · intro h x logical ok
    rw [absorb_iff] at logical
    rw [absorb_channels, Fin.forall_fin_two]
    refine ⟨fun n => logical.resolve_right n, fun n => ?_⟩
    have many := logical.resolve_right fun z => n (by rw [Yuta.Typing.noPaid z]; rfl)
    rcases (small_iff ..).mp (ok 1) with eq | done
    case inr => exact done
    rw [eq] at n
    cases e : w.get 1 with
    | none => exact absurd e n
    | once => exact absurd (YutaUsage.Grade.ext (by intro i; match i with | 0 => exact many | 1 => exact e)) h
    | many => rfl

theorem add (a : Within u v) (b : Within w z) : Within (plus u w) (plus v z) :=
  fun i c => smaller (a i c) (b i c)
theorem scale (x : D) (a : Within u v) : Within (times x u) (times x v) :=
  fun i c => scaled (x.get c) (a i c)
theorem down (a : Within u v) : Within (tail u) (tail v) := fun i => a (i+1)
end Usage

open Yuta.Typing

theorem _root_.Yuta.Typing.Reusable.iff_channels {frame : Ctx} {u : Uses} :
    Reusable frame u ↔ ∀ i b, frame[i]? = some b → ∀ c,
      (u i).get c ≠ 0 → b.mode.weight.get c = .many := by
  simp only [Reusable,Absorbs,id_eq,Usage.absorb_channels]

theorem _root_.Yuta.Typing.Reusable.within {r u v} (h : Reusable r v) (k : Within u v) : Reusable r u := by
  refine Reusable.iff_channels.mpr fun i b e c used => Reusable.iff_channels.mp h i b e c fun z => used ?_
  exact ((k i c).2 (by rw [z]; decide)).trans z

/-- Erasing runtime demand turns logical capture into ordinary reuse. -/
theorem Capture.iff_erased {g u} : Capture g u ↔ Reusable g (times Grant.erased.weight u) := by
  constructor
  · intro h i b e
    apply YutaUsage.Grade.ext
    intro c
    match c with
    | 0 =>
      change _ + (1 : Q) * (u i).get 0 = _
      rw [Rig.om]; exact h i b e
    | 1 =>
      change _ + (0 : Q) * (u i).get 1 = _
      rw [Rig.zm,Rig.az]; rfl
  · intro h i b e
    have eq := congrArg (fun d : D => d.get 0) (h i b e)
    change _ + (1 : Q) * (u i).get 0 = _ at eq
    rwa [Rig.om] at eq

/-- Linear maps commute with erasure, so one preservation proof suffices. -/
theorem Linear.capture {F : Uses → Uses} {g h : Ctx} (lin : Linear F)
    (keep : ∀ u, Reusable g u → Reusable h (F u)) (u : Uses) (ok : Capture g u) :
    Capture h (F u) := by
  rw [Capture.iff_erased,← lin.scale]
  exact keep _ (Capture.iff_erased.mp ok)

namespace Usage
variable {d : Env} {g h : Ctx} {u v w z : Uses} {b : Binder}

theorem cap (a : Within u v) (k : Capture g v) : Capture g u :=
  Capture.iff_erased.mpr ((Capture.iff_erased.mp k).within (scale _ a))

theorem pays {ms} (a : Within u v) (k : Pays ms v w) : Pays ms u w := by
  intro i c small
  have h := k i c small
  rw [(a i c).2 (by omega)]
  exact h

theorem Upper.left (h : Upper g (plus u v)) : Upper g u :=
  fun i b f => Nat.le_trans (Q.le_add _ _) (h i b f)
theorem Upper.right (h : Upper g (plus u v)) : Upper g v := by rw [plusComm] at h; exact h.left
theorem Upper.arg {m : Grant} (h : Upper g (times m.weight u)) (c : m.consumes = true) : Upper g u :=
  fun i b f => Nat.le_trans (Q.le_mul (m.consumes_iff.mp c) _) (h i b f)
theorem Upper.arm {ms} (h : Upper g v) (p : Pays ms u v) : Upper g u :=
  fun i b f => Nat.le_trans (p i 0).le (h i b f)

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
  change c.mode.weight.get 0 + (u i).get 0 = c.mode.weight.get 0
  revert le
  cases (u i).get 0 <;> cases c.mode.weight.get 0 <;> decide

/-- The resources that are not type-only. -/
def Paid (frame : Ctx) (i : Nat) := ∀ b, frame[i]? = some b → b.mode.consumes = true

theorem Upper.live (h : Upper g u) : Live (Paid g) u :=
  fun i n b e => b.mode.consumes_iff.mpr (Q.nonzero (h i b e) n)

variable {s : Sub} {F : Uses → Uses}

def replaceTop (x u : Uses) := plus (times (u 0) x) (tail u)
theorem replaceLinear (x) : Linear (replaceTop x) where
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

theorem Admits.timesWithin {w x : D} (a : Admits w x) (u) :
    Within (times x u) (times w u) := by
  intro i c
  change Small (x.get c * (u i).get c) (w.get c * (u i).get c)
  rw [Rig.mc,Rig.mc (w.get c)]
  exact scaled _ (a c)

theorem weight {m : Grant} {x} (a : Fits m x) (u) : Within (times x u) (times m.weight u) :=
  Admits.timesWithin (fits_iff.mp a) u

/-- Paying the declared multiplier is equivalent to paying every
admitted multiplier, with the same surrounding demand. -/
theorem _root_.Yuta.Typing.Budget.scalars {g : Ctx} {w : D} {u r : Uses} :
    Budget g (plus (times w u) r) ↔
      ∀ x, Admits w x → Budget g (plus (times x u) r) :=
  ⟨fun ok _ a => ok.within (add (a.timesWithin u) (self r)),
   fun all => all w fun _ => ⟨Nat.le_refl _,fun _ => rfl⟩⟩

-- Two copies saturate each nonzero channel. The rest must meet its own
-- obligations even when the repeated demand is used zero times.
theorem doubleFits (m : Grant) (x r : D) :
    Fits m (x+(x+r)) ↔ m.weight + x = m.weight ∧ Fits m r := by
  have channel (a y w : Q) :
      Usage.Small (a+(a+y)) w ↔ (a ≠ 0 → w = .many) ∧ Usage.Small y w := by
    cases a <;> cases y <;> cases w <;> decide
  simp only [Usage.fits_iff,Usage.absorb_channels,← forall_and]
  exact forall_congr' fun c => channel (x.get c) (r.get c) (m.weight.get c)

theorem reuse_weight : Grant.reuse.weight = 1 + 1 :=
  YutaUsage.Grade.ext fun c => by match c with | 0 | 1 => rfl

theorem twice_eq (x r : Uses) :
    plus (times Grant.reuse.weight x) r = plus x (plus x r) := by
  rw [reuse_weight]
  funext i
  change (1 + 1 : D) * x i + r i = x i + (x i + r i)
  rw [Rig.mc,Rig.dist,Rig.mc (x i) 1,Rig.om,Rig.aa]

theorem saturated_bill {g : Ctx} {x r : Uses} :
    Budget g (plus (times Grant.reuse.weight x) r) ↔ Reusable g x ∧ Budget g r := by
  rw [twice_eq]
  simp only [Budget,Reusable,Absorbs,id_eq,← forall_and]
  exact forall_congr' fun i => forall_congr' fun b => forall_congr' fun _ => doubleFits b.mode (x i) (r i)

/-- The call grade scales only the captures. Checking the original
bill and, when necessary, absorption is an exact short cut. -/
theorem call_budget {g : Ctx} {x r : Uses} (k : YutaUsage.Calls) :
    Budget g (plus (times (⟨fun _ => k.val,fun _ _ _ => Nat.le_refl _⟩ : D) x) r) ↔
      (k = .many → Reusable g x) ∧ Budget g (plus x r) := by
  have unit : times 1 x = x := funext fun _ => Rig.om _
  rcases k.eq_once_or_many with rfl | rfl
  · change Budget g (plus (times 1 x) r) ↔ _
    rw [unit]
    exact ⟨fun paid => ⟨fun e => (by cases e),paid⟩,And.right⟩
  · change Budget g (plus (times (1 + 1) x) r) ↔ _
    rw [← reuse_weight]
    constructor
    · intro paid
      refine ⟨fun _ => (saturated_bill.mp paid).1,?_⟩
      rw [← unit]
      exact Budget.scalars.mp paid 1 fun c => (small_iff ..).mpr (.inr (by rw [reuse_weight]; rfl))
    · rintro ⟨repeatable,paid⟩
      rw [twice_eq]
      exact fun i b e => fits_iff.mpr (absorb_budget.mp (repeatable rfl i b e) _ (fits_iff.mp (paid i b e)))

/-- The checker validates one lambda exactly when each admitted
multiplier can be paid in the surrounding context. -/
theorem lambda_budget {g : Ctx} {k : YutaUsage.Calls} {b : Grant} {u r : Uses} :
    (Yuta.Admission.Demand.closure true (Reusable g) k b u ∧ Budget g (plus (tail u) r)) ↔
      Fits b (u 0) ∧ ∀ a : D, (∀ c, Small (a.get c) k.val) →
        Budget g (plus (times a (tail u)) r) := by
  simp only [Yuta.Admission.Demand.closure,forall_const,and_assoc]
  exact and_congr_right fun _ => (call_budget k).symm.trans Budget.scalars

/-- The bills of the arms after a step: the same slots, each using less. -/
inductive Lighter : Bills → Bills → Prop where
  | nil : Lighter [] []
  | cons {ms : List Grant} {a b : Uses} {ps qs : Bills} : Within a b → Lighter ps qs →
      Lighter ((ms,a)::ps) ((ms,b)::qs)

/-- Both directions matter: no new arm is charged, and the witness for a
unit charge in the old list still occurs in the new one. -/
theorem Lighter.members {ps qs} (h : Lighter ps qs) :
    (∀ p ∈ ps, ∃ u, (p.1,u) ∈ qs ∧ Within p.2 u) ∧
    (∀ q ∈ qs, ∃ v, (q.1,v) ∈ ps ∧ Within v q.2) := by
  induction h with
  | nil => constructor <;> intro _ m <;> cases m
  | cons a _ ih =>
    constructor <;> refine List.forall_mem_cons.mpr ⟨⟨_,List.mem_cons_self ..,a⟩,fun p m => ?_⟩
    · obtain ⟨u,e,w⟩ := ih.1 p m; exact ⟨u,List.mem_cons_of_mem _ e,w⟩
    · obtain ⟨v,e,w⟩ := ih.2 p m; exact ⟨v,List.mem_cons_of_mem _ e,w⟩

/-- A step in an arm leaves the total of the elimination as it was. -/
theorem Lighter.bill {ps qs k} (h : Lighter ps qs) (b : Bill qs k) : Bill ps k := by
  intro i c
  refine ⟨fun ⟨p,m⟩ => ?_,fun one => ?_⟩
  · obtain ⟨u,m,w⟩ := h.members.1 p m
    exact pays w (b.pays m) i c
  · obtain ⟨⟨q,m⟩,e⟩ := (b i c).2 one
    obtain ⟨v,m,w⟩ := h.members.2 q m
    refine ⟨⟨_,m⟩,?_⟩
    simp only at e ⊢
    rw [(w i c).2 (by rw [e]; decide),e]

/-- A substitution combines the charge of the argument with that of the tail. -/
theorem absorb_subst {w a x y : Q} (rest : w + y = w)
    (arg : a ≠ 0 → w + x = w) : w + (a*x + y) = w := by
  rw [← Rig.aa,show w + a*x = w from (absorb_iff ..).mpr (by
    by_cases z : a = 0
    · exact .inr (by rw [z,Rig.zm])
    exact ((absorb_iff ..).mp (arg z)).imp_right fun e => by rw [e,Rig.mc,Rig.zm]),rest]

end Usage

open Usage in
theorem Policy.replace {α : Type} {xs : List α} {binding : α → Binder} {g : Ctx} {b : Binder} {u : Uses}
    (hi : Upper (g ++ xs.map binding) (times b.mode.weight u)) :
    Policy xs binding (b::g) g (replaceTop u) := by
  refine ⟨replaceLinear u,?_,?_⟩
  · intro e i _
    rw [List.length_cons,Nat.succ_add,deltaSucc,replaceInsert]
  · intro v cap i z e
    exact absorb_subst (cap (i+1) z e) fun n =>
      hi.reusable (((absorb_iff ..).mp (cap 0 b rfl)).resolve_right n) i z e

/-- The checker succeeds with erasure and meets every valid account when live. -/
def PricedBy (allow : Bool → Expr → Uses → Prop) (spends : Expr → Uses → Prop) (t : Expr) :=
  (∃ u, allow false t u) ∧ ∀ {u}, spends t u → ∃ w, allow true t w ∧ Within w u

namespace PricedBy
variable {allow : Bool → Expr → Uses → Prop} {spends : Expr → Uses → Prop} {t : Expr}

theorem free (all : ∀ live, allow live t zero) (only : ∀ {u}, spends t u → u = zero) :
    PricedBy allow spends t :=
  ⟨⟨_,all _⟩,fun s => by rw [only s]; exact ⟨_,all _,Usage.self _⟩⟩

theorem arg {u} (p : PricedBy allow spends t) (b : Grant) (pay : b.consumes = true → spends t u) :
    ∃ v, allow (true && b.consumes) t v ∧ Within (times b.weight v) (times b.weight u) := by
  cases live : b.consumes with
  | false =>
    obtain ⟨v,h⟩ := p.1
    have off : b.weight = 0 := Yuta.Typing.noPaid (by simpa [← Bool.not_eq_true,b.consumes_iff] using live)
    exact ⟨v,h,by rw [off,zeroScale,zeroScale]; exact Usage.self _⟩
  | true =>
    obtain ⟨v,h,k⟩ := p.2 (pay live)
    exact ⟨v,h,Usage.scale _ k⟩
end PricedBy

end Yuta.Metatheory
