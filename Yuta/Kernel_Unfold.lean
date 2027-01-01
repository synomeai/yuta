import Yuta.Kernel_Terms
import Yuta.Kernel_FamilyReduction
import Yuta.Kernel_Audit
import Yuta.Kernel_MorphismLaws

/-! What a checked term pays for its names is what the term with every body in
its place pays for the holes. So the theorems about reduction apply to every
term that the checker accepts. -/
namespace Yuta.Typing
open Yuta.Term Yuta.Metatheory Expr
open YutaUsage (D Q Grant Fits Rig rank)
open Yuta.Decision.Total (yields found require fromSome viaPi_inv viaPair_inv actual)

/-! ## An accepted demand is an account -/
section
variable {c : Column} {g : Ctx}

theorem armsSpend {n k ps m rs p xs qs} (a : arms n k ps m true rs p xs (fun x _ b => Allow c g b x) qs)
    (ih : ∀ x ∈ xs, ∀ u, Allow c g true x u → Spends c g x u) :
    Alternatives c g n k (rs.zip (p.zip xs)) (bills qs) := by
  induction rs generalizing p xs qs with
  | nil =>
    cases p <;> cases xs <;> try exact False.elim a
    change [] = qs at a; subst qs; exact .empty
  | cons z rs rec =>
    obtain ⟨r,i⟩ := z
    cases p <;> cases xs <;> try exact False.elim a
    rw [arms] at a
    obtain ⟨s,h,u,j,w,t,e⟩ := a
    unfold yields at e; subst qs
    exact .branch (fromSome h) (ih _ (by simp) _ j) (rec t fun y hy => ih _ (by simp [hy]))

theorem spends {g t u} (p : Allow c g true t u) : Spends c g t u := by
  cases p with
  | useUniv => exact .univ
  | useVar a => exact .var (Option.isSome_iff_exists.mp a).choose_spec
  | useGlobal p =>
    obtain ⟨⟨a,i⟩,h,rfl⟩ := p
    unfold found at h
    have name := List.find?_some h; exact .global (List.mem_of_find?_eq_some h) (eq_of_beq name)
  | usePi => exact .pi
  | useSigma => exact .sigma
  | useFam => exact .fam
  | useLam _ _ j h => exact .lam (spends j) (h rfl).1 (h rfl).2
  | useApp _ j f x _ =>
    simpa only [Yuta.Admission.Demand.app,Yuta.Admission.Demand.logical,plusZero] using
      SpendsFor.app j (.refl _) (spends f) (.cons (fun c => spends (by simpa [Yuta.Admission.Demand.input,c] using x)) .nil)
  | usePack r _ x y _ _ =>
    simpa only [Yuta.Admission.Demand.pack,Yuta.Admission.Demand.argument,Yuta.Admission.Demand.logical,plusZero] using
      SpendsFor.pack (act := c.view.act) r.2.2.1.join (.cons (fun c => spends (by simpa [Yuta.Admission.Demand.input,c] using x))
        (.cons (fun c => spends (by simpa [Yuta.Admission.Demand.input,c] using y)) .nil))
  | useSplit j _ x _ t z => exact .split j (.refl _) (spends x) (spends t) (z rfl).1 (z rfl).2
  | useIntro h r a =>
    exact .intro h r
      (actual.fold (go := fun x b => Allow c g b x) (Column.pass_iff.mp a) (Spends c g) (Actuals c g)
        .nil (fun h rest => .cons h rest) (fun _ _ _ s => spends s))
  | @useElim key f _ _ m _ _ _ ps p bs _ h l r _ x br =>
    have a := (Column.bills_iff (qs := []) (m := m) (rs := f.shape.rows.zipIdx) (p := p) (bs := bs)
      (by simpa using l) (by simpa using r.1)).mpr ⟨ps,br,rfl⟩
    exact .elim h l r.1 (spends x) (armsSpend a fun _ _ _ s => spends s) (chargeBill _)
termination_by sizeOf t
decreasing_by
  all_goals first | decreasing_tactic | (have := List.sizeOf_lt_of_mem (by assumption); simp_wf; omega)
end

/-! ## Budgets -/

theorem fitsAdd {m : Grant} {x y : D} (h : Fits m x) (k : m.weight + y = m.weight) :
    Fits m (y+x) :=
  Usage.fits_iff.mpr (Usage.absorb_budget.mp k x (Usage.fits_iff.mp h))

theorem Reusable.add {r u v} (h : Reusable r u) (k : Reusable r v) : Reusable r (plus u v) := by
  intro i b e
  simp only [Reusable,Absorbs,id_eq] at h k
  rw [plus,← Rig.aa,h i b e,k i b e]

theorem Reusable.scale {r u} (h : Reusable r u) (a : D) : Reusable r (times a u) := by
  refine iff_channels.mpr fun i b e c used => iff_channels.mp h i b e c fun z => used ?_
  change a.get c * (u i).get c = 0
  rw [z,Rig.mc,Rig.zm]

theorem Reusable.capture {r u} (h : Reusable r u) : Capture r u :=
  fun i b e => congrArg (fun d : D => d.get 0) (h i b e)

theorem reusableZero {r} : Reusable r zero := fun _ _ _ => Rig.az _

/-! ## Putting the bodies in their places -/

theorem Column.Ready.closed {c : Column} (v : c.Ready) : c.view.Closed := by
  intro k s
  show run s (((c.slot? k).bind Slot.body).getD (.global k)) = ((c.slot? k).bind Slot.body).getD (.global k)
  cases h : c.slot? k with
  | none => exact runGlobal _ _
  | some a =>
    have fit := (v.slots k a h).2
    unfold Slot.Fits at fit
    cases b : a.body with
    | none => rw [Option.bind_some,b]; exact runGlobal _ _
    | some t =>
      rw [b] at fit
      rw [Option.bind_some,b]
      exact typedFixed fit s fun i l => by simp at l

/-- `F` turns what is paid for the names into what the bodies pay for the holes. -/
structure Fills (c : Column) (F : Uses → Uses) : Prop where
  linear : Linear F
  reusable : ∀ u, Reusable (resources c []) u → Reusable (frame c.sig []) (F u)
  budget : ∀ u, Budget (resources c []) u → Budget (frame c.sig []) (F u)
  images : ∀ a i, (a,i) ∈ c.slots.zipIdx → a.binding.mode.consumes = true →
    Spends (flat c.sig) [] (c.view.glob a.name) (F (delta i))

theorem Moves.unfold {c : Column} (v : c.Ready) : Moves c (flat c.sig) c.view {} :=
  ⟨Links.unit v.sig.tidy,fun _ => avoidsNone _,v.sig.tidy,flatClosed _,fun t => by rw [flatAct,SigMap.actId]⟩

/-- `N` after passing the binders of `g`. -/
def beneath (N : Nat → Prop) : Ctx → Nat → Prop
  | [] => N
  | _::g => beyond (beneath N g)

theorem paidBeneath {c : Column} {u} : ∀ {g : Ctx}, Live (Usage.Paid (resources c g)) u →
    Live (beneath (Usage.Paid (resources c [])) g) u := by
  intro g l i n
  have := l i n
  clear l n
  induction g generalizing i with
  | nil => exact this
  | cons b g ih => cases i with
    | zero => trivial
    | succ i => exact ih i fun z e => this z e

/-! ## Every accepted column has such a map -/

/-- Families, and constants without a body, are added below what is there. -/
theorem flatMove {d e : Sig} {F} (w : Links nothing d e {}) (tidy : Tidy e) (lin : Linear F)
    (cap : ∀ u, Capture (frame d []) u → Capture (frame e []) (F u))
    (names : ∀ a i, (a,i) ∈ (flat d).slots.zipIdx → ∃ b j, (b,j) ∈ (flat e).slots.zipIdx ∧ b.name = a.name ∧ F (delta i) = delta j)
    {t u} (j : Spends (flat d) [] t u) : Spends (flat e) [] t (F u) := by
  have m : Moves (flat d) (flat e) {} {} := ⟨w,fun _ => avoidsNone _,tidy,flatClosed _,fun t => by simp only [flatAct,SigMap.actId]⟩
  have c : Carries (flat d) (flat e) {} {} Expr.var [] [] F (fun _ => True) := by
    refine ⟨fun i b e => by simp at e,lin,cap,fun i b e => by simp at e,fun a i mem _ => ?_⟩
    obtain ⟨b,j,x,y,z⟩ := names a i mem
    rw [runGlobal,List.length_nil,Nat.zero_add,z]
    simpa using SpendsFor.global (d := flat e) (act := (flat e).view.act) (frame := resources (flat e)) (J := Types (flat e).sig) (g := []) x y
  simpa only [SigMap.actId,idRun,id_eq] using c.spends m (fun _ _ => runGlobal _ _) j (avoidsNone t) Live.all

theorem Fills.same {c c' : Column} {F} (f : Fills c F) (slots : c'.slots = c.slots) (holes : c'.sig.holes = c.sig.holes)
    (w : Links nothing c.sig c'.sig {}) (tidy : Tidy c'.sig) : Fills c' F := by
  have view : c'.view = c.view := by unfold Column.view Column.slot?; rw [slots]
  have r : ∀ g, resources c' g = resources c g := fun g => by unfold resources; rw [slots]
  have fr : ∀ g, frame c'.sig g = frame c.sig g := fun g => by simp only [frame,resources,flat,holes]
  refine ⟨f.linear,?_,?_,fun a i mem live => ?_⟩
  · rw [r,fr]; exact f.reusable
  · rw [r,fr]; exact f.budget
  · rw [view]
    refine flatMove (F := id) w tidy idLinear (fun u h => by rw [fr]; exact h) (fun a i m => ?_) (f.images a i (slots ▸ mem) live)
    exact ⟨a,i,by simpa only [flat,holes] using m,rfl,rfl⟩

/-- A constant with a body pays with what the body pays. -/
def pay (v : Uses) (F : Uses → Uses) (u : Uses) : Uses := plus (times (u 0) v) (F (tail u))

theorem payLinear {v F} (l : Linear F) : Linear (pay v F) :=
  (Usage.replaceLinear v).comp l.extendUp

theorem slotNew (c : Column) (s : Slot) : ∀ k, (c.push (.const s)).view.glob k =
    if s.name = k then (s.body.map c.view.act).getD (.global k) else c.view.glob k := by
  intro k
  simp only [Column.view,Column.slot?,Column.push,List.find?_cons]
  by_cases e : s.name = k
  · simp [e,Slot.sight]
  · simp [e,Slot.sight,beq_eq_false_iff_ne.mpr e]

theorem oldName {c : Column} {s : Slot} (fresh : c.slot? s.name = none) {a i} (mem : (a,i) ∈ c.slots.zipIdx) : s.name ≠ a.name := by
  intro e
  have := List.find?_eq_none.mp fresh a (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp mem))
  simp [e] at this

theorem Fills.hole {c : Column} {F} (known : Declared c.sig) (v : c.Ready) (f : Fills c F) {s : Slot} (ok : ConstOK c s) (b : s.body = none) :
    Fills (c.push (.const s)) (extend F) := by
  have E := ok.declared known v
  have sig : (c.push (.const s)).sig = c.sig.const (s.sight c.view).toConst := by simp [Column.push,Slot.sight,b]
  have res : resources (c.push (.const s)) [] = c.view.binder s.binding::resources c [] := by
    simp [resources,Column.push,Slot.sight]
  have fr : frame (c.push (.const s)).sig [] = c.view.binder s.binding::frame c.sig [] := by
    rw [sig]; simp [frame,resources,flat,Sig.const,Slot.sight]
  have up : ∀ {P : Grant → D → Prop} {r r' : Ctx} {a : Binder}, (∀ u, (∀ (i : Nat) (b : Binder), r[i]? = some b → P b.mode (u i)) → ∀ (i : Nat) (b : Binder), r'[i]? = some b → P b.mode (F u i)) →
      ∀ u, (∀ (i : Nat) (b : Binder), (a::r)[i]? = some b → P b.mode (u i)) → ∀ (i : Nat) (b : Binder), (a::r')[i]? = some b → P b.mode (extend F u i) := by
    intro P r r' a h u k i b e
    cases i with
    | zero => exact k 0 b e
    | succ i => exact h (tail u) (fun i b e => k (i+1) b e) i b e
  refine ⟨f.linear.extendUp,?_,?_,fun a i mem live => ?_⟩
  · rw [res,fr]; exact up (P := fun m x => m.weight + x = m.weight) f.reusable
  · rw [res,fr]; exact up (P := fun m x => Fits m x) f.budget
  · rw [slotNew]
    rw [show (c.push (.const s)).slots = s.sight c.view::c.slots from rfl] at mem
    have at_ := List.mem_zipIdx_iff_getElem?.mp mem
    have here : (flat (c.push (.const s)).sig).slots = {(s.sight c.view).toConst with body := none}::(flat c.sig).slots := by
      rw [sig]; rfl
    cases i with
    | zero =>
      have e : a = s.sight c.view := by simpa using at_.symm
      subst e
      rw [show (s.sight c.view).name = s.name from rfl,ite_eq_left rfl,b,deltaHead f.linear]
      let D := flat (c.push (.const s)).sig
      have z := SpendsFor.global (d := D) (act := D.view.act) (frame := resources D) (J := Types D.sig) (g := []) (i := 0) (e := {(s.sight c.view).toConst with body := none})
        (List.mem_zipIdx_iff_getElem?.mpr (by rw [here]; rfl)) rfl
      rw [List.length_nil,Nat.zero_add] at z
      exact z
    | succ i =>
      have old : (a,i) ∈ c.slots.zipIdx := List.mem_zipIdx_iff_getElem?.mpr (by simpa using at_)
      rw [ite_eq_right (oldName ok.1.2.2 old),deltaSucc,extendInsert]
      have one : Keeps c.sig {} := ⟨rfl,fun _ _ _ => rfl⟩
      have w : Links nothing c.sig (c.push (.const s)).sig {} := known.known.sends one (fun _ _ h => by rw [sig]; exact h) fun k x h => by
        rw [sig]
        have ne : (s.sight c.view).name ≠ k := by
          rintro rfl
          have := v.rest _ ok.1.2.2
          rw [show (s.sight c.view).name = s.name from rfl,this] at h; cases h
        simp only [Sig.hole?,Sig.const,List.find?_cons,beq_eq_false_iff_ne.mpr ne]; exact h
      refine flatMove w E.tidy insertLinear (fun u h => ?_) (fun x j m => ?_) (f.images a i old live)
      · rw [fr]
        intro i b e
        cases i with
        | zero => exact Rig.az _
        | succ i => exact h i b e
      · refine ⟨x,j+1,?_,rfl,(deltaSucc j).symm⟩
        rw [List.mem_zipIdx_iff_getElem?] at m ⊢
        rw [here]; simpa using m

end Yuta.Typing
