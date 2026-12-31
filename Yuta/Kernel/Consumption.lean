import Yuta.Kernel.Runs
import Yuta.Kernel.UseSplit

/-! A local right to retire a logical slot. This is not permission to
free an address aliased by another root. No inspection of emitted code
or dynamic ownership test is needed to select the slot. -/
namespace Surface.Machine
open Yuta.Term Yuta.Metatheory Yuta.Admission

/-- Specification only. The actual selector uses the source rule. -/
def Code.takes (i : Nat) : Code → Prop
  | .call (.slot j) _ | .split (.slot j) _ | .elim _ _ (.slot j) => j = i
  | _ => False

theorem Emits.takes {d s live t c i} (e : Emits d s live t c)
    (atSlot : subject t = some i) (kept : live[i]? = some true) : c.takes i := by
  cases e <;> simp only [subject] at atSlot <;> try contradiction
  all_goals
    split at atSlot <;> try contradiction
    cases atSlot
    cases ‹Emits _ _ _ (.var _) _›
    simp [kept,Native.instructions,Code.takes]

private theorem Emits.slot_only {d s live t i} (e : Emits d s live t (.slot i)) :
    t = .var i := by
  generalize eq : Code.slot i = c at e
  cases e <;> try contradiction
  split at eq <;> cases eq
  rfl

theorem Emits.subject_of_takes {d s live t c i} (e : Emits d s live t c)
    (h : c.takes i) : subject t = some i := by
  cases e <;> simp only [Code.takes] at h <;> try contradiction
  case slot => split at h <;> rename_i eq <;> split at eq <;> contradiction
  all_goals
    split at h <;> try contradiction
    all_goals
      rename_i eq
      cases eq
      subst_vars
      have q := (‹Emits _ _ _ _ (.slot _)›).slot_only
      rw [q]
      rfl

/-- Generalize emission to a simultaneous split of the original bill.
The same proof applies to any live mask agreeing at this one slot. -/
theorem Emits.useSplit {D : Fams} {S : Scope} {live t c i u}
    (e : Emits D.sig S live t c) (a : Admit D S true t u) (b : Yuta.Typing.Budget S.frame u)
    (pick : S.consume t = some i) (kept : live[i]? = some true) :
    c.takes i ∧ Last u i ∧ ∃ rest, u = plus (delta i) rest ∧ (rest i).get 1 = .none := by
  obtain ⟨atSlot,lin⟩ := Scope.consume_iff.mp pick
  obtain ⟨r,eq⟩ := a.useSplit atSlot
  have last := linearLast b lin
  exact ⟨e.takes atSlot kept,last,r,eq,last.residual eq⟩

/-- A live argument cannot read the original function slot again.
The weight is essential: an erased argument can still mention it. -/
theorem appLast {d s i x u}
    (term : Admit d s true (.app (.var i) x) u) (last : Last u i) :
    ∃ m : YutaUsage.Mode, ∃ v, Admit d s m.consumes x v ∧
      u = plus (delta i) (times m.weight v) ∧ (m.live = true → (v i).get 1 = .none) := by
  cases term with
  | useApp _ _ f arg _ =>
    cases f
    refine ⟨_,_,arg,rfl,fun live => ?_⟩
    exact Classical.byContradiction fun h => used.scale live h (last.residual rfl)

theorem varPaid {d s i u} (h : Admit d s true (.var i) u) : (u i).get 1 ≠ .none := by
  cases h
  simp only [delta,beq_self_eq_true,ite_true]
  decide

-- Both projected fields remain available. The old name shifts by two.
theorem splitLast {d s i motive body u}
    (term : Admit d s true (.split (.var i) motive body) u) (last : Last u i) :
    ∃ ctx v, Admit d ctx true body v ∧ (v (i+2)).get 1 = .none := by
  cases term with
  | useSplit _ _ x _ sub _ => exact ⟨_,_,sub,(last _ _ rfl (varPaid x)).2⟩

-- Includes recursive routes. Use the kernel's payment theorem for each
-- actual arm, not just an upper bound on the sum of the branches.
theorem elimLast {d s i key p m bs u}
    (term : Admit d s true (.elim key p m bs (.var i)) u) (last : Last u i) :
    ∀ arm ∈ bs, ∃ v, Admit d s true arm v ∧ (v i).get 1 = .none := by
  intro arm mem
  cases term with
  | useElim _ lp lb _ x arms =>
    have right : arm ∈ (p.zip bs).map Prod.snd := by
      rwa [List.map_snd_zip (by omega)]
    obtain ⟨⟨bits,arm'⟩,memb,eq⟩ := List.mem_map.mp right
    change arm' = arm at eq
    subst arm'
    rename_i f _ _ _ _ _
    have all : (bits,arm) ∈ (f.shape.rows.zipIdx.zip (p.zip bs)).map Prod.snd := by
      rwa [List.map_snd_zip (by simp; omega)]
    obtain ⟨⟨row,rest⟩,member,eq⟩ := List.mem_map.mp all
    change rest = (bits,arm) at eq
    subst rest
    obtain ⟨v,ad,paid⟩ := armAt arms (fun _ h => (spentBill _).pays h) member
    have empty := (last _ _ rfl (varPaid x)).2
    exact ⟨v,ad,Classical.byContradiction fun usedArm =>
      paid i usedArm empty⟩

-- Forget only this slot. The frame may contain projected fields, other
-- arguments or closure captures. None of their values are changed.
theorem forgetSlot {Body : Type} {R : Execution Body} {d live g s r t u i}
    (frame : FrameFor R d true live g s r (Asked s t u)) (dead : (u i).get 1 = .none) :
    FrameFor R d true live (g.set i .absent) s r (Asked s t u) := by
  refine ⟨?_,frame.typed,?_,?_⟩
  · intro j v e
    rw [List.getElem?_set] at e
    split at e
    · split at e
      · cases e; exact .absent
      · contradiction
    · exact frame.loose j v e
  · intro j on asked
    simpa using frame.slot j on asked
  · intro j v on asked e
    have ne : i ≠ j := by intro eq; subst j; exact asked.1 dead
    exact frame.full j v on asked (by simpa [List.getElem?_set,ne] using e)

-- Specialize the existing correctness theorem for the continuation. The old
-- value need not be retained, even for the weak invariant on unused slots.
theorem afterUse {Body : Type} {R : Execution Body} {d live g s r t u i before after T c ty}
    (last : Last u i) (parts : u = plus before after) (paid : used before i)
    (frame : FrameFor R d true live g s r (Asked s t after))
    (ad : Admit d s true t after) (ev : EvalsFor R d T)
    (atT : place (run r ∘ s.sub) t = T)
    (gen : Generates R.ops d.sig s live t c)
    (typed : Yuta.Typing.Types d.sig [] T ty) :
    Runs (fun m => R.eval m (g.set i .absent) c) (HoldsFor R d true · T) :=
  ev _ _ _ _ _ _ _ _ _ atT gen typed ad (forgetSlot frame (last _ _ parts paid).2)

end Surface.Machine

namespace Yuta.Admission
open Yuta.Term Yuta.Metatheory Surface.Machine
variable {D : Fams} {S : Scope} {t : Expr}

-- In particular, reusing the entry cannot duplicate a linear charge.
theorem EntryCode.Valid.reusable {i : Item} {c : EntryCode}
    (saved : EntryCode.Valid D S i c) (ok : ItemOK D S i) (body : i.body = some t)
    (w : Walk D S t) (live : i.mode.consumes = true) :
    Yuta.Typing.Reusable S.frame c.cost.den := by
  obtain ⟨j,_,u,h,r⟩ := ok.body t body
  rw [w.usage_unique ⟨_,j⟩ (saved t body).1 h]
  exact r live

#print axioms EntryCode.Valid.reusable
end Yuta.Admission

/-! Direct eliminations consume a logical slot. This says nothing about
exclusive access to a physical address. No second walk is needed. -/
namespace Yuta.Admission
open Yuta.Term Yuta.Metatheory
variable {D : Fams} {S : Scope} {t a : Expr} {u : Uses}

/-- The two usage channels left after the direct operand. -/
def Scope.remaining (S : Scope) (t : Expr) (u : Uses) : Uses :=
  fun j => if S.consume t = some j then 0 else u j

namespace TermOK

theorem consumption (r : TermOK D S t a u) {i} (hit : S.consume t = some i) :
    Last u i ∧ ∃ rest, u = plus (delta i) rest ∧ (rest i).get 1 = .none := by
  obtain ⟨subj,lin⟩ := Scope.consume_iff.mp hit
  have last := linearLast r.budget lin
  obtain ⟨rest,e⟩ := r.admit.useSplit subj
  exact ⟨last,rest,e,last.residual e⟩

-- A consumed slot has unit cost by its frame budget alone. Both a
-- checked term and a projected derivation already carry this premise.
theorem residualOfBudget (budget : Yuta.Typing.Budget S.frame u) {i} (hit : S.consume t = some i) (v : Uses) :
    u = plus (delta i) v ↔ v = (S.remaining t u) := by
  have lin := (Scope.consume_iff.mp hit).2
  have paid : u i = 1 :=
    (budget i ⟨.pass .linear,.univ 0⟩ (by simp [Scope.frame,lin])).exact rfl
  constructor
  · intro e
    funext j
    by_cases eq : i = j
    · subst j
      rw [Scope.remaining,ite_eq_left hit]
      rw [e] at paid
      simp only [plus,delta,beq_self_eq_true,ite_true] at paid
      apply YutaUsage.Grade.ext
      intro c
      have h : (1 : YutaUsage.Q) + (v i).get c = 1 :=
        congrArg (fun x : YutaUsage.D => x.get c) paid
      change (v i).get c = 0
      revert h
      cases (v i).get c <;> decide
    · rw [Scope.remaining,e]
      simp [plus,delta,hit,eq,YutaUsage.Rig.za]
  · rintro rfl
    funext j
    by_cases eq : i = j
    · subst j; simp [Scope.remaining,hit,plus,delta,paid,plusNone]
    · simp [Scope.remaining,hit,plus,delta,eq,YutaUsage.Rig.za]

theorem partitionOfBudget (budget : Yuta.Typing.Budget S.frame u) :
    u = plus ((S.consume t).elim Yuta.Metatheory.zero delta) (S.remaining t u) := by
  cases h : S.consume t with
  | some i => exact (residualOfBudget budget h _).mpr rfl
  | none => funext j; simp [Scope.remaining,h,plus,Yuta.Metatheory.zero,YutaUsage.Rig.za]
theorem residual_iff (r : TermOK D S t a u) {i} (hit : S.consume t = some i) (v : Uses) :
    u = plus (delta i) v ↔ v = (S.remaining t u) :=
  residualOfBudget r.budget hit v

theorem partition (r : TermOK D S t a u) :
    u = plus ((S.consume t).elim Yuta.Metatheory.zero delta) (S.remaining t u) :=
  partitionOfBudget r.budget

end TermOK
end Yuta.Admission

namespace Yuta.Admission.Issued
open Yuta.Term Yuta.Metatheory Surface.Machine
variable {α : Type} {D : Fams} {S : Scope} {t : Expr}

/-- Requested separately from code; never build or scan an instruction list
to select an operand. The selector is local and has no recursive calls. -/
@[inline] def consume (_r : Issued D S t α) := S.consume t

theorem consumption (r : Issued D S t) {i} (hit : r.consume = some i) :
    (r.output.code (S.names.map (·.live))).takes i ∧ Last r.cost.den i ∧
      ∃ rest, r.cost.den = plus (delta i) rest ∧ (rest i).get 1 = .none :=
  (r.output.emits _).useSplit r.admit r.budget hit
    (by simp [(Scope.consume_iff.mp hit).2,YutaUsage.Mode.live])

/-- Demand left after this rule's direct operand. On a transfer or reusable
read the entire demand remains. There is no second sparse vector. -/
def remaining (r : Issued D S t α) : Uses :=
  S.remaining t r.cost.den

theorem remainingConsumed (r : Issued D S t α) {i} (hit : r.consume = some i) :
    r.remaining i = 0 := ite_eq_left hit

/-- Even though addition is not cancellative at 'many', subtracting this
particular operand has a unique answer, including the erased channel. -/
theorem residual_iff (r : Issued D S t α) {i} (hit : r.consume = some i) (v : Uses) :
    r.cost.den = plus (delta i) v ↔ v = r.remaining :=
  TermOK.residualOfBudget (t := t) r.budget hit v

theorem partition (r : Issued D S t α) :
    r.cost.den = plus (r.consume.elim Yuta.Metatheory.zero delta) r.remaining :=
  TermOK.partitionOfBudget (t := t) r.budget

/-- Completeness as well as soundness for direct slot eliminations. -/
theorem consume_iff (r : Issued D S t) {i} :
    r.consume = some i ↔
    (r.output.code (S.names.map (·.live))).takes i ∧ S.names[i]? = some (.pass .linear) :=
  ⟨fun hit => ⟨(r.consumption hit).1,(Scope.consume_iff.mp hit).2⟩,
   fun ⟨h,m⟩ => Scope.consume_iff.mpr ⟨(r.output.emits _).subject_of_takes h,m⟩⟩

/-- Checking alone, cached or not, must pay the same total. -/
theorem bill (r : Issued D S t α) (w : Walk D S t) :
    w.bill true = some (plus (r.consume.elim Yuta.Metatheory.zero delta) r.remaining) :=
  r.partition ▸ w.bill_iff.mpr ⟨⟨_,r.typed⟩,r.admit⟩

/-- Both observations of the same checked term. The second component
selects a logical slot, not a physical address to free. -/
@[inline] def instructions (r : Issued D S t) :=
  (r.output.code (S.names.map (·.live)),r.consume)

theorem instructions_ok (r : Issued D S t) :
    Emits D.sig S (S.names.map (·.live)) t r.instructions.1 ∧
    ∀ i, r.instructions.2 = some i ↔
      r.instructions.1.takes i ∧ S.names[i]? = some (.pass .linear) :=
  ⟨r.output.emits _,fun _ => r.consume_iff⟩

#print axioms residual_iff
#print axioms instructions_ok

#print axioms bill
#print axioms consume_iff
#print axioms partition
#print axioms consumption
end Yuta.Admission.Issued

namespace Yuta.Admission
open Yuta.Term Yuta.Metatheory

/-! Cut the same bill at successive returns. The masks refer to positions
in the local context. A retained position keeps its *whole* grade, including
the erased channel. No subtraction or cancellation at 'many'. -/
namespace Bridge
abbrev Mask := Nat → Bool
def support (u : Uses) : Mask := fun i => (u i).get 1 != 0
def select (u : Uses) (p : Mask) : Uses := fun i => if p i then u i else 0

theorem cut (u : Uses) (p : Mask) (h : ∀ i, p i → support u i) :
    u = plus (select u p) (select u (fun i => !p i)) ∧ support (select u p) = p := by
  constructor
  · funext i
    cases e : p i <;> simp [select,plus,e,YutaUsage.Rig.za,plusNone]
  · funext i
    cases e : p i
    · simp [support,select,e]; rfl
    · simpa only [support,select,e,ite_true] using h i e

/-- Successively restrict to reads, to the intermediate return and to the
final return. The cumulative supports also determine every alias-route test. -/
def Splits (u : Uses) : Prop :=
  ∀ result later reads : Mask,
    (∀ i, result i → later i) → (∀ i, later i → reads i) →
    (∀ i, reads i → support u i) →
    ∃ k next now ghost : Uses,
      u = plus (plus (plus k next) now) ghost ∧
      support k = result ∧ support (plus k next) = later ∧
      support (plus (plus k next) now) = reads

theorem split (u : Uses) : Splits u := by
  intro result later reads kept used paid
  obtain ⟨a,ha⟩ := cut u reads paid
  obtain ⟨b,hb⟩ := cut (select u reads) later (ha.symm ▸ used)
  obtain ⟨c,hc⟩ := cut (select (select u reads) later) result (hb.symm ▸ kept)
  exact ⟨_,_,_,_,a.trans (congrArg (fun x => plus x _) (b.trans
    (congrArg (fun x => plus x _) c))),hc,c ▸ hb,by rw [← c,← b,ha]⟩
end Bridge

namespace Issued
variable {α : Type} {D : Fams} {S : Scope} {t : Expr}

theorem fine (r : Issued D S t α) : Fine D S t :=
  ⟨⟨_,r.typed⟩,true,_,r.admit⟩

/-- Compose the existing fineApp, fineLam, fineSplit, fineElim, etc. to
focus on an arbitrary premise. No walk, emitted code or global budget for
that premise is required. The local bill is not the weighted parent bill. -/
theorem bridgeAt (r : Issued D S t α) {R : Scope} {x : Expr}
    (focus : Fine D S t → Fine D R x) :
    ∃ live u, Admit D R live x u ∧
      (∀ w : Walk D R x, w.bill live = some u) ∧ Bridge.Splits u := by
  obtain ⟨typed,live,u,h⟩ := focus r.fine
  exact ⟨live,u,h,fun w => w.bill_iff.mpr ⟨typed,h⟩,Bridge.split u⟩

#print axioms bridgeAt
end Issued
end Yuta.Admission

/-! Duplication of a value and repeated demand on a captured name.
Channel 0 counts logical uses, channel 1 the uses retained at runtime. -/
namespace Yuta.Admission
open Yuta.Term Yuta.Metatheory YutaUsage

/-- Repetition at runtime also counts as logical repetition. -/
theorem runtimeMany {d : D} (h : d.get 1 = .many) : d.get 0 = .many := by
  have le := d.ordered 0 1 (by decide)
  rw [h] at le
  revert le
  cases d.get 0 <;> decide

/-- Asks requires Copyable for every allowed repeated demand, in either
channel. Test the maximum demand for the reverse direction. -/
theorem Asks.iff_channels {s : Yuta.Typing.Sig} {g : Ctx} {b : Binder} :
    Asks s g b ↔ ∀ d, Fits b.mode d → ∀ c, d.get c = .many → Copyable s (marks g) b.ty := by
  have modes : (b.mode == .pass .reuse || b.mode == .pass .ghostReuse) = true ↔
      b.mode.weight.get 0 = .many := by
    cases b.mode with
    | pass k => cases k <;> decide
    | _ => decide
  constructor
  · intro ask d fit c many
    have logical : d.get 0 = .many := by
      match c with
      | 0 => exact many
      | 1 => exact runtimeMany many
    apply ask
    apply modes.mpr
    have le := (fit 0).2
    rw [logical] at le
    revert le
    cases b.mode.weight.get 0 <;> decide
  · exact fun h on => h b.mode.weight (fun c => ⟨bounds _ c, Nat.le_refl _⟩) 0 (modes.mp on)

end Yuta.Admission

namespace Yuta.Typing
open Yuta.Term Yuta.Metatheory YutaUsage

/-- A reusable computation may demand a name only in channels where that
name can be used repeatedly. The original condition on logical uses and
Fits already enforces the runtime condition, including erased captures. -/
theorem Reusable.iff_channels {frame : Ctx} {u : Uses} :
    Reusable frame u ↔ ∀ i b, frame[i]? = some b → ∀ c,
      (u i).get c ≠ 0 → b.mode.weight.get c = .many := by
  constructor
  · intro h i b atSlot c used
    obtain ⟨many,fit⟩ := h i b atSlot fun z => used (by rw [noPaid z]; rfl)
    match c with
    | 0 => exact many
    | 1 =>
      have nz : b.mode.weight.get 1 ≠ 0 := fun z => used ((fitsMany many).mp fit z)
      revert many nz
      cases b.mode with
      | pass k => cases k <;> decide
      | _ => decide
  · intro h i b atSlot used
    have many := h i b atSlot 0 used
    refine ⟨many,(fitsMany many).mpr fun zero => ?_⟩
    apply Decidable.byContradiction
    intro nz
    have := h i b atSlot 1 nz
    rw [zero] at this
    contradiction

end Yuta.Typing

namespace Yuta.Admission
open Yuta.Term Yuta.Metatheory

/-- At a reusable lambda the binder's own demand justifies the type
condition, while capture and the outer budget justify each repeated read.
No reconstruction of the lambda body or emitted closure is needed. -/
theorem Issued.copyChannels {D : Fams} {S : Scope} {b a e} {α : Type}
    (r : Issued D S (.lam .many b a e) α) :
    (∃ v, Admit D (S.bind ⟨b,S.at_ a⟩) true e v ∧ r.cost.den = tail v ∧
      ∀ c, (v 0).get c = .many → Copyable D.sig (marks S.ctx) (S.at_ a)) ∧
    (∀ i x, S.frame[i]? = some x → ∀ c,
      (r.cost.den i).get c ≠ 0 → x.mode.weight.get c = .many) := by
  have budget := r.budget
  generalize hu : r.cost.den = u at budget ⊢
  have ad := r.admit
  rw [hu] at ad
  cases ad with
  | useLam ask _ body check =>
    obtain ⟨fit,cap⟩ := check rfl
    refine ⟨⟨_,body,rfl,Asks.iff_channels.mp ask _ fit⟩,Yuta.Typing.Reusable.iff_channels.mp ?_⟩
    exact fun i x h nz => ⟨(cap rfl i x h).resolve_right nz,budget i x h⟩

end Yuta.Admission
