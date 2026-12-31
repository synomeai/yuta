import research.Copyable.FamilyAlgebra
import research.ResourceOrigin.ResourceSemantics

/-! Which field operations are determined by the kernel?
Bills are demands on the ambient context. Slot contracts describe what the
branch receives. Neither identifies a physical allocation or its owner. -/
namespace Yuta.FamilyAlgebra
open Yuta.Term Yuta.Typing Yuta.Admission Yuta.Metatheory Yuta.ResourceAlgebra
open Yuta.ContractBasis Yuta.ResourceBalance
open YutaUsage (Grant)
open Surface (Paired)
attribute [local simp] Paired.nil_iff Paired.cons_nil Paired.cons_iff

variable {D : Fams} {S : Scope} {live : Bool} {xs : List Expr} {u : Uses}

/-- Read the field charges from ordinary walks. The zip is used only on a
checked row, where the arity is already enforced by Hands. -/
def readCharges (ok : Ready D.sig) (known : Admission.Known D S) (live : Bool)
    (ps : List (Grant × Expr)) : Option (List Uses) :=
  ps.mapM fun p => ((walk ok known p.2).bill (Demand.input live p.1)).map (times p.1.weight)

theorem readCharges_iff (ok : Ready D.sig) (known : Admission.Known D S)
    {ps : List (Grant × Expr)} {ws : List Uses}
    (typed : ∀ p ∈ ps, Has D.sig S.ctx (S.at_ p.2)) :
    readCharges ok known live ps = some ws ↔ Paired (fieldCharge D S live) ps ws := by
  induction ps generalizing ws with
  | nil => cases ws <;> simp [readCharges]
  | cons p ps ih =>
    have t := (List.forall_mem_cons.mp typed)
    have tail := fun {us} => ih (ws := us) t.2
    unfold readCharges at *
    cases ws <;> simp [List.mapM_cons,Option.bind_eq_some_iff,Option.map_eq_some_iff,
      fieldCharge,Walk.bill_iff, t.1,tail]
    exact fun _ => exists_congr fun _ => and_congr_right fun _ => eq_comm

theorem intro_unique (ok : Ready D.sig) (known : Admission.Known D S)
    {k j} (ty : Has D.sig S.ctx (S.at_ (.intro k j xs)))
    (h : Admit D S live (.intro k j xs) u) :
    ∃ f r, D.sig.find k = some f ∧ f.shape.rows[j]? = some r ∧
      let ps := ((r.fields.map (Field.binding k)).map Binder.mode).zip xs
      ∃ ws, readCharges ok known live ps = some ws ∧ u = ws.foldr plus zero ∧
        ∀ vs, Paired (fieldCharge D S live) ps vs ↔ vs = ws := by
  obtain ⟨f,r,ws,fd,tag,hs,e,_⟩ := intro_fields h S.ctx
  have typed := fineIntro (D := D) (S := S) (k := k) (n := j) (xs := xs) ⟨ty,live,u,h⟩
  have read := fun {vs} => readCharges_iff ok known (live := live) (ws := vs)
    (ps := ((r.fields.map (Field.binding k)).map Binder.mode).zip xs)
    (fun p hp => (typed p.2 (List.of_mem_zip hp).2).1)
  have found := read.mpr hs
  refine ⟨f,r,fd,tag,ws,found,e,fun vs => ?_⟩
  rw [← read,found,Option.some.injEq,eq_comm]

/-- Branch context order, newest first. Recursive descent retains the
original with keep and supplies an induction result with the initial grant. -/
def slots (x : Field) (desc : Bool) : List Grant :=
  let b := (x.binding "").mode
  if desc then [b,keep b] else [b]

def layout (fs : List Field) (bits : List Bool) : List Grant :=
  (fs.zip bits).reverse.flatMap fun p => slots p.1 p.2

theorem grow_layout {k m s fs bits t} (h : grow k m s fs bits = .ok t) :
    t.ctx.map Binder.mode = layout fs bits ++ s.ctx.map Binder.mode := by
  induction fs generalizing s bits with
  | nil => cases bits <;> simp [grow,throw] at h; cases h; rfl
  | cons x fs ih =>
    cases bits with
    | nil => simp [grow,throw] at h
    | cons b bs =>
      cases b <;> cases x <;> simp [grow,throw] at h
      all_goals rw [ih h]; simp [layout,slots,Branch.push,Branch.arg,Binder.descend,Field.binding]

theorem scope_layout {n k ps row bs m t} (h : Typing.branchScope n k ps row bs m = .ok t) :
    t.ctx.map Binder.mode = layout (row.fields.drop n) (bs.drop n) := by
  simpa using grow_layout (scopeOK h).2.2

open Yuta.GrantObservation
variable {Z : Type} (A : Tokens Z) (d : Sig)

/-- Observe every logical/live history and one well-typed replacement.
Only the general legality conditions are imposed on the candidate. -/
def agrees (b : Grant) (s : Stock) :=
  Legal s ∧ (∀ w, ResourceSemantics.test A s w ↔ YutaUsage.Fits b (Origin.measure w)) ∧
    (s.cert = 0 ↔ Gives d [] b token)

def matchesSlot (b : Grant) (s : Stock) :=
  size s ≤ 1 ∧ agrees A d b s

theorem slot_iff (b : Grant) (s : Stock) : matchesSlot A d b s ↔ s = encode b := by
  have check (c : Grant) : (encode c).cert = 0 ↔ Gives d [] c token := by
    rw [probe]
    rcases c.cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  constructor
  · rintro ⟨small,legal,h,e⟩
    obtain ⟨c,rfl⟩ := (representable s).mp ((basic s).mpr ⟨legal,small⟩)
    exact (distinguish d c b).mp ⟨fun w => by
      rw [← ResourceSemantics.result A, fitsTrace b]; exact h w,(check c).symm.trans e⟩
  · rintro rfl
    exact ⟨((basic _).mp (ContractBasis.sound b)).2,(ContractBasis.sound b).1,ResourceSemantics.kernelTest A b,check b⟩

/-- Among all legal implementations of the tests, the kernel's contract
is the unique minimum for ContractBasis.size, even for a zero grant. -/
theorem least_slot (b : Grant) :
    agrees A d b (encode b) ∧
    ∀ s, agrees A d b s → s = encode b ∨ size (encode b) < size s := by
  refine ⟨((slot_iff A d b _).mpr rfl).2,fun s h => ?_⟩
  by_cases small : size s ≤ 1
  · exact .inl ((slot_iff A d b _).mp ⟨small,h⟩)
  · exact .inr (Nat.lt_of_le_of_lt ((basic _).mp (ContractBasis.sound b)).2
      (Nat.lt_of_not_le small))

theorem list_iff (ms : List Grant) (ss : List Stock) :
    Paired (matchesSlot A d) ms ss ↔ ss = ms.map encode := by
  induction ms generalizing ss with
  | nil => cases ss <;> simp
  | cons b ms ih => cases ss <;> simp [slot_iff,ih]

def contracts (x : Field) (desc : Bool) := (slots x desc).map encode

theorem branch_unique {n k ps row bs m t} (h : Typing.branchScope n k ps row bs m = .ok t)
    (ss : List Stock) :
    Paired (matchesSlot A d) (t.ctx.map Binder.mode) ss ↔
    ss = ((row.fields.drop n).zip (bs.drop n)).reverse.flatMap
      (fun p => contracts p.1 p.2) := by
  rw [list_iff,scope_layout h]
  simp [layout,List.map_flatMap,contracts]

def totalSize (ss : List Stock) := (ss.map size).sum

private theorem least_list (ms : List Grant) :
    Paired (agrees A d) ms (ms.map encode) ∧
    ∀ ss, Paired (agrees A d) ms ss →
      ss = ms.map encode ∨ totalSize (ms.map encode) < totalSize ss := by
  induction ms with
  | nil => exact ⟨.nil,by intro ss h; cases h; exact .inl rfl⟩
  | cons b ms ih =>
    refine ⟨.cons (least_slot A d b).1 ih.1,?_⟩
    intro ss h
    cases h with
    | cons hs rest =>
      have head := (least_slot A d b).2 _ hs
      have tail := ih.2 _ rest
      simp only [List.map_cons,List.cons.injEq,totalSize,List.sum_cons] at tail ⊢
      rcases head with rfl|l <;> rcases tail with rfl|r <;> simp_all <;> omega

/-- Slotwise observations and additive size. No Basic hypothesis is
required of competitors, and the positions are not pooled. -/
theorem branch_least {n k ps row bs m t} (h : Typing.branchScope n k ps row bs m = .ok t) :
    let best := ((row.fields.drop n).zip (bs.drop n)).reverse.flatMap
      (fun p => contracts p.1 p.2)
    Paired (agrees A d) (t.ctx.map Binder.mode) best ∧
    ∀ ss, Paired (agrees A d) (t.ctx.map Binder.mode) ss →
      ss = best ∨ totalSize best < totalSize ss := by
  simpa only [scope_layout h,layout,List.map_flatMap,contracts] using
    least_list A d (t.ctx.map Binder.mode)

/-- Observe any one slot in one resource channel. A missing slot supplies
no transition. A zero-usage slot still accepts the identity transition. -/
def operation (i : Nat) (channel : Stock → Flow) (x : Field) (desc : Bool) : Step Nat :=
  fun a b => ∃ s, (contracts x desc)[i]? = some s ∧ (channel s).rel a b

def evidence (s : Stock) : Flow := ⟨s.cert,s.cert⟩

theorem operation_unique (i : Nat) (channel : Stock → Flow) (x : Field) (desc : Bool)
    (ss : List Stock) (h : Paired (matchesSlot A d) (slots x desc) ss)
    {s : Stock} (atSlot : ss[i]? = some s) (v : Flow) :
    (∀ a b, operation i channel x desc a b ↔ v.rel a b) ↔ v = channel s := by
  have e : (contracts x desc)[i]? = some s := by
    rwa [contracts,← (list_iff A d _ _).mp h]
  simp only [operation,e,Option.some.injEq,exists_eq_left']
  exact ⟨fun k => (Flow.faithful _ _ k).symm,by rintro rfl a b; rfl⟩

/-- The previous local-to-global theorem now has no field interpreter parameter.
The channel selects the observation (logical stock, live stock, or evidence). -/
theorem conserved_iff (F : Family) (n i : Nat) (channel : Stock → Flow) :
    (∀ f, Built natural (visit F n (operation i channel)) f → Preserves id f) ↔
    ∀ row ∈ F.rows, ∀ x ∈ row.fields.drop n, ∀ b, legal x b →
      ∀ s, (contracts x b)[i]? = some s → (channel s).need = (channel s).give := by
  rw [local_iff natural id (by intros; simp_all)]
  constructor
  · intro h row hr x hx b hb s hs
    exact h row hr x hx b hb _ _ ⟨s,hs,Nat.le_refl _,Nat.add_comm _ _⟩
  · rintro h row hr x hx b hb a c ⟨s,hs,_,e⟩
    rw [h row hr x hx b hb s hs] at e
    exact Nat.add_right_cancel e

theorem certificate_conserved (F : Family) (n i : Nat) :
    ∀ f, Built natural (visit F n (operation i evidence)) f → Preserves id f :=
  (conserved_iff F n i evidence).mpr (by intros; rfl)

/-- Legal alone is too weak. A loan returning two tokens per invocation
can settle at its initial stock only on an empty history. -/
theorem nonbasic :
    ∃ s, agrees A d .index s ∧ s ≠ encode .index := by
  have refund (n : Nat) : uses 2 (n+1) = ⟨1,n+2⟩ := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [uses,ih]
      simp [Flow.seq]
  have eq (n : Nat) : paid ⟨2,2⟩ n ↔ paid ⟨0,0⟩ n := by
    change _ ↔ settles (account 0) n
    rw [accountLaw]
    cases n <;> simp [paid,refund,Flow.rel,account,show uses 2 0 = ⟨0,0⟩ from rfl] <;> omega
  refine ⟨⟨⟨2,2⟩,⟨0,0⟩,0⟩,⟨by decide,fun w => ?_,by rw [probe]; decide⟩,by decide⟩
  rw [← ResourceSemantics.kernelTest A,ResourceSemantics.result,ResourceSemantics.result]
  exact and_congr (eq _) Iff.rfl


/-- A two-owner exchange is observed only through the total input/output.
We quantify over all possible ownership distributions of the frame. -/
abbrev Split := Nat × Nat
def projects (a b : Split) (f : Flow) :=
  ∀ x y, (∃ i j, exchange (owners natural) a b i j ∧
    total natural i = x ∧ total natural j = y) ↔ f.rel x y

theorem projects_iff (a b : Split) (f : Flow) :
    projects a b f ↔ a.1 + a.2 = f.need ∧ b.1 + b.2 = f.give := by
  let u : Flow := ⟨a.1+a.2,b.1+b.2⟩
  have canonical : projects a b u := by
    intro x y
    constructor
    · rintro ⟨_,_,⟨⟨p,q⟩,rfl,rfl⟩,rfl,rfl⟩
      simp [total,owners,natural,Flow.rel,u]; omega
    · intro h
      simp only [Flow.rel,u] at h
      refine ⟨_,_,⟨(x-(a.1+a.2),0),rfl,rfl⟩,?_,?_⟩ <;>
        simp [total,owners,natural] <;> omega
  constructor
  · intro h
    have e := Flow.faithful u f fun x y => (canonical x y).symm.trans (h x y)
    exact ⟨congrArg Flow.need e,congrArg Flow.give e⟩
  · rintro ⟨l,r⟩
    have e : u = f := by cases f; simp_all [u]
    rwa [← e]

/-- Even with the payer fixed, every split of the refund is different. -/
theorem refund_injective (a : Split) :
    Function.Injective (exchange (owners natural) a) := by
  intro b c e
  have h : exchange (owners natural) a b a b :=
    ⟨(0,0),by simp [owners,natural],by simp [owners,natural]⟩
  rw [e] at h
  obtain ⟨⟨p,q⟩,hp,hq⟩ := h
  simp [owners,natural,Prod.ext_iff] at hp hq ⊢
  omega

theorem fixed_payer {a : Split} {f : Flow} (h : a.1 + a.2 = f.need) :
    (∀ b c, projects a b f → projects a c f →
      exchange (owners natural) a b = exchange (owners natural) a c) ↔ f.give = 0 := by
  simp only [projects_iff,h,true_and,(refund_injective a).eq_iff]
  constructor
  · intro k
    exact congrArg Prod.fst (k (f.give,0) (0,f.give) rfl (Nat.zero_add _))
  · intro z b c l r
    apply Prod.ext <;> omega

/-- At the primary slot the live refund is ambiguous precisely for reuse.
This classifies framed exchanges only, not machine instructions. -/
theorem live_owner (x : Field) (desc : Bool) {s : Stock}
    (slot : (contracts x desc)[0]? = some s) (a : Split) (h : a.1+a.2 = s.r.need) :
    (∀ b c, projects a b s.r → projects a c s.r →
      exchange (owners natural) a b = exchange (owners natural) a c) ↔
    (x.binding "").mode ≠ .reuse := by
  rw [fixed_payer h]
  have e : encode (x.binding "").mode = s := by
    cases desc <;> simpa [contracts,slots] using slot
  rw [← e]
  generalize (x.binding "").mode = g
  rcases g.cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

-- Exercise the residual binder after recursive descent and both zero modes.
#guard contracts (.child .linear []) true == [encode .linear,encode .index]
#guard contracts (.child .reuse []) true == [encode .reuse,encode .reuse]
#guard contracts (.child .mixed []) true == [encode .mixed,encode .index]
#guard contracts (.stored ⟨.copied,.univ 0⟩) false != contracts (.stored ⟨.index,.univ 0⟩) false

#print axioms intro_unique
#print axioms scope_layout
#print axioms slot_iff
#print axioms least_slot
#print axioms branch_unique
#print axioms branch_least
#print axioms operation_unique
#print axioms conserved_iff
#print axioms certificate_conserved
#print axioms nonbasic
#print axioms projects_iff
#print axioms fixed_payer
#print axioms live_owner

end Yuta.FamilyAlgebra
