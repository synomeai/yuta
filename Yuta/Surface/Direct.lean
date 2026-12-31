import Yuta.Surface.ShortCircuitSound
import Yuta.Kernel.Consumption

/-! The slot machine interprets the written premises of the checker.
Emission and execution are justified by the same typing premises. -/
namespace Surface.Machine.Direct
open Yuta.Term Yuta.Metatheory Yuta.Admission
variable {D : Fams} {S : Scope} {d : Yuta.Typing.Sig}

/-- Both entry points buy the same typed, budgeted output. -/
def issue (ok : Yuta.Typing.Ready D.sig) (k : Known D S) (t : Expr) : E (Issued D S t) :=
  (WalkWith.walkBoth ok k t).resolve true (Yuta.Typing.Budget S.frame)
    (fun s => budgetR S.frame s.den) "usage exceeds budget" id

/-- The same executable judgment for any scope, expected type and target.
The type here is already placed, as in Yuta.Typing.Types. -/
theorem issue_generated_iff (ok : Yuta.Typing.Ready D.sig) (k : Known D S) {t a u}
    (l : List Bool) {z : Emission.Target} (o : Emission.Ops z.Out) (f : z.Out) :
    (∃ q, issue ok k t = .ok q ∧ Join q.ty a ∧ q.cost.den = u ∧ q.output.build l .same o = f) ↔
    Yuta.Typing.Types D.sig S.ctx (S.at_ t) a ∧ Admit D S true t u ∧ Yuta.Typing.Budget S.frame u ∧
      Generates o D.sig S l t f :=
  (WalkWith.walkBoth ok k t).realizes true (Yuta.Typing.Budget S.frame)
    (fun s => budgetR S.frame s.den) _ a u l o f

/-- A live bill is enough to issue the executable whenever the ambient
frame pays for it. The walk can come from a cache. -/
theorem issue_iff_bill (ok : Yuta.Typing.Ready D.sig) (k : Known D S) {t u}
    (w : Walk D S t) :
    (w.bill true = some u ∧ Yuta.Typing.Budget S.frame u) ↔
      ∃ q, issue ok k t = .ok q ∧ q.cost.den = u := by
  constructor
  · rintro ⟨paid,cap⟩
    obtain ⟨⟨a,ty⟩,ad⟩ := w.bill_iff.mp paid
    obtain ⟨q,hit,_,eq⟩ := ((WalkWith.walkBoth ok k t).resolve_iff true (Yuta.Typing.Budget S.frame)
      (fun s => budgetR S.frame s.den) "usage exceeds budget" a u).mpr ⟨ty,ad,cap⟩
    exact ⟨q,hit,eq⟩
  · rintro ⟨q,_,rfl⟩
    exact ⟨w.bill_iff.mpr ⟨⟨_,q.typed⟩,q.admit⟩,q.budget⟩

/-- A written judgment suffices for every target, with the same issued
value. No code or separate generation derivation is supplied by the caller. -/
theorem issue_iff_term (ok : Yuta.Typing.Ready D.sig) (k : Known D S) {t a u} :
    (∃ q, issue ok k t = .ok q ∧ Join q.ty (S.at_ a) ∧ q.cost.den = u ∧
      ∀ (l : List Bool) {z : Emission.Target} (o : Emission.Ops z.Out) (f : z.Out),
        Generates o D.sig S l t f ↔ q.output.build l .same o = f) ↔
    TermOK D S t a u := by
  unfold issue
  apply WalkWith.Checked.projects

theorem issue_complete (ok : Yuta.Typing.Ready D.sig) (k : Known D S) {t a u}
    (h : TermOK D S t a u) : ∃ r, issue ok k t = .ok r := by
  obtain ⟨q,hit,_⟩ := (issue_iff_term ok k).mpr h
  exact ⟨q,hit⟩

#print axioms issue_iff_bill

/-- Only the annotation remains. No second walk or budget computation. -/
def checked (ok : Yuta.Typing.Ready D.sig) (k : Known D S) (t a : Expr) :
    Option (Issued D S t) :=
  match issue ok k t with
  | .error _ => none
  | .ok r =>
    match termFrom ok k t a (fun ty =>
        Yuta.Decision.Total.both (Yuta.Typing.against ok k.formed ty (.yes r.ty r.typed r.formed))
          fun _ => .isTrue ⟨_,r.admit,r.budget⟩) with
    | .isTrue _ => some r
    | .isFalse _ => none

theorem checked_iff (ok : Yuta.Typing.Ready D.sig) (k : Known D S) (t a : Expr) :
    (checked ok k t a).isSome = true ↔ CheckedTerm D S t a := by
  unfold checked
  split
  · rename_i err
    exact ⟨nofun,fun ⟨_,_,_,h⟩ => by
      obtain ⟨_,eq⟩ := issue_complete ok k h
      rw [eq] at err; contradiction⟩
  · split <;> simp_all <;> assumption

/-- Existence and commutation for the actual emitting checker. A newly
introduced linear obligation can invalidate an otherwise reusable term. -/
theorem checked_transport_iff {r : Ren} {S' : Scope} {t a} {old : Issued D S t}
    (ok : Yuta.Typing.Ready D.sig) (k : Known D S) (k' : Known D S') (ext : Extends D r S S')
    (hit : checked ok k t a = some old) :
    (∃ new, checked ok k' (run r.sub t) (run r.sub a) = some new ∧
      Issued.Transports r old new) ↔
    ∀ i m, r.back i = none → S'.names[i]? = some m → YutaUsage.Fits m 0 := by
  have before := (checked_iff ok k t a).mp (by rw [hit]; rfl)
  rw [← ext.checked_iff ok k' before,← checked_iff ok k',Option.isSome_iff_exists]
  exact ⟨fun ⟨new,e,_⟩ => ⟨new,e⟩,fun ⟨new,e⟩ => ⟨new,e,ext.commutes ok k' old new⟩⟩

#print axioms checked_transport_iff

/-- Recover the entire source expression, including annotations under
binders. A missing preimage is harmless only if the round trip succeeds. -/
def lowerNames (ρ : Ren) (t : Expr) :=
  Yuta.Metatheory.run (fun j => .var ((ρ.back j).getD 0)) t

structure Rebased (D : Fams) (P : Scope) (ρ : Ren) (t : Expr) where
  body : Expr
  restores : Yuta.Metatheory.run ρ.sub body = t
  issued : Issued D P body

def rebase (ok : Yuta.Typing.Ready D.sig) {P : Scope} (outer : Known D P)
    (ρ : Ren) (t : Expr) : Option (Rebased D P ρ t) :=
  let x := lowerNames ρ t
  if eq : Yuta.Metatheory.run ρ.sub x == t then
    match issue ok outer x with
    | .ok r => some ⟨x,eq_of_beq eq,r⟩
    | .error _ => none
  else none

-- A successful move preserves the expanded term, its type up to
-- conversion, and the entire linear bill, including its erased channel.
theorem Rebased.preserves {P : Scope} {ρ : Ren} {t : Expr}
    (r : Rebased D P ρ t) (original : Issued D S t)
    (ok : Yuta.Typing.Ready D.sig) (known : Known D S) (ext : Extends D ρ P S) :
    ∃ σ, S.at_ t = Yuta.Metatheory.run σ (P.at_ r.body) ∧
      Join original.ty (Yuta.Metatheory.run σ r.issued.ty) ∧
      original.cost.den = ρ.pull r.issued.cost.den := by
  rcases r with ⟨body,rfl,issued⟩
  obtain ⟨⟨σ,eq,j⟩,u,_⟩ := ext.commutes ok known issued original
  exact ⟨σ,eq body,j,u⟩

-- Expand the gaps of the already checked runtime channel. An erased
-- occurrence alone never demands the corresponding module value.
def demand : Sparse → List Bool
  | .none => []
  | .some gap d rest => List.replicate gap false ++ ((d.get 1 != 0) :: demand rest)

theorem demand_iff (s : Sparse) (i : Nat) :
    (demand s).getD i false = true ↔ used s.den i := by
  induction s generalizing i with
  | none => simp [demand,used,Sparse.den]; rfl
  | some g d s ih =>
    simp only [demand,used,Sparse.den,List.getD_eq_getElem?_getD,List.getElem?_append,
      List.length_replicate]
    by_cases lt : i < g
    · simp [lt]; rfl
    by_cases eq : i = g
    · subst i; simp
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show g+1 ≤ i by omega)
    rw [show g+1+j-g = j+1 by omega,show g+1+j-(g+1) = j by omega]
    simpa [lt,eq,used] using ih j

/-- Fold only checked entries. The proof of alignment is erased. -/
def foldEntries {M : Type → Type} [Monad M] {α : Type} (base : α) (skip : α → α)
    (step : α → Item → EntryCode → M α) :
    (is : List Item) → (cs : List EntryCode) → Stored D is cs → List Bool → M α
  | [],[],_,_ => pure base
  | i::is,c::cs,h,r => do
    let go := foldEntries base skip step is cs (by cases h; assumption)
    if r.headD false && i.mode.live then
      let g ← go (either (demand c.cost) r.tail)
      step g i c
    else return skip (← go r.tail)
  | [],_::_,h,_ | _::_,[],h,_ => nomatch h

/-- The demand and environment rules are independent of the representation
of a function body. Only demanded entries force their saved fragment. -/
@[inline] def loadEntries {B : Type} (D : Fams)
    (ev : List (WithBody B) → Emission.Fragment → E (WithBody B)) :=
  foldEntries (D := D) (M := E) [] (.absent :: ·) fun g _ c => do
    return (← ev g c.fragment)::g

@[inline] def environment {B : Type} (m : Yuta.Admission.Module D) (r : List Bool)
    (ev : List (WithBody B) → Emission.Fragment → E (WithBody B)) :=
  if true ∈ r then loadEntries D ev m.items m.entries m.stored r else .ok []

@[inline] def interpret (n : Nat) (g : List Value) (f : Emission.Fragment) :=
  ShortCircuit.evalAt n g f.code

def evalProgram (m : Yuta.Admission.Module D) (roots : List Bool) (program : Code) (n : Nat) : E Value := do
  let g ← environment m roots (interpret n)
  ShortCircuit.evalAt n g program

def run (_ok : Yuta.Typing.Ready D.sig) (m : Yuta.Admission.Module D) (_h : Whole m.items)
    (n : Nat) {t : Expr} (c : Issued D m.scope t) : E Value :=
  evalProgram m (demand c.cost) c.instructions.1 n

end Surface.Machine.Direct

namespace Surface.Machine
open Yuta.Term Yuta.Metatheory Yuta.Observation Yuta.Admission Direct

/-- What ends at some depth ends the same at any depth that gives an answer. -/
theorem Runs.answer {r : Nat → E α} {P : α → Prop} (h : Runs r P) (same : ∀ n m, Agree (r n) (r m)) {n v} (e : r n = .ok v) : P v := by
  obtain ⟨w,p,k,l⟩ := h
  exact same n k v w e (l k (Nat.le_refl _)) ▸ p

/-- Eventual success and agreement even at smaller depths. -/
structure Executes (r : Nat → E α) (P : α → Prop) : Prop where
  runs : Runs r P
  agree : ∀ n m, Agree (r n) (r m)

namespace Executes
variable {α β : Type} {P : α → Prop} {Q : β → Prop} {r : Nat → E α}

theorem of {v : α} (h : P v) : Executes (fun _ => .ok v) P :=
  ⟨.of h,fun _ _ => .refl⟩

theorem answer (h : Executes r P) {n v} (hit : r n = .ok v) : P v :=
  h.runs.answer h.agree hit

theorem bind {f : Nat → α → E β} (h : Executes r P)
    (k : ∀ v, P v → Executes (fun n => f n v) Q) : Executes (fun n => r n >>= f n) Q := by
  refine ⟨h.runs.bind fun v p => (k v p).runs,?_⟩
  intro n m x y a b
  obtain ⟨v,hv,hx⟩ := bindOK.mp a
  obtain ⟨w,hw,hy⟩ := bindOK.mp b
  cases h.agree n m v w hv hw
  exact (k v (h.answer hv)).agree n m x y hx hy

/-- Simulation transfers both eventual success and uniqueness of earlier answers. -/
theorem ofSim {s : Nat → E α} (h : Runs r P)
    (sim : ∀ n m, ShortCircuit.Sim (n ≤ m) (r n) (s m)) : Executes s P := by
  obtain ⟨v,p,n,h⟩ := h
  have hit := h n (Nat.le_refl _)
  refine ⟨⟨v,p,n,fun m le => (sim n m).keeps le v hit⟩,?_⟩
  have unique : ∀ m w, s m = .ok w → w = v := by
    intro m w e
    rcases sim n m v hit with ok | ⟨_,_,err⟩
    · exact Except.ok.inj (e.symm.trans ok)
    · rw [e] at err; contradiction
  exact fun i j x y a b => (unique i x a).trans (unique j y b).symm

theorem eval {g c} {P : Value → Prop} (h : Runs (fun n => evalAt n g c) P) :
    Executes (fun n => ShortCircuit.evalAt n g c) P :=
  ofSim h fun n m => (ShortCircuit.simulate n m).1 g c
end Executes

variable {D : Fams}

namespace Direct
-- Used only in the proof of bill uniqueness.
noncomputable def knownOfBuilt (T : Yuta.Admission.Table D) :
    (is : List Item) → Built D is → Known D (Yuta.Admission.scope is)
  | [],_ => .empty
  | i::is,h =>
    let next := (knownOfBuilt T is (by cases h; assumption)).add T.ready i (by cases h; assumption)
    (next.eq ▸ next.known : Known D ((Yuta.Admission.scope is).add i))

private theorem entriesRun (T : Yuta.Admission.Table D) (is : List Item) (r : List Bool)
    (h : Built D is) (whole : Whole is) {cs} (saved : Stored D is cs) :
    Executes (fun n => loadEntries D (interpret n) is cs saved r) (Loaded D is r) := by
  unfold loadEntries
  induction saved generalizing r with
  | nil => exact .of ⟨rfl,by simp,by simp⟩
  | @cons is cs it code tail cert ih =>
    simp only [foldEntries]
    obtain ⟨t,e⟩ := Option.isSome_iff_exists.mp (whole it (List.mem_cons_self ..))
    have w : Whole is := fun _ m => whole _ (List.mem_cons_of_mem _ m)
    obtain ⟨ad,gen,_⟩ := cert t e
    rw [namesOf,List.map_map] at gen
    have sc : (Yuta.Admission.scope (it::is)).sub = Yuta.Metatheory.Sub.put (Yuta.Admission.scope is).sub ((Yuta.Admission.scope is).at_ t) := by
      simp only [Yuta.Admission.scope,Scope.add,e,Scope.put]
    cases h with
    | cons h ok =>
    by_cases c : (r.headD false && it.mode.live) = true
    · simp only [c,ite_true]
      obtain ⟨c0,c1⟩ := Bool.and_eq_true _ _ |>.mp c
      refine (ih _ h w).bind fun g l => ?_
      have ty := (ok.body t e).1
      have cap := cert.reusable ok e (walk T.ready (knownOfBuilt T is h) t) (live_consumes c1)
      rw [live_consumes c1] at ad
      refine (Executes.eval (evalRunsOn (R := reference) T h w (.inl l) ty ad (fun i m => by rw [eitherAt,(demand_iff _ _).mpr m.1]; rfl) (fun i b e m => ?_) gen)).bind fun v hv => .of ⟨by simp [l.size],?_,?_⟩
      · have many := Yuta.Typing.Reusable.iff_channels.mp cap i ⟨b,.univ 0⟩
          (by simp only [Scope.frame,namesOf,List.getElem?_map,e,Option.map_some]) 1 m
        change b.weight.get 1 = .many at many
        exact liveWeight.mpr (show b.weight.get 1 ≠ 0 from fun z => by rw [z] at many; contradiction)
      · intro i v' e'
        rw [sc]
        cases i with
        | zero => cases e'; exact hv.loose
        | succ i => exact l.loose i v' (by simpa using e')
      · intro i it' v' a b c e'
        rw [sc]
        cases i with
        | zero => cases e'; exact hv
        | succ i => exact l.full i it' v' (by simpa using a) b (by rw [eitherAt,tailAt,c,Bool.or_true]) (by simpa using e')
    · simp only [c,Bool.false_eq_true,ite_false]
      refine (ih _ h w).bind fun g l => .of ⟨by simp [l.size],?_,?_⟩
      · intro i v' e'
        rw [sc]
        cases i with
        | zero => cases e'; exact .absent
        | succ i => exact l.loose i v' (by simpa using e')
      · intro i it' v' a b k e'
        rw [sc]
        cases i with
        | zero => cases a; rw [headAt,k,b] at c; exact (c rfl).elim
        | succ i => exact l.full i it' v' (by simpa using a) b (by rwa [tailAt]) (by simpa using e')

private theorem environmentRuns (T : Yuta.Admission.Table D) (m : Yuta.Admission.Module D)
    (whole : Whole m.items) (r : List Bool) :
    Executes (fun n => environment m r (interpret n)) (fun g => Loaded D m.items r g ∨ (g = [] ∧ true ∉ r)) := by
  unfold environment
  by_cases used : true ∈ r
  · simp only [used,ite_true]
    have h := entriesRun T _ r m.built whole m.stored
    exact ⟨h.runs.mono fun _ l => .inl l,h.agree⟩
  · simp only [used,ite_false]
    exact .of (.inr ⟨rfl,id⟩)

/-- The sparse budget supplies the live-slot premises for every execution
satisfying the computation laws, including a stored projection. -/
theorem issuedRuns {Body : Type} {R : Execution Body} (T : Yuta.Admission.Table D) (m : Yuta.Admission.Module D)
    (whole : Whole m.items) {t α} (c : Issued D m.scope t α) {g f}
    (l : LoadedFor R D m.items (demand c.cost) g ∨ (g = [] ∧ true ∉ demand c.cost))
    (gen : Generates R.ops D.sig m.scope (m.scope.names.map (·.live)) t f) :
    Runs (fun n => R.eval n g f) (HoldsFor R D true · (m.scope.at_ t)) := by
  obtain ⟨is,S,rfl,h,k,cs,saved⟩ := m
  rw [namesOf,List.map_map] at gen
  exact evalRunsOn (R := R) T h whole l c.typed c.admit (fun _ m => (demand_iff _ _).mpr m.1) (fun i b e m =>
    fitsLive (u := fun _ => c.cost.den i) (c.budget i ⟨b,.univ 0⟩
      (by simp only [Scope.frame,namesOf,List.getElem?_map,e,Option.map_some])) m) gen

theorem execute (T : Yuta.Admission.Table D) (m : Yuta.Admission.Module D) (whole : Whole m.items)
    {t} (c : Issued D m.scope t) :
    Executes (fun n => run T.ready m whole n c) (Holds D true · (m.scope.at_ t)) := by
  refine (environmentRuns T m whole (demand c.cost)).bind fun g l => ?_
  exact Executes.eval (issuedRuns T m whole c l (c.output.emits _))

/-- One issued derivation determines both evaluations, including preservation
at its inferred type, which need not itself be a written annotation. -/
theorem preservation {Body : Type} {R : Execution Body} (T : Yuta.Admission.Table D) {is} (built : Built D is)
    {t α} (c : Issued D (Yuta.Admission.scope is) t α) {run : Nat → E (WithBody Body)}
    (ran : Runs run (HoldsFor R D true · ((Yuta.Admission.scope is).at_ t))) :
    let x := (Yuta.Admission.scope is).at_ t
    ∃ v w, HoldsFor R D true v x ∧ Star x w ∧ Compute.settled w = true ∧
      (∀ l b, viewAt (families D.sig) l v = .ok b ↔ payload (families D.sig) l w = .ok b) ∧
      Yuta.Typing.Types D.sig (Yuta.Admission.scope is).ctx w c.ty ∧ Yuta.Admission.Shown D (Yuta.Admission.scope is).ctx w ∧
      (∃ u, Yuta.Typing.Spends (Yuta.Typing.flat D.sig) (Yuta.Admission.scope is).ctx w u ∧
        Yuta.Typing.Budget (Yuta.Typing.frame D.sig (Yuta.Admission.scope is).ctx) u) ∧
      ∃ n, ∀ k ≥ n, run k = .ok v ∧ computeAt k x = .ok w := by
  obtain ⟨v,w,h,p,s,view,_,a,done⟩ := Runs.projections ran
    (Yuta.Typing.rawSN T.ready (built.stands T).formed c.typed)
  refine ⟨v,w,h,p,s,view,?_⟩
  obtain ⟨typed,shown,budget⟩ := built.safeAt T c.typed c.admit c.budget p
  obtain ⟨i,ev⟩ := a
  obtain ⟨j,nf⟩ := done
  exact ⟨typed,shown,budget,max i j,fun k le => ⟨ev k (by omega),nf k (by omega)⟩⟩

theorem projections (T : Yuta.Admission.Table D) (m : Yuta.Admission.Module D) (whole : Whole m.items)
    {t} (c : Issued D m.scope t) :
    let x := m.scope.at_ t
    ∃ v w, Holds D true v x ∧ Star x w ∧ Compute.settled w = true ∧
      (∀ l b, viewAt (families D.sig) l v = .ok b ↔ payload (families D.sig) l w = .ok b) ∧
      Yuta.Typing.Types D.sig m.scope.ctx w c.ty ∧ Yuta.Admission.Shown D m.scope.ctx w ∧
      (∃ u, Yuta.Typing.Spends (Yuta.Typing.flat D.sig) m.scope.ctx w u ∧
        Yuta.Typing.Budget (Yuta.Typing.frame D.sig m.scope.ctx) u) ∧
      ∃ n, ∀ k ≥ n, run T.ready m whole k c = .ok v ∧ computeAt k x = .ok w :=
  by
    have ran := (execute T m whole c).runs
    obtain ⟨is,S,rfl,built,_⟩ := m
    exact preservation (R := reference) T built c ran

#print axioms projections

end Direct
end Surface.Machine

namespace Surface.Kernel
open Yuta.Term Yuta.Admission Machine.Direct

/-- Retain the written entry to avoid translating the call a second time. -/
structure Call (d : Kernel) (t : Expr) where
  body : Expr
  eq : body = d.entry t
  issued : Issued d.fams d.module.scope body
  roots : List Bool
  paid : roots = demand issued.cost

open Yuta.Metatheory in
theorem Call.sn {d : Kernel} {t} (c : d.Call t) :
    SN (d.module.scope.at_ (d.entry t)) := by
  rw [← c.eq]
  exact _root_.Yuta.Typing.rawSN d.log.tabled.table.2.ready d.module.known.formed c.issued.typed

def Call.fragment {d : Kernel} {t} (c : d.Call t) :=
  c.issued.output.emit (d.module.scope.names.map (·.live))

/-- Reify instructions only on explicit request. -/
def Call.program {d : Kernel} {t} (c : d.Call t) := c.fragment.code

/-- Shared by the surface boundary and typed host calls. The expected
type is already translated, so the host can also use it for evaluation. -/
def prepareCall (d : Kernel) (t a : Expr) : Option (Call d t) := do
  let x := d.entry t
  let out ← checked d.log.tabled.table.2.ready d.module.known x a
  return ⟨x,rfl,out,demand out.cost,rfl⟩

theorem prepareCall_iff (d : Kernel) (t a : Expr) :
    (d.prepareCall t a).isSome = true ↔ CheckedTerm d.fams d.module.scope (d.entry t) a := by
  rw [← checked_iff d.log.tabled.table.2.ready d.module.known]
  simp only [prepareCall]
  cases checked d.log.tabled.table.2.ready d.module.known (d.entry t) a <;> rfl

def compileCall (d : Kernel) (t ty : Expr) : Option (Call d t) := do
  guard (fixedAt 0 t && fixedAt 0 ty)
  d.prepareCall t (d.entry ty)

theorem compileCall_iff (d : Kernel) (t ty : Expr) :
    (d.compileCall t ty).isSome = true ↔ d.accepts t ty = true := by
  rw [accepts_iff]
  cases h : fixedAt 0 t && fixedAt 0 ty <;> simp [compileCall,guard,h,prepareCall_iff]

def executeAt (d : Kernel) (_whole : Whole d.module.items) {t : Expr} (c : Call d t) :=
  evalProgram d.module c.roots c.program

def executeCall (d : Kernel) (whole : Whole d.module.items) {t : Expr} (c : Call d t) :=
  d.executeAt whole c limit

theorem execute (d : Kernel) (whole : Whole d.module.items) {t} (c : Call d t) :
    Machine.Executes (d.executeAt whole c) (Machine.Holds d.fams true · (d.module.scope.at_ (d.entry t))) := by
  obtain ⟨x,rfl',out,_,rfl⟩ := c
  subst x
  exact Machine.Direct.execute d.log.tabled.table.2 d.module whole out

theorem acceptedTerm (d : Kernel) {t ty} (ok : d.accepts t ty = true) :
    ∃ u, TermOK d.fams d.module.scope (d.entry t) (d.entry ty) u :=
  ((d.accepts_iff t ty).mp ok).2.2.2

#print axioms Machine.Direct.demand_iff
#print axioms compileCall_iff
#print axioms execute
end Surface.Kernel
