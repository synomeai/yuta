import research.FamilyElimination
import research.FamilyStates

/-! A typed application interface for whole modules. The client chooses an
argument and a result annotation. It can observe rejection, and at every
accepted prefix the existing native view at any evaluation and view depth.
Quotient operations use representatives directly, never a history table. -/
namespace Yuta.TypedExecution
open Foundation Admission Term Surface Surface.Machine
variable {d : Kernel} (whole : Whole d.module.items)

abbrev State (d : Kernel) := (t : Expr) × d.Call t
abbrev Probe := Expr × Expr

/-- The written argument and annotation go through the existing public checker. -/
def applyArg (s : State d) (p : Probe) : Option (State d) :=
  let t := Expr.app s.1 p.1
  (d.compileCall t p.2).map fun c => ⟨t,c⟩

theorem enabled (s : State d) (p : Probe) :
    let t := Expr.app s.1 p.1
    (applyArg s p).isSome = true ↔
      (fixedAt 0 t && fixedAt 0 p.2) = true ∧
      CheckedTerm d.fams d.module.scope (d.entry t) (d.entry p.2) := by
  intro t
  simp only [applyArg, Option.isSome_map, Kernel.compileCall_iff, Kernel.accepts_iff, t]

def observe (s : State d) (n l : Nat) : E Observation.View :=
  d.directAt whole s.2 n >>= viewAt d.families l

abbrev system := History.model (observe whole) applyArg
abbrev Key := Small (system whole)
abbrev key := save (system whole)

/-- One query runs the existing closure. No quantification over depths at runtime. -/
def read (k : Key whole) := (reduced (system whole)).view k

def advance := History.advance (observe whole) applyArg

theorem exactRun : Exact (system whole) (key whole) (History.model (read whole) (advance whole)) :=
  History.exactAdvance _ _

/-- Equality here is equality of the answers at *all* finite typed probes,
including failure on an intermediate application. -/
theorem key_iff (x y : State d) :
    key whole x = key whole y ↔ ∀ ps,
      History.ask (observe whole) applyArg x ps = History.ask (observe whole) applyArg y ps :=
  History.test _ _

/-- A competing implementation can choose any carrier, even a non-quotient. -/
theorem minimal {C : Type} (code : State d → C) (r : System C Probe (Nat → Nat → E Observation.View))
    (h : Exact (system whole) code r) : Information.Keeps code (key whole) :=
  fun _ _ e => lower _ h e

/-- The quotient also preserves repeated application, not just one step. -/
theorem replay (s : State d) (ps : List Probe) :
    History.ask (read whole) (advance whole) (key whole s) ps =
    History.ask (observe whole) applyArg s ps :=
  History.replay _ _ s ps

/-- A quotient answers all finite experiments iff its relation refines
the behavioural equivalence. -/
theorem decode_iff (e : Setoid (State d)) :
    Information.Factors (History.ask (observe whole) applyArg) (Quotient.mk e) ↔
    ∀ x y, e.r x y → key whole x = key whole y :=
  (Information.lift_iff e _).trans
    ⟨fun h x y r => (key_iff whole x y).mpr (congrFun (h x y r)),
     fun h x y r => funext ((key_iff whole x y).mp (h x y r))⟩

/-- Every forced distinction has a finite witness. No bound on the length
or decision procedure for finding it is claimed. -/
theorem required_iff (x y : State d) :
    Minimality.required
      (fun e : Setoid (State d) => ∃ r, Exact (system whole) (Quotient.mk e) r)
      (fun e (p : State d × State d) => Quotient.mk e p.1 ≠ Quotient.mk e p.2) (x,y) ↔
    ∃ ps, History.ask (observe whole) applyArg x ps ≠ History.ask (observe whole) applyArg y ps := by
  rw [← (Minimality.exactQuotients (system whole)).1.iff_required]
  change key whole x ≠ key whole y ↔ _
  rw [Ne, key_iff, Classical.not_forall]

variable {t a : Expr} {u : Uses}

/-- The proof rules out failure. No choice of a representative or of a
typing derivation is needed in the executable projection. -/
def start (j : TermOK d.fams d.module.scope (d.entry t) a u) : d.Call t :=
  let ok := d.log.tabled.table.2.ready
  let q := (Direct.issue ok d.module.known (d.entry t)).toOption.get (by
    obtain ⟨_, e⟩ := Direct.issue_complete ok d.module.known j
    rw [e]; rfl)
  ⟨_,rfl,q,Direct.demand q.cost,rfl⟩

theorem independent {b : Expr} {v : Uses}
    (j : TermOK d.fams d.module.scope (d.entry t) a u)
    (k : TermOK d.fams d.module.scope (d.entry t) b v) :
    start (d := d) j = start (d := d) k := rfl

/-- The same derivation gives the pre-erasure minimum and the runtime observation.
The rights belong to the source, not to the observational class. -/
theorem fromTerm
    (j : TermOK d.fams d.module.scope (d.entry t) a u) :
    let c := start (d := d) j;
      (∀ i, c.roots.getD i false = true ↔ used u i) ∧
      Minimality.Least (Minimality.supports d.fams d.module.scope true (d.entry t))
        (Minimality.holdsRight (S := d.module.scope)) (Minimality.rights d.module.scope u) ∧
      (∀ n l, read whole (key whole ⟨t,c⟩) n l =
        (d.executeAt whole c n >>= viewAt d.families l)) ∧
      (∀ n v, d.directAt whole c n = .ok v →
        ∃ w, Holds d.fams true w (d.module.scope.at_ (d.entry t)) ∧ Native.pack w = v) := by
  intro c
  let w := walk d.log.tabled.table.2.ready d.module.known (d.entry t)
  have eq := w.usage_unique
    ⟨_,j.typed⟩ (start (d := d) j).issued.admit j.admit
  exact ⟨fun i => (Direct.demand_iff c.issued.cost i).trans (by rw [show c.issued.cost.den = u from eq]),
    (Minimality.derivation w j.typed j.admit).1,
    d.direct_view whole c, fun _ _ => d.direct_holds whole c⟩

end Yuta.TypedExecution

namespace Yuta.TypedExecution.Tests
open Admission Term Surface

-- Same function diagnostic, different constructor after a successful probe.
private def probe (tag : Nat) : Option Nat := do
  let some d := (default : Kernel).push
    (.data "Bit" true false ⟨[],[⟨[],[]⟩,⟨[],[]⟩]⟩ none) | none
  if h : d.module.items.all (·.body.isSome) then
    let whole : Whole d.module.items := List.all_eq_true.mp h
    let bit := Expr.fam "Bit" []
    let f := Expr.lam .once .index bit (.intro "Bit" tag [])
    let c ← d.compileCall f (.pi .once .index bit bit)
    let k := key whole ⟨f,c⟩
    let .error "the result is a function" := read whole k 32 32 | none
    let arg := Expr.intro "Bit" 0 []
    guard (advance whole k (arg,.univ 0)).isNone
    let y ← advance whole k (arg,bit)
    let .ok (.node _ j []) := read whole y 32 32 | none
    guard (advance whole y (arg,bit)).isNone
    return j
  else none

#guard probe 0 == some 0
#guard probe 1 == some 1

#print axioms enabled
#print axioms independent
#print axioms fromTerm
#print axioms exactRun
#print axioms replay
#print axioms key_iff
#print axioms minimal
#print axioms decode_iff
#print axioms required_iff
end Yuta.TypedExecution.Tests

/-! The observable interface of a whole checked module. The client supplies
written Yuta terms, not an externally chosen transition function. Applications
consume a term according to the function's binder. Explicit elimination and
split have the same premises as the kernel. Constructor numbers index the
module's declaration rows. No source tree is exposed by a successful view. -/
namespace Yuta.DerivedObservation
open Term Admission Surface Surface.Machine Foundation FamilyStates
abbrev Entry := TypedExecution.State
variable {d : Kernel}

/-- Inference has no external type annotation. Both judgments concern the
same written entry, with placement on the typing side only. -/
def Derives (d : Kernel) (t : Expr) :=
  let S := d.module.scope
  let D := d.fams
  let x := d.entry t
  fixedAt 0 t = true ∧ ∃ a u,
    Typing.Types D.sig S.ctx (S.at_ x) a ∧
    Admit D S true x u ∧ Typing.Budget S.frame u

def infer (d : Kernel) (t : Expr) : Option (Entry d) := do
  guard (fixedAt 0 t)
  let q ← (Direct.issue d.log.tabled.table.2.ready d.module.known (d.entry t)).toOption
  return ⟨t,⟨_,rfl,q,Direct.demand q.cost,rfl⟩⟩

theorem infer_iff (d : Kernel) (t : Expr) :
    (infer d t).isSome = true ↔ Derives d t := by
  let ok := d.log.tabled.table.2.ready
  let ctx := d.module.known
  unfold Derives infer
  dsimp only
  cases fixedAt 0 t with
  | false => simp [guard]
  | true =>
    cases eq : Direct.issue ok ctx (d.entry t) with
    | ok q =>
      exact iff_of_true rfl ⟨rfl,_,_,q.typed,q.admit,q.budget⟩
    | error =>
      refine iff_of_false (by simp [guard,Except.toOption]) ?_
      rintro ⟨_,a,u,ty,use,budget⟩
      let w := walk ok ctx (d.entry t)
      obtain ⟨q,hit,_⟩ := (Direct.issue_iff_bill ok ctx (u := u) w).mp
        ⟨w.bill_iff.mpr ⟨⟨a,ty⟩,use⟩,budget⟩
      cases eq.symm.trans hit

inductive Use where
  | argument (x : Expr)
  | function (p : Expr)
  | split (motive body : Expr)
  | elim (key : String) (routes : List (List Bool)) (motive : Expr) (arms : List Expr)

def Use.atTerm (t : Expr) : Use → Expr
  | .argument x => .app t x
  | .function p => .app p t
  | .split m b => .split t m b
  | .elim k p m bs => .elim k p m bs t

def applyUse (x : Entry d) (a : Use) := infer d (a.atTerm x.1)

theorem enabled (x : Entry d) (a : Use) :
    (applyUse x a).isSome = true ↔ Derives d (a.atTerm x.1) := infer_iff ..

def rows (d : Kernel) := d.fams.sig.fams.flatMap fun decl =>
  decl.shape.rows.zipIdx.map fun (r,j) => (decl.name,j,r)

def makeRaw (d : Kernel) (index : Nat) (xs : Args Expr) : Option Expr := do
  let (k,j,r) ← (rows d)[index]?
  guard (Iota.bits r == xs.map (·.isRight))
  return .intro k j (xs.map (Sum.elim id id))

def makeTerm (d : Kernel) (index : Nat) (xs : Args (Entry d)) :=
  makeRaw d index (send (fun s => s.1) xs)

def construct (d : Kernel) (index : Nat) (xs : Args (Entry d)) :=
  (makeTerm d index xs).bind (infer d)

theorem builds (index : Nat) (xs : Args (Entry d)) :
    (construct d index xs).isSome = true ↔
    ∃ t, makeTerm d index xs = some t ∧ Derives d t := by
  unfold construct
  cases makeTerm d index xs <;> simp [infer_iff]

variable (whole : Whole d.module.items)

/-- The observations are successful public data views. Depth is
existential, so the first depth of success is not an observation. -/
def Visible (x : Entry d) (v : Observation.View) :=
  ∃ n l, TypedExecution.observe whole x n l = .ok v

theorem visible_iff (x : Entry d) (v : Observation.View) :
    Visible whole x v ↔
    ∃ n l, (d.executeAt whole x.2 n >>= viewAt d.families l) = .ok v := by
  simp only [Visible,TypedExecution.observe,d.direct_view]

theorem realized (x : Entry d) (v : Observation.View) (h : Visible whole x v) :
    ∃ w l, Holds d.fams true w (d.module.scope.at_ (d.entry x.1)) ∧
      viewAt d.families l (Native.pack w) = .ok v := by
  obtain ⟨n,l,e⟩ := h
  unfold TypedExecution.observe at e
  cases hit : d.directAt whole x.2 n with
  | error => rw [hit] at e; cases e
  | ok z =>
    obtain ⟨w,hw,rfl⟩ := d.direct_holds whole x.2 hit
    rw [hit] at e
    exact ⟨w,l,hw,e⟩

def language : Algebra (Entry d) Use (Observation.View → Prop) :=
  ⟨Visible whole,construct d,applyUse⟩
abbrev Key := FamilyStates.State (language whole)
abbrev key := encode (language whole)
abbrev machine := compile (language whole)

theorem permitted (x : Entry d) (a : Use) :
    ((machine whole).act (key whole x) a).isSome = true ↔ Derives d (a.atTerm x.1) := by
  rw [(correct (language whole)).act,Option.isSome_map]
  exact enabled x a

theorem preserved (x : Entry d) (v : Observation.View) :
    (machine whole).see (key whole x) v ↔ Visible whole x v := Iff.rfl

theorem least {C : Type} (code : Entry d → C) (t : Algebra C Use (Observation.View → Prop))
    (h : Preserves (language whole) code t) : Information.Keeps code (key whole) :=
  necessary _ h

abbrev Experiment (d : Kernel) := List (Action (Entry d) Use)
def trace (x : Entry d) := History.ask (Visible whole) (next (language whole)) x

/-- None is a rejected use. Some of the empty predicate is an accepted
term with no observable data, e.g. a function. -/
theorem distinction (x y : Entry d) :
    key whole x ≠ key whole y ↔ ∃ steps : Experiment d, trace whole x steps ≠ trace whole y steps := by
  rw [Ne,FamilyStates.history,Classical.not_forall]
  rfl

open Metatheory

/-- Pure source specification. No execution or evaluation depth appears. -/
def payloadAt (d : Kernel) (t : Expr) (v : Observation.View) :=
  ∃ w l, Star t w ∧ Compute.settled w = true ∧ Observation.payload d.families l w = .ok v

def Data (d : Kernel) (t : Expr) := payloadAt d (d.module.scope.at_ (d.entry t))

theorem data_iff (x : Entry d) (v : Observation.View) :
    Visible whole x v ↔ Data d x.1 v := by
  have sn : SN (d.module.scope.at_ (d.entry x.1)) := by
    rw [← x.2.eq]
    exact Typing.rawSN d.log.tabled.table.2.ready d.module.known.formed x.2.issued.typed
  rw [visible_iff]
  constructor
  · rintro ⟨n,l,h⟩
    cases e : d.executeAt whole x.2 n with
    | error => rw [e] at h; cases h
    | ok z =>
      rw [e] at h
      obtain ⟨w,p,s,project,_⟩ := ((d.execute whole x.2).answer e).normal sn
      exact ⟨w,l,p,s,(project l v).mp h⟩
  · rintro ⟨w,l,p,s,h⟩
    obtain ⟨z,holds,n,ran⟩ := (d.execute whole x.2).runs
    obtain ⟨w',p',s',project,_⟩ := holds.normal sn
    have eq := Compute.unique (p.join.symm.trans p'.join) s s'
    subst w'
    exact ⟨n,l,by rw [ran n (Nat.le_refl _)]; exact (project l v).mpr h⟩

def request (d : Kernel) (t : Expr) : Action (Entry d) Use → Option Expr
  | .other a => some (a.atTerm t)
  | .hole j l r => makeRaw d j (send (fun x => x.1) l ++ .inr t :: send (fun x => x.1) r)

theorem next_eq (x : Entry d) (a : Action (Entry d) Use) :
    next (language whole) x a = (request d x.1 a).bind (infer d) := by
  cases a with
  | other => rfl
  | hole j l r =>
    change construct d j (l ++ .inr x :: r) = _
    simp only [construct,makeTerm,request,send,List.map_append,List.map_cons]
    rfl

open Classical in
noncomputable def admit (d : Kernel) (t : Expr) : Option Expr :=
  if Derives d t then some t else none

theorem inferred (d : Kernel) (t : Expr) :
    (infer d t).map (fun x => x.1) = admit d t := by
  unfold admit
  rw [← infer_iff]
  unfold infer
  cases fixedAt 0 t with
  | false => simp [guard]; rfl
  | true =>
    cases (Direct.issue d.log.tabled.table.2.ready d.module.known (d.entry t)).toOption <;> simp [guard]

noncomputable def sourceNext (d : Kernel) (t : Expr) (a : Action (Entry d) Use) :=
  (request d t a).bind (admit d)

theorem projectStep (x : Entry d) (a : Action (Entry d) Use) :
    (next (language whole) x a).map (fun s => s.1) = sourceNext d x.1 a := by
  rw [next_eq, sourceNext]
  cases request d x.1 a with
  | none => rfl
  | some t => exact inferred d t

noncomputable def experiment (d : Kernel) := History.ask (Data d) (sourceNext d)

theorem exactTrace (x : Entry d) (steps : Experiment d) :
    trace whole x steps = experiment d x.1 steps := by
  exact History.mapAsk (Visible whole) (next (language whole)) (Data d) (sourceNext d)
    Sigma.fst (fun y => funext fun v => propext (data_iff whole y v))
    (projectStep whole) x steps

theorem derived_iff (x y : Entry d) :
    key whole x = key whole y ↔ ∀ steps, experiment d x.1 steps = experiment d y.1 steps := by
  rw [FamilyStates.history]
  change (∀ steps, trace whole x steps = trace whole y steps) ↔ _
  simp only [exactTrace]

/-- The minimum is among all exact implementations of these operations
on quotients. Every necessary distinction has a finite source witness. -/
def exactOn (e : Setoid (Entry d)) :=
  ∃ t, Preserves (language whole) (Quotient.mk e) t

theorem required_iff (x y : Entry d) :
    Minimality.required (exactOn whole)
      (fun e (p : Entry d × Entry d) => Quotient.mk e p.1 ≠ Quotient.mk e p.2) (x,y) ↔
    ∃ steps, experiment d x.1 steps ≠ experiment d y.1 steps := by
  rw [← Classical.not_forall,← derived_iff whole]
  constructor
  · intro h
    exact h (classes (system (language whole))) ⟨_,correct _⟩
  · rintro h e ⟨t,ok⟩ eq
    exact h (necessary _ ok _ _ eq)

theorem independent {t : Expr} (a b : d.Call t) :
    key whole ⟨t,a⟩ = key whole ⟨t,b⟩ :=
  (derived_iff whole _ _).mpr fun _ => rfl

theorem step_iff (x : Entry d) (a : Action (Entry d) Use) :
    (next (language whole) x a).isSome = true ↔
      ∃ t, request d x.1 a = some t ∧ Derives d t := by
  rw [next_eq]
  cases request d x.1 a <;> simp [infer_iff]

theorem start_iff {t a u} (h : TermOK d.fams d.module.scope (d.entry t) a u) (y : Entry d) :
    key whole ⟨t,TypedExecution.start (d := d) h⟩ = key whole y ↔
      ∀ steps, experiment d t steps = experiment d y.1 steps :=
  derived_iff whole _ _

open FamilyElimination.Study AutoRegion.SourceRule

/-- The executable requests are concrete frames. Their reduction laws
are inherited from SourceRule, without a new contextual reduction. -/
theorem Use.context (a : Use) : Context (fun t => a.atTerm t) := by
  cases a with
  | argument x => exact Context.fn x
  | function p => exact Context.arg p
  | split m b => exact Context.split m b
  | elim k r m bs => exact Context.elim k r m bs

/-- T is written at the surface. A is a kernel result type under the
binder. A single input is linear in the usage judgment, not by counting
syntactic occurrences. -/
def client (T e : Expr) := Expr.lam .once .linear T e

def Hole (d : Kernel) (T A : Expr) :=
  {e : Expr // allowed d.fams d.module.scope A (d.entry T) (d.entry (client T e))}

theorem hole_iff (d : Kernel) (T A e : Expr) :
    allowed d.fams d.module.scope A (d.entry T) (d.entry (client T e)) ↔
    let S := d.module.scope
    Typing.TypeOf d.fams.sig S.ctx (S.at_ (d.entry T)) ∧
    (∃ v, Admit d.fams S false (d.entry T) v) ∧
    ∃ w, TermOK d.fams (under S (d.entry T)) (d.writeAt 1 e) A w := by
  simpa only [client,Kernel.entry,Kernel.writeAt,write] using
    linear_iff d.fams d.module.scope A (d.entry T) (d.writeAt 1 e)

/-- The existing surface checker supplies a client. It checks the written
result annotation too, so no converse is assumed for malformed annotations. -/
def checkHole (d : Kernel) (T A e : Expr) : Option (Hole d T (d.writeAt 1 A)) :=
  if h : d.accepts (client T e) (.pi .once .linear T A) then
    some ⟨e,by
      have ok := ((d.accepts_iff _ _).mp h).2.2.2
      simpa only [FamilyElimination.Study.allowed,Kernel.entry,Kernel.writeAt,write] using ok⟩
  else none

def test {T A : Expr} (e : Hole d T A) : Experiment d :=
  [.other (.function (client T e.val))]

/-- A typed body can still reject a particular input (type or budget).
On success, the answer is exactly that of the placed body, including
dependent uses of the argument under binders. -/
theorem plug {T A : Expr} (e : Hole d T A) (x : Entry d)
    (ok : Derives d (.app (client T e.val) x.1)) :
    trace whole x (test e) = some (fun v =>
      let S := d.module.scope
      ∃ w l, Star ((S.put .linear (S.at_ (d.entry x.1))).at_ (d.writeAt 1 e.val)) w ∧
        Compute.settled w = true ∧ Observation.payload d.families l w = .ok v) := by
  rw [exactTrace]
  have eq : d.module.scope.at_ (d.entry (.app (client T e.val) x.1)) =
      (d.module.scope.put .linear (d.module.scope.at_ (d.entry x.1))).at_ (d.writeAt 1 e.val) := by
    simp only [client,Kernel.entry,Kernel.writeAt,write,atRedex]
  simp [experiment,test,History.ask,sourceNext,request,Use.atTerm,admit,ok]
  funext v
  simp [Data,payloadAt,eq]

/-- Reduction preserves the observed answer on admitted inputs. It need
not preserve the separate usage check, so require admission on both sides. -/
theorem plug_congr {T A : Expr} (e : Hole d T A) (x y : Entry d)
    (p : Join (d.module.scope.at_ (d.entry x.1)) (d.module.scope.at_ (d.entry y.1)))
    (hx : Derives d (.app (client T e.val) x.1))
    (hy : Derives d (.app (client T e.val) y.1)) :
    trace whole x (test e) = trace whole y (test e) := by
  let S := d.module.scope
  let body := d.writeAt 1 e.val
  let f := client (S.at_ (d.entry T)) (place (up S.sub) body)
  have beta (z : Expr) : Join (.app f z) ((S.put .linear z).at_ body) := by
    change Join (.app f z) (place (Metatheory.Sub.put S.sub z) body)
    rw [← betaPlace]
    exact (Par.beta (.same _) (.same _)).join
  have j := (beta _).symm.trans
    ((p.map _ (Use.function f).context).trans (beta _))
  rw [plug whole e x hx,plug whole e y hy]
  refine congrArg some (funext fun v => propext ?_)
  exact ⟨fun ⟨w,l,r,s,t⟩ => ⟨w,l,Typing.starOf (j.symm.trans r.join) s,s,t⟩,
         fun ⟨w,l,r,s,t⟩ => ⟨w,l,Typing.starOf (j.trans r.join) s,s,t⟩⟩

noncomputable def profile (T A : Expr) (x : Entry d) :=
  fun e : Hole d T A => experiment d x.1 (test e)

/-- No extra state is needed to run every linear client. -/
theorem onKey (T A : Expr) :
    ∃ read : Key whole → _, ∀ x, read (key whole x) = profile T A x :=
  (canRun (language whole) (profile T A)).mpr fun x y h =>
    funext fun e => (derived_iff whole x y).mp h (test e)

/-- Local criterion for these single-client tests to replace *all*
finite histories, including failed operations and constructor contexts. -/
theorem complete_iff (T A : Expr) :
    (∀ x y : Entry d, profile T A x = profile T A y ↔ key whole x = key whole y) ↔
    Stable (system (language whole)) (Information.indist (profile (d := d) T A)).r := by
  have known : Information.Keeps (key whole) (profile T A) :=
    Information.Factors.keeps (onKey whole T A)
  rw [← keeps_iff_stable _ _ known]
  exact ⟨fun h x y => (h x y).mp, fun h x y => ⟨h x y, known x y⟩⟩

theorem required_client {T A : Expr}
    (s : Stable (system (language whole)) (Information.indist (profile (d := d) T A)).r)
    (x y : Entry d) :
    Minimality.required (exactOn whole)
      (fun e (p : Entry d × Entry d) => Quotient.mk e p.1 ≠ Quotient.mk e p.2) (x,y) ↔
    ∃ e : Hole d T A, trace whole x (test e) ≠ trace whole y (test e) := by
  rw [required_iff,← Classical.not_forall,← derived_iff whole,
    ← (complete_iff whole T A).mpr s x y,funext_iff,← Classical.not_forall]
  simp only [exactTrace,profile]

#print axioms hole_iff
#print axioms checkHole
#print axioms required_client
#print axioms plug_congr
#print axioms plug
#print axioms onKey
#print axioms complete_iff

#print axioms infer_iff
#print axioms data_iff
#print axioms step_iff
#print axioms exactTrace
#print axioms required_iff
#print axioms independent
#print axioms start_iff

namespace Tests
private def sample : Option (List Bool) := do
  let d ← (default : Kernel).push (.data "Bit" true false ⟨[],[⟨[],[]⟩,⟨[],[]⟩]⟩ none)
  let d ← d.push (.data "N" false false ⟨[],[⟨[],[]⟩,⟨[.child .linear []],[]⟩]⟩ none)
  if h : d.module.items.all (·.body.isSome) then
    let w : Whole d.module.items := List.all_eq_true.mp h
    let bit := Expr.fam "Bit" []
    let z := Expr.intro "Bit" 0 []
    let o := Expr.intro "Bit" 1 []
    let const := fun t => Expr.lam .once .index bit t
    let x ← infer d z
    let f ← infer d (const z)
    let g ← infer d (const o)
    let tag := fun s => match TypedExecution.observe w s 64 64 with
      | .ok (.node _ j []) => some j
      | _ => none
    let act := fun s a => (machine w).act (key w s) a
    let xf ← applyUse f (.argument z)
    let xg ← applyUse g (.argument z)
    let neg := Use.elim "Bit" [[],[]] (.lam .many .index bit bit) [o,z]
    let y ← applyUse x neg
    let body ← checkHole d bit bit (neg.atTerm (.var 0))
    let flip := Use.function (client bit body.val)
    let yz ← applyUse x flip
    let yo ← applyUse y flip
    let .fam name _ := d.entry (.fam "N" []) | none
    let row ← (rows d).findIdx? (fun (k,i,_) => k == name && i == 1)
    let a ← infer d (.intro "N" 0 [])
    let b ← construct d row [.inr a]
    let packed ← infer d (.pack (.sigma .linear .linear bit bit) z o)
    let unpacked ← applyUse packed (.split bit (.elim "Bit" [[],[]]
      (.lam .many .index bit bit) [.var 0,.var 0] (.var 1)))
    return [tag f == none,tag g == none,tag xf == some 0,tag xg == some 1,
      (act f (.argument z)).isSome,(act x (.argument z)).isNone,
      (act x (.function (.lam .once .linear bit z))).isNone,
      (act x (.function (.lam .once .linear bit (.var 0)))).isSome,
      tag y == some 1, (act x neg).isSome,
      (act x (.elim "Bit" [[],[]] (.lam .many .index bit bit) [o])).isNone,
      (construct d row [.inr x]).isNone,(construct d row [.inl a.1]).isNone,
      ((machine w).build row [.inr (key w a)]).isSome,
      (match TypedExecution.observe w b 64 64 with
        | .ok (.node k 1 [.node l 0 []]) => k == name && l == name
        | _ => false),tag unpacked == some 1,
      tag yz == some 1,tag yo == some 0,(act a flip).isNone,
      (checkHole d bit bit z).isNone,
      (checkHole d bit bit (.var 1)).isNone,
      (checkHole d bit bit (.var 0)).isSome]
  else none
#guard sample == some (List.replicate 22 true)
end Tests
end Yuta.DerivedObservation
