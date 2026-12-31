import research.UsageMatrix
import research.DependentObservation
import research.DerivedObservation

/-! A fixed client type cannot classify the heterogeneous entry space.
Between linear input types, typed substitutions with an exact unit bill
act on checked observations by precomposition. The query environment
records the substitution, without changing the written body or its bill.
This is a theorem about observations, not physical allocation costs. -/
namespace Yuta.DerivedObservation
open Term Admission Surface Surface.Machine Foundation Metatheory Typing
open FamilyStates hiding State
open TypedExecution (State)
variable {d : Kernel} (whole : Whole d.module.items)
theorem argument {T e x : Expr} (h : Derives d (.app (client T e) x)) :
    Types d.fams.sig d.module.scope.ctx (d.module.scope.at_ (d.entry x))
      (d.module.scope.at_ (d.entry T)) := by
  obtain ⟨_,_,_,_,use,_⟩ := h
  simp only [client,Kernel.entry,Kernel.writeAt,write] at use
  cases use with
  | useApp no => contradiction
  | useRedex _ _ arg =>
    simpa only [Kernel.entry,Kernel.writeAt] using arg

namespace Levels
variable (empty : d.module.scope.names = [])

include empty in
theorem room (u : Uses) : Budget d.module.scope.frame u := by
  simp [Budget,Scope.frame,empty]

def level (h : d.module.scope.names = []) (n : Nat) : State d :=
  ⟨.univ n,TypedExecution.start (a := .univ (n+1)) (u := zero) (by
    refine ⟨?_,?_,room h _⟩
    · simp only [Kernel.entry,Kernel.writeAt,write,Scope.at_,Admission.place]
      exact .univ
    · simp only [Kernel.entry,Kernel.writeAt,write]
      exact .useUniv)⟩

theorem domain {T e : Expr} {n : Nat}
    (h : Derives d (.app (client T e) (.univ n))) :
    Join (.univ (n+1)) (d.module.scope.at_ (d.entry T)) := by
  have v : Types d.fams.sig d.module.scope.ctx (d.module.scope.at_ (d.entry (.univ n)))
      (.univ (n+1)) := by
    simp only [Kernel.entry,Kernel.writeAt,write,Scope.at_,Admission.place]
    exact .univ
  exact typeUnique v (argument h)

include empty in
theorem acceptsId (n : Nat) :
    Derives d (.app (client (.univ (n+1)) (.var 0)) (.univ n)) := by
  refine ⟨?_,.univ (n+1),Demand.logical.redex .linear zero (delta 0),?_,?_,room empty _⟩
  · simp [client,fixedAt,mapVars]
  · simp only [client,Kernel.entry,Kernel.writeAt,write,Scope.at_,
      Admission.place,Metatheory.Sub.put]
    exact .univ
  · simp only [client,Kernel.entry,Kernel.writeAt,write]
    refine .useRedex (l := n+2) (by intro h; cases h) ?_ ?_ (by intro h; cases h)
      .useUniv .useUniv (.useVar (by simp [Scope.put])) ?_
    · simp only [Scope.at_,Admission.place]; exact .univ
    · simp only [Scope.at_,Admission.place]; exact .univ
    · intro _; decide

theorem distinct (i j : Nat) (ne : i ≠ j) :
    key whole (level empty i) ≠ key whole (level empty j) := by
  intro eq
  let a := Use.function (client (.univ (i+1)) (.var 0))
  have yes := (permitted whole (level empty i) a).mpr (acceptsId empty i)
  rw [eq] at yes
  have q := domain ((permitted whole (level empty j) a).mp yes)
  simp only [Kernel.entry,Kernel.writeAt,write,Scope.at_,Admission.place] at q
  exact ne (Nat.succ.inj q.levels.symm)

theorem rejected (T A : Expr) (n : Nat)
    (bad : ¬ Join (.univ (n+1)) (d.module.scope.at_ (d.entry T))) :
    profile T A (level empty n) = fun _ => none := by
  funext e
  have no : ¬ Derives d (.app (client T e.val) (.univ n)) := fun h => bad (domain h)
  simp [profile,level,experiment,test,History.ask,sourceNext,request,Use.atTerm,admit,no]

include empty in
theorem notStable (T A : Expr) :
    ¬ Stable (system (language whole)) (Information.indist (profile (d := d) T A)).r := by
  intro s
  let P := fun n : Nat => Join (.univ (n+1)) (d.module.scope.at_ (d.entry T))
  have clash (i j : Nat) (ne : i ≠ j) (a : ¬ P i) (b : ¬ P j) : False :=
    distinct whole empty i j ne (((complete_iff whole T A).mpr s _ _).mp
      ((rejected empty T A i a).trans (rejected empty T A j b).symm))
  by_cases h : ∃ n, P n
  · obtain ⟨n,p⟩ := h
    have uniq (i) (q : P i) : i = n := Nat.succ.inj (q.trans p.symm).levels
    exact clash (n+1) (n+2) (by omega) (fun q => by have := uniq _ q; omega)
      (fun q => by have := uniq _ q; omega)
  · exact clash 0 1 (by decide) (fun p => h ⟨_,p⟩) (fun p => h ⟨_,p⟩)
theorem emptyKernel (T A : Expr) :
    ∃ (d : Kernel) (h : Whole d.module.items),
      ¬ Stable (system (language h)) (Information.indist (profile (d := d) T A)).r := by
  refine ⟨default,?_,?_⟩
  · change Whole []
    simp [Whole]
  · exact notStable _ rfl T A
end Levels
#print axioms Levels.notStable
#print axioms Levels.emptyKernel
namespace Slot
open Yuta.DependentObservation (moveChecked liftOp lift_comp lift_id push)
variable {D : Fams} {T U V : Expr} (ok : Ready D.sig)
abbrev ctx (T : Expr) : Ctx := [⟨.linear,T⟩]

/-- An operation T → U substitutes a T-term into the U slot. The image of the sole
variable spends exactly its unit. No observational premise. -/
structure Op (D : Fams) (T U : Expr) where
  sub : Metatheory.Sub
  moved : Moved D sub (ctx U) (ctx T)
  cost : Spends (flat D.sig) (ctx T) (sub 0) (delta 0)

/-- A placed term gives an operation directly. The sole slot
is linear, so no copyability assumption is needed. -/
def ofTerm {t : Expr} (w : Typing.Formed D.sig (ctx T))
    (ty : Types D.sig (ctx T) t (lift 1 U)) (sh : Shown D (ctx T) t)
    (bill : Spends (flat D.sig) (ctx T) t (delta 0)) : Op D T U where
  sub := Metatheory.Sub.put (fun i => .var (i+1)) t
  cost := bill
  moved := by
    refine ⟨?_,w,?_,?_⟩
    · rintro (_|i) b h
      · have e : (⟨.linear,U⟩ : Binder) = b := Option.some.inj h
        subst b
        rw [snocLift,runShift]
        exact ty
      · simp [ctx] at h
    · rintro (_|i) h
      · contradiction
      · simp [marks,ctx] at h
    · rintro (_|i) h
      · exact sh
      · simp [ctx] at h

def identity (w : Formed D.sig (ctx T)) : Op D T T :=
  ⟨.var,(Renamed.same w Retypes.refl).moved,.var (b := ⟨.linear,T⟩) rfl⟩

private theorem sameMode {i : Nat} {b : Binder}
    (e : (frame D.sig (ctx T))[i]? = some b) :
    ∃ c, (frame D.sig (ctx U))[i]? = some c ∧ c.mode = b.mode := by
  cases i with
  | zero =>
    have eq : (⟨.linear,T⟩ : Binder) = b := Option.some.inj e
    subst b
    exact ⟨⟨.linear,U⟩,rfl,rfl⟩
  | succ => exact ⟨b,e,rfl⟩

theorem transferBudget {u : Uses} (h : Budget (frame D.sig (ctx U)) u) :
    Budget (frame D.sig (ctx T)) u := by
  intro i b e
  obtain ⟨c,hc,m⟩ := sameMode (U := U) e
  rw [← m]
  exact h i c hc

theorem Op.partialMap (a : Op D T U) : Partial (flat D.sig) a.sub (ctx U) (ctx T) id := by
  refine ⟨?_,⟨⟨fun _ _ => rfl,fun _ _ => rfl,fun h => h⟩,fun _ _ _ => rfl,?_⟩,?_⟩
  · rw [flatView,SigMap.actUnit]; exact a.moved.typed
  · intro u h i b e
    obtain ⟨c,hc,m⟩ := sameMode (D := D) (T := T) (U := U) e
    rw [← m]
    exact h i c hc
  · rintro (_|i) b e _
    · exact a.cost
    · simp [ctx] at e

private theorem slotUpper : Usage.Upper (frame D.sig (ctx T)) (delta 0) := by
  rintro (_|i) c e
  · have eq : (⟨.linear,T⟩ : Binder) = c := Option.some.inj e
    subst c
    exact Nat.le_refl 1
  · simp [delta,YutaUsage.rank]

def compose (a : Op D U V) (b : Op D T U) : Op D T V where
  sub := run b.sub ∘ a.sub
  moved := Moved.then ok a.moved b.moved
  cost := by
    apply spendSub ok.tidy (flatClosed _) a.cost b.partialMap
    exact slotUpper

abbrev scopeOf (a : Op D T U) : Admission.Scope := ⟨[.linear],ctx T,a.sub⟩

/-- A query may first map the input to another slot type. The checked
body and its possibly dependent result stay fixed under precomposition. -/
structure Query (D : Fams) (T : Expr) where
  slot : Expr
  env : Op D T slot
  body : Expr
  result : Expr
  bill : Uses
  checked : TermOK D (scopeOf env) body result bill

def before (a : Op D T U) (q : Query D U) : Query D T where
  slot := q.slot
  env := compose ok q.env a
  body := q.body
  result := q.result
  bill := q.bill
  checked := moveChecked ok q.checked a.moved

include ok in
/-- Project the written bill onto its only declared name. External slots
are absent from the written scope, even for an open signature. -/
theorem Query.spent (q : Query D T) :
    Spends (flat D.sig) (ctx T) ((scopeOf q.env).at_ q.body) (delta 0) := by
  have p : Admission.Pays D (scopeOf q.env) (extend (fun _ => zero)) := by
    refine ⟨zeroLinear.extendUp,?_,?_⟩
    · rintro u h (_|i) b e
      · have eq : (⟨.linear,T⟩ : Binder) = b := Option.some.inj e
        subst b
        exact h 0 ⟨.linear,.univ 0⟩ rfl
      · exact YutaUsage.Rig.az _
    · rintro (_|i) m e _
      · rw [deltaHead zeroLinear]; exact q.env.cost
      · simp at e
  have unit : extend (fun _ => zero) q.bill = delta 0 := by
    funext i
    cases i with
    | zero => exact (q.checked.2.2 0 ⟨.linear,.univ 0⟩ rfl).exact rfl
    | succ => rfl
  exact DependentObservation.spentExact ok q.checked p unit slotUpper
    (by rintro (_|i) <;> simp [delta,YutaUsage.rank])

/-- The slot pays its own unit. All other entries must accept zero. -/
theorem slotBudget_iff :
    Budget (frame D.sig (ctx T)) (delta 0) ↔ Budget (frame D.sig []) zero := by
  constructor
  · exact fun h i b e => h (i+1) b e
  · rintro h (_|i) b e
    · have eq : (⟨.linear,T⟩ : Binder) = b := Option.some.inj e
      subst b
      exact fun _ => ⟨Nat.le_refl _,Nat.le_refl _⟩
    · exact h i b e

def Query.toTest (q : Query D T) (ambient : Budget (frame D.sig []) zero) :
    DependentObservation.Test D (ctx T) (delta 0) :=
  ⟨_,_,_,_,_,q.checked,q.spent ok,slotBudget_iff.mpr ambient⟩

/-- For a closed signature no extra budget witness is required. -/
def Query.closedTest (q : Query D T) (closed : D.sig.holes = []) :
    DependentObservation.Test D (ctx T) (delta 0) :=
  q.toTest ok (by intro i b e; simp [frame,resources,flat,closed] at e)

/-- A slot query already checks the written bill. To use the dependent
interface, exactly the placed spending and its budget remain to be proved. -/
theorem asTest_iff (q : Query D T) (u : Uses) :
    (∃ t : DependentObservation.Test D (ctx T) u, t.sub = q.env.sub ∧
      t.body = q.body ∧ t.result = q.result ∧ t.bill = q.bill ∧ t.names = [.linear]) ↔
    Spends (flat D.sig) (ctx T) ((scopeOf q.env).at_ q.body) u ∧
      Budget (frame D.sig (ctx T)) u := by
  constructor
  · rintro ⟨t,s,b,_⟩
    exact ⟨by simpa only [s,b,scopeOf,Admission.Scope.at_] using t.spent,t.budget⟩
  · rintro ⟨cost,budget⟩
    exact ⟨⟨_,_,_,_,_,q.checked,cost,budget⟩,rfl,rfl,rfl,rfl,rfl⟩

/-- Under those policies the linear and dependent pullbacks agree
on the entire checked test, including the instantiated codomain. -/
theorem pull_agrees (a : Op D T U) (q : Query D U) {u : Uses}
    (cost : Spends (flat D.sig) (ctx U) ((scopeOf q.env).at_ q.body) u)
    (dst : Budget (frame D.sig (ctx U)) u) :
    let src := transferBudget (T := T) dst
    let op := DependentObservation.fromPartial ok a.moved a.partialMap src dst
    let t : DependentObservation.Test D (ctx U) u := ⟨_,_,_,_,_,q.checked,cost,dst⟩
    let z := before ok a q
    ∃ c, DependentObservation.pull ok op t =
      (⟨[.linear],z.env.sub,z.body,z.result,z.bill,z.checked,c,src⟩ :
        DependentObservation.Test D (ctx T) u) := by
  intro src op t z
  exact ⟨(DependentObservation.pull ok op t).spent,rfl⟩

include ok in
theorem asUnitTest_iff (q : Query D T) :
    (∃ t : DependentObservation.Test D (ctx T) (delta 0), t.sub = q.env.sub ∧
      t.body = q.body ∧ t.result = q.result ∧ t.bill = q.bill ∧ t.names = [.linear]) ↔
    Budget (frame D.sig []) zero := by
  rw [asTest_iff,slotBudget_iff,and_iff_right (q.spent ok)]

theorem pull_unit (a : Op D T U) (q : Query D U) (ambient : Budget (frame D.sig []) zero) :
    DependentObservation.pull ok
      (DependentObservation.fromPartial ok a.moved a.partialMap
        (slotBudget_iff.mpr ambient) (slotBudget_iff.mpr ambient)) (q.toTest ok ambient) =
      (before ok a q).toTest ok ambient := rfl

abbrev Input (D : Fams) (T : Expr) := DependentObservation.Input D (ctx T)

def advance (x : Input D T) (a : Op D T U) : Input D U :=
  push ok a.moved x

variable {O : Type} (read : Expr → O)
def see (x : Input D T) (q : Query D T) :=
  read (run x.val ((scopeOf q.env).at_ q.body))

theorem fusion (x : Input D T) (a : Op D T U) (q : Query D U) :
    see read (advance ok x a) q = see read x (before ok a q) := by
  change read (run (run x.val ∘ a.sub) ((scopeOf q.env).at_ q.body)) =
    read (run x.val (((scopeOf q.env).map a.sub (ctx T)).at_ q.body))
  rw [atMap,runRun]

/-- A finite program followed by one test compiles to a single
well-typed test, with exactly the original logical usage bill. -/
theorem history (ops : List (Op D T T)) (q : Query D T) :
    (ops.foldr (before ok) q).bill = q.bill ∧
    ∀ x : Input D T, see read (ops.foldl (advance ok) x) q =
      see read x (ops.foldr (before ok) q) := by
  induction ops with
  | nil => exact ⟨rfl,fun _ => rfl⟩
  | cons a ops ih =>
    exact ⟨ih.1,fun x => (ih.2 (advance ok x a)).trans (fusion ok read x a _)⟩

/-- The observer stays fixed across types. Each input type has its own
quotient. No comparison between inhabitants of different types is needed. -/
abbrev Rep (D : Fams) (T : Expr) :=
  Quotient (Information.indist (see (D := D) (T := T) read))

def encode (x : Input D T) : Rep read D T := Information.minimal (see read) x

theorem respects (a : Op D T U) {x y : Input D T} (h : see read x = see read y) :
    see read (advance ok x a) = see read (advance ok y a) :=
  funext fun q => (fusion ok read x a q).trans
    ((congrFun h (before ok a q)).trans (fusion ok read y a q).symm)

def perform (a : Op D T U) : Rep read D T → Rep read D U :=
  liftOp ok a.moved (fun _ _ e => respects ok read a e)

theorem perform_unique (a : Op D T U) (f : Rep read D T → Rep read D U) :
    f = perform ok read a ↔ ∀ x, f (encode read x) = encode read (advance ok x a) :=
  ⟨fun h _ => by rw [h]; rfl,fun h => Information.unique h⟩

theorem perform_id (w : Typing.Formed D.sig (ctx T)) :
    perform ok read (identity w) = id :=
  lift_id ok (identity w).moved _

theorem perform_comp (a : Op D T U) (b : Op D U V) :
    perform ok read (compose ok b a) = perform ok read b ∘ perform ok read a :=
  lift_comp ok a.moved b.moved _ _ _

def observe (z : Rep read D T) (q : Query D T) : O :=
  Information.readClass (see read) z q

theorem observe_perform (a : Op D T U) (z : Rep read D T) (q : Query D U) :
    observe read (perform ok read a z) q = observe read z (before ok a q) :=
  Quotient.inductionOn z fun x => fusion ok read x a q

/-- Adjacent types must match. An empty path is permitted at every type. -/
inductive Path (D : Fams) : Expr → Expr → Type where
  | nil {T : Expr} : Path D T T
  | cons {T U V : Expr} : Op D T U → Path D U V → Path D T V

def pull : {T U : Expr} → Path D T U → Query D U → Query D T
  | _,_,.nil,q => q
  | _,_,.cons a p,q => before ok a (pull p q)

def execute : {T U : Expr} → Path D T U → Rep read D T → Rep read D U
  | _,_,.nil,z => z
  | _,_,.cons a p,z => execute p (perform ok read a z)

/-- Fuse a nonempty path without needing any extra formation
assumption for the empty path. Composition certifies the unit cost. -/
def fuse : {U V : Expr} → Op D T U → Path D U V → Op D T V
  | _,_,a,.nil => a
  | _,_,a,.cons b p => fuse (compose ok b a) p

theorem perform_fuse (a : Op D T U) (p : Path D U V) (z : Rep read D T) :
    perform ok read (fuse ok a p) z = execute ok read p (perform ok read a z) := by
  induction p with
  | nil => rfl
  | cons b p ih =>
    rw [fuse,ih,perform_comp]
    rfl

def evalPath : {T U : Expr} → Path D T U → Input D T → Input D U
  | _,_,.nil,x => x
  | _,_,.cons a p,x => evalPath p (advance ok x a)

theorem execute_encode (p : Path D T U) (x : Input D T) :
    execute ok read p (encode read x) = encode read (evalPath ok p x) := by
  induction p with
  | nil => rfl
  | cons a p ih => exact ih (advance ok x a)

theorem path_fusion (p : Path D T U) (q : Query D U) :
    (pull ok p q).bill = q.bill ∧ ∀ z : Rep read D T,
      observe read (execute ok read p z) q = observe read z (pull ok p q) := by
  induction p with
  | nil => exact ⟨rfl,fun _ => rfl⟩
  | cons a p ih =>
    exact ⟨(ih q).1,fun z => ((ih q).2 _).trans (observe_perform ok read a z _)⟩

theorem eval_fusion (p : Path D T U) (x : Input D T) (q : Query D U) :
    see read (evalPath ok p x) q = see read x (pull ok p q) := by
  have h := (path_fusion ok read p q).2 (encode read x)
  rw [execute_encode] at h
  exact h

/-- No future well-typed path can separate more states than today's
queries, and every distinction is necessary already at the empty path. -/
theorem future_iff (x y : Input D T) :
    encode read x = encode read y ↔
      ∀ (U : Expr) (p : Path D T U) (q : Query D U),
        see read (evalPath ok p x) q = see read (evalPath ok p y) q := by
  rw [encode,encode,Information.minimal_iff]
  constructor
  · intro h U p q
    rw [eval_fusion ok read p x,eval_fusion ok read p y,h]
  · exact fun h => funext (h T .nil)

/-- Any encoding answering all typed histories has to distinguish
at least the observation classes. No implementation of the quotient
is assumed in this lower bound. -/
theorem lower_bound {C : Type} (code : Input D T → C)
    (answer : ∀ U, Path D T U → C → Query D U → O)
    (correct : ∀ U (p : Path D T U) x q,
      answer U p (code x) q = see read (evalPath ok p x) q) :
    Information.Keeps code (encode read) := by
  intro x y e
  apply (future_iff ok read x y).mpr
  intro U p q
  rw [← correct,← correct,e]

abbrev model (T : Expr) :=
  History.model (see (D := D) (T := T) read) (fun x (a : Op D T T) => some (advance ok x a))

theorem automatic (T : Expr) :
    Stable (model ok read T) (Information.indist (see read)).r := by
  refine Stable.of_forward _ _ (fun h => h) ?_
  intro x y h a z step
  have e : some (advance ok x a) = some z := step
  cases Option.some.inj e
  exact ⟨advance ok y a,rfl,respects ok read a h⟩

theorem minimal (x y : Input D T) :
    save (model ok read T) x = save (model ok read T) y ↔ ∀ q, see read x q = see read y q := by
  rw [← funext_iff]
  exact ⟨fun h => (stable _).see ((saved _).mp h),
    (view_iff _).mpr (automatic ok read T) x y⟩
open FamilyElimination.Study
variable {A : Expr}

theorem placed {S : Admission.Scope} (T x : Expr) :
    (under S T).map (Metatheory.plug [x]) S.ctx = S.put .linear x := by
  simp only [FamilyElimination.Study.under,Scope.bind,Scope.map,Scope.put,← plugSnoc [] x,bindPut,runPlug,runEmpty,
    Function.id_comp]

theorem fill (empty : d.module.scope.names = []) (x : State d)
    (ty : Types d.fams.sig d.module.scope.ctx (d.module.scope.at_ (d.entry x.1)) T) :
    Moved d.fams (Metatheory.plug [d.module.scope.at_ (d.entry x.1)])
      (⟨.linear,T⟩ :: d.module.scope.ctx) d.module.scope.ctx := by
  have val : Admit d.fams d.module.scope true (d.entry x.1) x.2.issued.cost.den :=
    x.2.eq ▸ x.2.issued.admit
  have st : Stands d.fams d.module.scope := ⟨d.module.known.formed,by simp [empty]⟩
  exact plugMoved st.formed ty (by intro h; cases h)
    (val.shown d.log.tabled.table.2.ready st ⟨_,ty⟩)

/-- Application of an arbitrary checked body needs no new usage
hypothesis in an empty name frame. -/
theorem admitted (empty : d.module.scope.names = []) (e : Hole d T A) (x : State d) :
    Derives d (.app (client T e.val) x.1) ↔
      fixedAt 0 (.app (client T e.val) x.1) = true ∧
      Types d.fams.sig d.module.scope.ctx (d.module.scope.at_ (d.entry x.1))
        (d.module.scope.at_ (d.entry T)) := by
  refine ⟨fun h => ⟨h.1,argument h⟩,?_⟩
  rintro ⟨fixed,ty⟩
  let S := d.module.scope
  have ready := d.log.tabled.table.2.ready
  have val : Admit d.fams S true (d.entry x.1) x.2.issued.cost.den := by
    exact x.2.eq ▸ x.2.issued.admit
  have move := fill empty x ty
  obtain ⟨dom,⟨v,ann⟩,u,body⟩ := (hole_iff d T A e.val).mp e.property
  let B := under S (d.entry T)
  have j := (Judgment.move (S := B) (t := d.writeAt 1 e.val) (A := B.at_ A) (u := u)
    (live := true) ready ⟨body.1,body.2.1⟩ move).1
  unfold B at j
  rw [placed] at j
  have fit : Demand.substitution true .linear u := fun _ => body.2.2 0 ⟨.linear,.univ 0⟩ rfl
  have use := Admit.redex (live := true) (k := .once) (b := .linear) (by intro h; cases h) dom ty
    (by intro h; cases h) ann val j.2 fit
  refine ⟨fixed,run (Metatheory.plug [S.at_ (d.entry x.1)]) (B.at_ A),
    Demand.logical.redex .linear x.2.issued.cost.den u,?_,?_,Levels.room empty _⟩
  · simp only [client,Kernel.entry,Kernel.writeAt,write,atRedex]
    exact j.1
  · simp only [client,Kernel.entry,Kernel.writeAt,write]
    exact use

theorem realizes (empty : d.module.scope = scope []) (e : Hole d T A) :
    let U := d.module.scope.at_ (d.entry T)
    ∃ q : Query d.fams U, ∀ x : State d,
      fixedAt 0 (.app (client T e.val) x.1) = true →
      Types d.fams.sig [] (d.module.scope.at_ (d.entry x.1)) U →
      ∃ z : Input d.fams U, z.val = Metatheory.plug [d.module.scope.at_ (d.entry x.1)] ∧
        trace whole x (test e) = some (see (payloadAt d) z q) := by
  intro U
  obtain ⟨⟨l,dom⟩,_,u,body⟩ := (hole_iff d T A e.val).mp e.property
  have ctxEq : d.module.scope.ctx = [] := by rw [empty]; rfl
  have names : d.module.scope.names = [] := by rw [empty]; rfl
  rw [ctxEq] at dom
  let op : Op d.fams U U := identity (.cons (l := l) .nil dom)
  have eq : scopeOf op = FamilyElimination.Study.under d.module.scope (d.entry T) := by
    change (⟨[.linear],ctx U,.var⟩ : Admission.Scope) = _
    simp only [U,ctx,FamilyElimination.Study.under,Scope.bind,empty,scope,upVar]
  let q : Query d.fams U := ⟨U,op,d.writeAt 1 e.val,A,u,by rw [eq]; exact body⟩
  refine ⟨q,?_⟩
  intro x fixed ty
  rw [← ctxEq] at ty
  have yes := (admitted names e x).mpr ⟨fixed,ty⟩
  have m := fill names x ty
  rw [ctxEq] at m
  refine ⟨⟨_,m⟩,rfl,?_⟩
  rw [plug whole e x yes]
  simp only [see,q,eq,← atMap (h := d.module.scope.ctx),placed]
  rfl
end Slot
#print axioms Slot.Query.spent
#print axioms Slot.asUnitTest_iff
#print axioms Slot.pull_unit
#print axioms Slot.asTest_iff
#print axioms Slot.pull_agrees
#print axioms Slot.respects
#print axioms Slot.perform_unique
#print axioms Slot.perform_id
#print axioms Slot.perform_comp
#print axioms Slot.perform_fuse
#print axioms Slot.execute_encode
#print axioms Slot.path_fusion
#print axioms Slot.future_iff
#print axioms Slot.lower_bound
#print axioms Slot.ofTerm
#print axioms Slot.history
#print axioms Slot.admitted
#print axioms Slot.automatic
#print axioms Slot.minimal
#print axioms Slot.realizes
end Yuta.DerivedObservation

