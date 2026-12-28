import Tests.SourceProof.Certify
import Tests.SourceProof.Witness
import Yuta.Surface.Feed

/-! A common result for three semantics. No cost or execution depth is
part of its identity. This file does not change the executable. -/
namespace Yuta.Computation
open UK2 UK3 Surface Reread M1.Total
open OneContext.Moves (Ev Even)
open OneContext.Many (eraseJoin)

/-! The universal property of normal forms. -/
abbrev Input := {t : Expr // SN t}
abbrev Normal := {t : Expr // Irreducible t}

def canonical (x : Input) : Normal := ⟨nf x.val x.property,(nfSpec x.property).2⟩
def includeNormal (y : Normal) : Input :=
  ⟨y.val,.intro _ fun u r => (y.property u r).elim⟩

theorem retract (y : Normal) : canonical (includeNormal y) = y :=
  Subtype.ext (normalUnique (nfSpec (includeNormal y).property) ⟨.refl,y.property⟩)

theorem canonical_step {a b : Input} (p : Red a.val b.val) : canonical a = canonical b :=
  Subtype.ext (normalUnique (nfSpec a.property)
    ⟨(Reds.one p).star.trans (nfSpec b.property).1,(nfSpec b.property).2⟩)

/-- Exactly the observations that are invariant under a single reduction
factor uniquely through normal forms. No choice or code for a decoder needed. -/
theorem factor {Y : Type} (see : Input → Y) :
    (∀ a b : Input, Red a.val b.val → see a = see b) ↔
    ∃ read : Normal → Y, (∀ a, read (canonical a) = see a) ∧
      ∀ other : Normal → Y, (∀ a, other (canonical a) = see a) → other = read := by
  constructor
  · intro stable
    have along : ∀ {a b}, Reds a b → ∀ sa : SN a, ∀ sb : SN b,
        see ⟨a,sa⟩ = see ⟨b,sb⟩ := by
      intro a b path
      induction path with
      | refl => exact fun _ _ => rfl
      | cons p _ ih =>
        intro sa sb
        exact (stable _ ⟨_,sa.red p⟩ p).trans (ih (sa.red p) sb)
    exact ⟨see ∘ includeNormal,fun a => (along (nfSpec a.property).1.reds a.property
      (includeNormal (canonical a)).property).symm,
      fun other e => funext fun y => by simpa [retract] using e (includeNormal y)⟩
  · rintro ⟨read,h,_⟩ a b p
    rw [← h a,← h b,canonical_step p]

/-- A closing substitution may expose new redexes. A normalized open term
is reusable, but its substituted image must be normalized again. -/
theorem substitute {x y : Expr} (e : Normalizes x y) (σ : Sub)
    (h : SN (UK3.run σ x)) :
    ∃ sy : SN (UK3.run σ y), nf (UK3.run σ x) h = nf (UK3.run σ y) sy := by
  have p := e.1.reds.map (UK3.run σ) (fun r => r.run σ)
  have sy := h.reds p
  exact ⟨sy,normalUnique (nfSpec h) ⟨p.star.trans (nfSpec sy).1,(nfSpec sy).2⟩⟩

theorem link {s : Sub} {t y : Expr} (e : Normalizes (OneContext.place s t) y) (σ : Sub)
    (h : SN (OneContext.place (UK3.run σ ∘ s) t)) :
    ∃ sy : SN (UK3.run σ y),
      nf (OneContext.place (UK3.run σ ∘ s) t) h = nf (UK3.run σ y) sy := by
  rw [← OneContext.runPlace] at h
  simpa only [OneContext.runPlace] using substitute e σ h

variable {d : Kernel} {t ty : Expr}

abbrev placed (d : Kernel) (t : Expr) := d.module.scope.at_ (d.entry t)

/-- Recover a declarative judgement from the executable boundary. -/
theorem accepted (ok : d.accepts t ty = true) :
    ∃ u, OneContext.TermOK d.fams (OneContext.scope d.module.items) (d.entry t) (d.entry ty) u := by
  simp only [Kernel.accepts,Bool.and_eq_true] at ok
  have good := ok.2
  split at good
  · rename_i h _
    rw [d.module.eq] at h
    exact h.2.2
  · contradiction

/-- Open entries are allowed. Strong normalization applies in their context. -/
theorem terminates {u}
    (j : OneContext.TermOK d.fams (OneContext.scope d.module.items) (d.entry t) (d.entry ty) u) :
    SN (placed d t) := by
  have T := d.log.tabled.table.2
  unfold placed
  rw [d.module.eq]
  exact Param.rawSN T.ready (d.module.built.stands T).formed j.typed

/-- Total reference computation for OneContext. Placing every body may
expand shared definitions, so this need not be a fast execution strategy. -/
def result (ok : d.accepts t ty = true) : {r // Normalizes (placed d t) r} :=
  certified _ ((accepted ok).elim fun _ j => terminates j)

/-- Preservation follows from the path, independent of the normalizer. -/
theorem safe (ok : d.accepts t ty = true) {r : Expr} (h : Normalizes (placed d t) r) :
    Param.Types d.fams.sig d.module.scope.ctx r (placed d ty) ∧
    ∃ u, Param.Spends (Param.flat d.fams.sig) d.module.scope.ctx r u ∧
      Param.Budget (Param.frame d.fams.sig d.module.scope.ctx) u := by
  obtain ⟨_,j⟩ := accepted ok
  have p := h.1
  unfold placed at p ⊢
  rw [d.module.eq] at p ⊢
  obtain ⟨typed,_,u,sp,b⟩ := d.module.built.safe d.log.tabled.table.2 j p
  exact ⟨typed,u,sp,b⟩

/-- An observable tree, when one exists. Functions need an argument first. -/
def machine (d : Kernel) (t : Expr) (b : UK25.View) : Prop :=
  ∃ n v l, Machine.loadAt d.families n d.module.items (d.entry t) = .ok v ∧
    Machine.viewAt d.families l v = .ok b

def visible (d : Kernel) (r : Expr) (b : UK25.View) : Prop :=
  ∃ l, UK25.payload d.families l r = .ok b

structure Executes (d : Kernel) (t r : Expr) : Prop where
  normal : Normalizes (placed d t) r
  loads : ∃ v n, ∀ m ≥ n, Machine.loadAt d.families m d.module.items (d.entry t) = .ok v
  agrees : ∀ n w, Machine.answerAt n d.module.items (d.entry t) = .ok w → w = r
  shows : ∀ b, machine d t b ↔ visible d r b

theorem executes (whole : OneContext.Whole d.module.items) (ok : d.accepts t ty = true) :
    Executes d t (result ok).val := by
  obtain ⟨_,j⟩ := accepted ok
  obtain ⟨v,w,⟨n,h⟩,p,s,a,b⟩ := Machine.runs d.log.tabled.table.2 d.module.built whole j
  have nf := (result ok).property
  rw [← d.module.eq] at p
  have eq := irreducibleFixed nf.2 (Machine.meets nf.1 p s)
  rw [← eq] at a b
  refine ⟨nf,⟨v,n,h⟩,a,fun x => ⟨?_,?_⟩⟩
  · rintro ⟨m,y,l,ev,view⟩
    have same : y = v := Machine.Agree.load m n _ _ _ _ ev (h n (Nat.le_refl _))
    subst y
    exact ⟨l,(b l x).mp view⟩
  · rintro ⟨l,view⟩
    exact ⟨n,v,l,h n (Nat.le_refl _),(b l x).mpr view⟩

theorem executes_iff (whole : OneContext.Whole d.module.items) (ok : d.accepts t ty = true) (r) :
    Executes d t r ↔ Normalizes (placed d t) r := by
  refine ⟨Executes.normal,fun nf => ?_⟩
  rw [normalUnique nf (result ok).property]
  exact executes whole ok

theorem single_view {b c} (x : machine d t b) (y : machine d t c) : b = c := by
  obtain ⟨n,v,l,h,e⟩ := x
  obtain ⟨m,w,k,g,f⟩ := y
  cases Machine.Agree.load n m _ _ _ _ h g
  have u := Machine.keepsUpto (fun i => Machine.viewNext i v) (Nat.le_max_left l k) b e
  have z := Machine.keepsUpto (fun i => Machine.viewNext i v) (Nat.le_max_right l k) c f
  exact Except.ok.inj (u.symm.trans z)

variable {s : Param.Sig} {M : Marks} {all : List Module}
open Meaning (applyAt evalAt)

/-- The result type can be fixed before the source runs, even for dependent
applications. No type choice depends on the observation index. -/
theorem uniform {ws us A} (k : Suits s M all ws us A) :
    ∃ B, ∀ {h t N o}, (∀ K, At s M all K h t A) → applyAt all N h ws = some o →
      ∀ K, At s M all K o (us.foldl .app t) B := by
  induction k with
  | @nil A =>
    refine ⟨A,?_⟩
    intro h t N o a ap
    rw [applyNil] at ap
    cases ap
    exact a
  | @cons A k m X C u w ws us e sh j a _ ih =>
    obtain ⟨B,ih⟩ := ih
    refine ⟨B,?_⟩
    intro h t N o J ap
    have one : ∃ n₁ n₂ r, applyAt all n₁ h [w] = some r ∧ applyAt all n₂ r ws = some o := by
      rcases ((J 0).conv (.refl _) e.symm).ofPi with ⟨rfl,_⟩ | ⟨_,_,_,_,rfl⟩
      · rw [applyProof] at ap
        cases ap
        exact ⟨0,0,.proof,applyProof,applyProof⟩
      · obtain ⟨n₂,r,_,p,q⟩ := applySplit ap
        exact ⟨_,n₂,r,p,q⟩
    obtain ⟨n₁,n₂,r,p,q⟩ := one
    exact ih (fun K => ((J (K+cost n₁+1)).conv (.refl _) e.symm).app (Nat.lt_succ_self _) sh j (a _) p) q

/-- Evaluation and application are observations, not a shared clock. -/
def source (all : List Module) (m x : String) (p : Pos) (ws : List Meaning.Val)
    (o : Meaning.Val) := ∃ h n l,
  evalAt all n m [] (.name p x []) = some h ∧ applyAt all l h ws = some o

/-- A program proof and a matching entry are independent premises.
The result term is the same for all source runs and observation depths. -/
theorem common {ps : List Piece} (P : Certified d.fams.sig all ps)
    {θ c m v x f ws us} (vw : Joined ps θ c m v) (nm : Names v x f)
    (args : Suits d.fams.sig (marksOf ps) all ws us (θ.act f.ty))
    (entry : Ev (placed d t) (us.foldl .app (θ.act (.global f.key))))
    (whole : OneContext.Whole d.module.items) (ok : d.accepts t ty = true) :
    ∃ B, Executes d t (result ok).val ∧
      ∀ p o, source all m x p ws o →
        ∀ K, At d.fams.sig (marksOf ps) all K o (result ok).val B := by
  obtain ⟨B,go⟩ := uniform args
  have exec := executes whole ok
  refine ⟨B,exec,?_⟩
  rintro p o ⟨h,n,l,ev,ap⟩ K
  have rel := go (P.program.right P.declared P.closed vw nm ev) ap K
  have step : Ev (result ok).val (placed d t) := Even.of (eraseJoin exec.normal.1.join.symm)
  exact rel.conv (step.trans entry) (.refl _)

/-- With totality the source observation actually exists. -/
theorem common_total {ps : List Piece} (P : Certified d.fams.sig all ps)
    {θ c m v x f ws us} (vw : Joined ps θ c m v) (nm : Names v x f)
    (args : Suits d.fams.sig (marksOf ps) all ws us (θ.act f.ty))
    (entry : Ev (placed d t) (us.foldl .app (θ.act (.global f.key))))
    (whole : OneContext.Whole d.module.items) (ok : d.accepts t ty = true)
    (total : Total d.fams.sig (marksOf ps) all θ m x f ws.length) (p : Pos) :
    ∃ o B, source all m x p ws o ∧ Executes d t (result ok).val ∧
      ∀ K, At d.fams.sig (marksOf ps) all K o (result ok).val B := by
  obtain ⟨n,h,o,ev,ap,_⟩ := total args rfl p
  have src : source all m x p ws o := ⟨h,n,n,ev,ap⟩
  obtain ⟨B,exec,read⟩ := common P vw nm args entry whole ok
  exact ⟨o,B,src,exec,read p o src⟩

theorem single_source {m x p ws a b} (l : source all m x p ws a)
    (r : source all m x p ws b) : a = b := by
  obtain ⟨h,n,i,ev,ap⟩ := l
  obtain ⟨g,k,j,ev',ap'⟩ := r
  have same : h = g := Meaning.Runs.unique (all := all) (home := m)
    (vars := []) (e := .name p x []) ⟨n,ev⟩ ⟨k,ev'⟩
  subst g
  exact Option.some.inj ((applyUp (Nat.le_max_left i j) ap).symm.trans
    (applyUp (Nat.le_max_right i j) ap'))

/-! Compositional form. The same term carries typing, the interpretation of
a source value at every observation index, and a machine realization. -/
structure Realizes (d : Kernel) (M : Marks) (all : List Module) (A : Expr)
    (v : Meaning.Val) (t : Expr) (z : Machine.Value) : Prop where
  typed : Param.Types d.fams.sig [] t A
  reads : ∀ K, At d.fams.sig M all K v t A
  holds : Machine.Holds d.fams true z t

theorem realize_load (whole : OneContext.Whole d.module.items) (ok : d.accepts t ty = true)
    {v} (rel : ∀ K, At d.fams.sig M all K v (placed d t) (placed d ty)) :
    Machine.Runs (fun n => Machine.loadAt d.families n d.module.items (d.entry t))
      (Realizes d M all (placed d ty) v (placed d t)) := by
  obtain ⟨_,j⟩ := accepted ok
  obtain ⟨z,h,r⟩ := Machine.loadRuns d.log.tabled.table.2 d.module.built whole j
  refine ⟨z,⟨?_,rel,?_⟩,r⟩
  · have typed := j.typed
    rw [OneContext.wholeCtx whole] at typed
    unfold placed
    rw [d.module.eq]
    exact typed
  · unfold placed
    rw [d.module.eq]
    exact h

/-- The compositional rule also applies to a dependent result B[x].
An application in the source must finish; the machine will then give a
related value at every sufficiently large depth, with no shared clock. -/
theorem Realizes.apply {k m A B f x v w vf vx o}
    (fn : Realizes d M all (.pi k m A B) v f vf)
    (arg : Realizes d M all A w x vx)
    (sh : OneContext.Moves.Shut x)
    (done : Meaning.Comp.gives (applyAt all · v [w]) o) :
    Machine.Runs (fun n => Machine.enter (Machine.evalAt n) vf vx)
      (Realizes d M all (UK2.subst [x] B) o (.app f x)) := by
  obtain ⟨n,ap⟩ := done
  have T := d.log.tabled.table.2
  have j : Param.Types d.fams.sig [] (.app f x) (UK2.subst [x] B) :=
    .app fn.typed (.refl _) (.cons (by simpa using arg.typed) .nil)
  have sn := Param.rawSN T.ready .nil j
  have el := OneContext.Moves.El.of d.log.tabled.table.1 T.closed arg.typed
  obtain ⟨z,h,r⟩ := Machine.enterRuns T.ready.tidy (T := .app f x) (b := m)
    (fun t p => (Machine.allAt T.ready.tidy (sn.below.transGen.inv p)).1)
    j (.inl rfl) fn.holds arg.holds.less ⟨_,_,_,_,fn.typed,.refl _⟩
  exact ⟨z,⟨j,fun K => (fn.reads (K+cost n+1)).app (Nat.lt_succ_self _) sh el (arg.reads _) ap,h⟩,r⟩

theorem Realizes.observe {A v z} (h : Realizes d M all A v t z) :
    ∃ r, Normalizes t r ∧ (∀ K, At d.fams.sig M all K v r A) ∧
      ∀ l b, Machine.viewAt d.families l z = .ok b ↔ UK25.payload d.families l r = .ok b := by
  have sn := Param.rawSN d.log.tabled.table.2.ready .nil h.typed
  obtain ⟨p,q⟩ := reaches sn
  exact ⟨_,nfSpec sn,fun K => (h.reads K).conv (Even.of (eraseJoin p.join.symm)) (.refl _),
    fun l _ => Machine.shows l h.holds p q⟩

/-- Standalone proof-producing experiment for a named nullary function.
Only the normal form is returned at runtime. Failure is inconclusive. -/
def named? (d : Kernel) {ps : List Piece} (P : Certified d.fams.sig all ps) (m x : String) :
    Option {r : Expr // ∃ f : FnInfo, d.accepts (.global f.key) f.ty = true ∧
      Executes d (.global f.key) r ∧ ∃ o, source all m x {} [] o ∧
        (∀ K, At d.fams.sig (marksOf ps) all K o r (placed d f.ty)) ∧
        Machine.Runs (fun n => Machine.loadAt d.families n d.module.items (d.entry (.global f.key)))
          (Realizes d (marksOf ps) all (placed d f.ty) o (placed d (.global f.key)))} := do
  let ⟨(p,f),nm⟩ ← meant? ps m x
  let plan := Structural.findPlan all
  let ⟨S⟩ ← sure (Structural.structured all plan = true)
  let ⟨n,tot⟩ ← ofPlan? plan P.declared P.closed P.program S m x f nm
  let ⟨noArgs⟩ ← sure (n = 0)
  let ⟨allBodies⟩ ← sure (d.module.items.all (·.body.isSome) = true)
  let ⟨ok⟩ ← sure (d.accepts (.global f.key) f.ty = true)
  let ⟨entry⟩ ← even? (placed d (.global f.key)) (p.map.act (.global f.key))
  let ⟨tyEq⟩ ← even? (placed d f.ty) (p.map.act f.ty)
  some ⟨(result ok).val,by
    obtain ⟨v,vw,name⟩ := nm
    have whole : OneContext.Whole d.module.items := List.all_eq_true.mp allBodies
    obtain ⟨N,o,_,ev,_,_⟩ := tot.1 .nil noArgs.symm ({} : Pos)
    have rel := fun K => (P.program.right P.declared P.closed vw name ev K).conv entry tyEq
    have e := executes whole ok
    have step : Ev (result ok).val (placed d (.global f.key)) :=
      Even.of (eraseJoin e.normal.1.join.symm)
    exact ⟨f,ok,e,o,⟨o,N,0,ev,applyNil⟩,fun K => (rel K).conv step (.refl _),
      realize_load whole ok rel⟩⟩

end Yuta.Computation
