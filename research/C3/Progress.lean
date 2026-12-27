import research.C3.Coverage

namespace Yuta.Computation.Original
open Surface Reread UK3 Contracts
open UK2 hiding Val cost
open Meaning (Val evalAt applyAt Below)
open OneContext.Moves (Ev)
variable {a b : List Module} {m x : String} {ρ : Vars₀} {body : Syn}
  {P : Spec} {Q : Val → Spec}

/-- The precise obligation of closing over an arbitrary environment. -/
theorem closure_iff :
    Arrow a P Q (.fn m ρ [x] body) ↔
      ∀ v, P v → ∃ o, Meaning.Runs a m ((x,v)::ρ) body o ∧ Q v o := by
  constructor
  · intro h v hv
    obtain ⟨o,⟨n,ap⟩,post⟩ := h v hv
    cases n with
    | zero => cases ap
    | succ n =>
      dsimp only at ap
      rw [applyAt.eq_def] at ap
      dsimp only at ap
      obtain ⟨w,ev,eq⟩ := Option.bind_eq_some_iff.mp ap
      rw [applyNil] at eq
      cases eq
      exact ⟨_,⟨n,ev⟩,post⟩
  · intro h v hv
    obtain ⟨o,⟨n,ev⟩,post⟩ := h v hv
    refine ⟨o,⟨n+1,?_⟩,post⟩
    dsimp only at ev ⊢
    rw [applyAt.eq_def]; dsimp only
    rw [ev]; exact applyNil

theorem lambda {p q mode ann} (h : ∀ v, P v →
    ∃ o, Meaning.Runs a m ((x,v)::ρ) body o ∧ Q v o) :
    ∃ f, Meaning.Runs a m ρ (.lam p [.mk q mode x ann] body) f ∧ Arrow a P Q f :=
  ⟨_,⟨1,rfl⟩,closure_iff.mpr h⟩

/-- Relate an arbitrary closure at its function type. The body is proved
in the captured environment extended by the argument. No syntactic
restriction is imposed on the body. -/
theorem closureAt {s M t k u X B}
    (localProof : ∀ J v y, At s M a J v y X →
      ∃ o, Meaning.Runs a m ((x,v)::ρ) body o ∧
        At s M a J o (.app t y) (UK2.subst [y] B)) :
    ∀ K, At s M a K (.fn m ρ [x] body) t (.pi k u X B) := by
  intro K
  apply Direct.introFn
  intro J n v y o atV ap
  obtain ⟨w,ev,atW⟩ := localProof J v y atV
  have live : Arrow a (AtValue v) (fun _ => AtValue w) (.fn m ρ [x] body) :=
    closure_iff.mpr fun z hz => by
      cases (show z = v from hz)
      exact ⟨w,ev,rfl⟩
  obtain ⟨z,run,hz⟩ := live v rfl
  cases (show z = w from hz)
  cases returns_unique run ⟨n,ap⟩
  exact atW

theorem capture {y : String} {v : Val} (ne : y ≠ x) (p : Pos) :
    Arrow a P (fun _ => AtValue v) (.fn m ((y,v)::ρ) [x] (.name p y [])) := by
  apply closure_iff.mpr
  intro z _
  exact ⟨v,⟨1,by simp [evalAt,local_,List.lookup,beq_eq_false_iff_ne.mpr ne]⟩,rfl⟩

/-- Filling a missing declaration may introduce a value, but must not
redirect an existing resolution. This concerns the expanded source. -/
def Extends (a b : List Module) :=
  ∀ home name, Below (Meaning.body a home name) (Meaning.body b home name)

theorem Extends.steps (ext : Extends a b) : ∀ n, (∀ home vars e, Below (evalAt a n home vars e) (evalAt b n home vars e)) ∧
    ∀ f vs, Below (applyAt a n f vs) (applyAt b n f vs)
  | 0 => by
    refine ⟨fun _ _ _ _ h => by simp [evalAt] at h,fun f vs v h => ?_⟩
    cases vs <;> cases f <;> simp_all [applyAt]
  | n+1 => by
    obtain ⟨ev,ap⟩ := ext.steps n
    constructor
    · intro home vars e
      rw [evalAt.eq_def a (n+1),evalAt.eq_def b (n+1)]
      cases e with
      | name p x ts =>
        dsimp only
        split; exact .refl _
        split; exact .refl _
        split; exact .refl _
        exact .bind (ext home x) fun a => .bind (.refl _) fun b => by split; exact ev _ _ _; exact .refl _
      | call p f xs =>
        have xs' := fun ys => Below.mapM (ev home vars) ys
        cases f with
        | name q x ts =>
          dsimp only
          split; exact .refl _
          split; exact .refl _
          split; exact Below.bind (xs' xs) fun _ => .refl _
          split
          · exact Below.bind (.bind (ext home x) fun _ => .bind (.refl _) fun _ => by split; exact ev _ _ _; exact .refl _) fun _ => Below.bind (xs' xs) fun _ => ap _ _
          exact Below.bind (ev _ _ _) fun _ => Below.bind (xs' xs) fun _ => ap _ _
        | _ => exact Below.bind (ev _ _ _) fun _ => Below.bind (xs' xs) fun _ => ap _ _
      | tuple p a b => exact .bind (.refl _) fun _ => Below.bind (ev _ _ _) fun _ => Below.bind (ev _ _ _) fun _ => .refl _
      | bind p u q t x b => exact Below.bind (ev _ _ _) fun _ => .bind (.refl _) fun _ => ev _ _ _
      | cases p x eq arms => exact Below.bind (ev _ _ _) fun _ => .bind (.refl _) fun _ => ev _ _ _
      | rewrite p b e x => exact ev _ _ _
      | lam p ps b => dsimp only; split; exact ev _ _ _; exact .refl _
      | _ => exact .refl _
    · intro f vs
      rw [applyAt.eq_def a (n+1),applyAt.eq_def b (n+1)]
      cases vs with
      | nil => exact .refl _
      | cons v vs =>
        cases f with
        | fn home vars ps b =>
          dsimp only
          split
          · exact .refl _
          · exact Below.bind (ev _ _ _) fun _ => ap _ _
          · exact ap _ _
        | _ => exact .refl _

theorem Extends.source {p ws o} (ext : Extends a b)
    (h : source a m x p ws o) : source b m x p ws o := by
  obtain ⟨f,i,j,e,l⟩ := h
  exact ⟨f,i,j,(ext.steps i).1 _ _ _ _ e,(ext.steps j).2 _ _ _ l⟩

theorem Extends.returns {f v} (ext : Extends a b)
    (h : Returns a f v P) : Returns b f v P := by
  obtain ⟨o,⟨n,ev⟩,post⟩ := h
  exact ⟨o,⟨n,(ext.steps n).2 _ _ _ ev⟩,post⟩

/-- An open client forwarding a nullary call has exactly the obligations
of its supplier, with no bound on the supplier's evaluation depth. -/
theorem forward {p q r : Pos} {d : FnDecl} {o : Val}
    (lookup : Meaning.body a m "use_" = some (m,d)) (no : d.params = [])
    (defn : d.body = some (.call q (.name r "get" []) [])) :
    Meaning.Runs a m [] (.name p "use_" []) o ↔ Meaning.Runs a m [] (.name r "get" []) o := by
  have step (n : Nat) : evalAt a (n+2) m [] (.name p "use_" []) =
      evalAt a n m [] (.name r "get" []) := by
    rw [evalAt.eq_def]
    simp [local_,show isUpper "use_" = false by decide,lookup,defn,no]
    rw [evalAt.eq_def]
    simp [local_,special,show isUpper "get" = false by decide,applyNil]
  constructor
  · rintro ⟨n,ev⟩
    exact ⟨n,(step n).symm.trans (evalUp (Nat.le_add_right n 2) ev)⟩
  · rintro ⟨n,ev⟩
    exact ⟨n+2,(step n).trans ev⟩


def blocked? (a : List Module) (m : String) :
    Option (Shown (∀ p o, ¬ source a m "use_" p [] o)) := do
  let ⟨miss⟩ ← sure ((Meaning.body a m "get").isNone = true)
  match lookup : Meaning.body a m "use_" with
  | some (h,d) =>
    let ⟨same⟩ ← same? h m
    let ⟨no⟩ ← sure (d.params.isEmpty = true)
    match defn : d.body with
    | some (.call _ (.name _ "get" []) []) =>
      some ⟨by
        subst h
        rintro p o ⟨f,i,_,ev,_⟩
        exact C3.missing (Option.isNone_iff_eq_none.mp miss) (by decide) (by decide) _ _
          ((forward (p := p) lookup (List.isEmpty_iff.mp no) defn).mp ⟨i,ev⟩)⟩
    | _ => none
  | none => none

variable {w : World} {r : Root}

def Progress (w : World) (a : List Module) (r : Root) (n : Nat) :=
  ∀ A, signature w r = some A → ∀ ws xs,
    Suits w.env.kernel.fams.sig (marksOf (pieces w a)) a ws xs A →
    ws.length = n → ∀ p, ∃ o, source a r.home r.name p ws o

theorem changeType {s M ws xs A B} (args : Suits s M a ws xs A)
    (e : Ev B A) : Suits s M a ws xs B := by
  cases args with
  | nil => exact .nil
  | cons ty sh el atW rest => exact .cons (e.trans ty) sh el atW rest

/-- Use the plan for the actual full source. In particular there is no
replacement of law bodies to obtain a structural plan. -/
def Scheduled (a : List Module) (plan : Structural.Plan) (r : Root) :=
  ∃ m d b rank i, Meaning.body a r.home r.name = some (m,d) ∧
    d.body = some b ∧ plan m d.name = some (rank,i)

def scheduled? (a : List Module) (plan : Structural.Plan) (r : Root) :
    Option (Shown (Scheduled a plan r)) :=
  match hb : Meaning.body a r.home r.name with
  | none => none
  | some (m,d) => match db : d.body, hp : plan m d.name with
    | some b, some (rank,i) => some ⟨m,d,b,rank,i,hb,db,hp⟩
    | _,_ => none

def Preserves (w : World) (a : List Module) (r : Root) (n : Nat) :=
  let d := w.env.kernel
  let marks := marksOf (pieces w a)
  let head := Expr.global r.target
  ∃ A, signature w r = some A ∧ ∀ ws (xs : List Expr),
    Suits d.fams.sig marks a ws (xs.map (placed d)) A → ws.length = n →
    ∃ B, ∀ p, ∃ o, source a r.home r.name p ws o ∧
      (∀ K, At d.fams.sig marks a K o (placed d (xs.foldl .app head)) B) ∧
      ∀ ty, Ev (placed d ty) B → d.accepts (xs.foldl .app head) ty = true →
        Machine.Runs (fun i => Machine.loadAt d.families i d.module.items
          (d.entry (xs.foldl .app head)))
          (Realizes d marks a (placed d ty) o (placed d (xs.foldl .app head)))

theorem Covered.preserve {n} (c : Covered w a) (member : r ∈ entries w a)
    (progress : Progress w a r n) : Preserves w a r n := by
  obtain ⟨A,sig,calls⟩ := c.allCalls member
  refine ⟨A,sig,?_⟩
  intro ws xs args len
  obtain ⟨B,rel⟩ := calls ws xs args
  refine ⟨B,?_⟩
  intro p
  obtain ⟨o,ev⟩ := progress _ sig _ _ args len p
  exact ⟨o,ev,rel p o ev⟩

def arity (a : List Module) (r : Root) :=
  (Meaning.body a r.home r.name).map fun (_,g) => g.params.length

def AllEntries (w : World) (a : List Module) :=
  ∀ r ∈ entries w a, ∃ n, arity a r = some n ∧ Preserves w a r n

def all? {prepare input} (c : CheckedWorld prepare input) :
    Option (Shown (∃ a, c.world.written input = .ok a ∧ AllEntries c.world a)) := do
  match written : c.world.written input with
  | .error _ => none
  | .ok a =>
    let w := c.world
    let ⟨covered⟩ ← cover? c
    let ⟨cert⟩ ← Reread.certify w.env.kernel (parts w a) a
    let plan := Structural.findPlan a
    let ⟨valid⟩ ← sure (Structural.structured a plan = true)
    let ⟨ps⟩ ← every (P := Scheduled a plan) (entries w a) fun r _ => scheduled? a plan r
    some ⟨by
      obtain ⟨_,written',cov⟩ := covered
      cases Except.ok.inj (written'.symm.trans written)
      refine ⟨_,written,?_⟩
      intro r mem
      obtain ⟨m,d,b,rank,i,hb,db,hp⟩ := ps r mem
      obtain ⟨p,f,v,joined,names,_,sig,_,_,ty⟩ := cov.resolves _ mem
      refine ⟨d.params.length,by simp [arity,hb],cov.preserve mem ?_⟩
      intro A found ws xs suits len pos
      cases Option.some.inj (sig.symm.trans found)
      obtain ⟨j,h,o,ev,ap⟩ := cert.program.halts cert.declared cert.closed valid joined names
        hb db hp (changeType suits ty.symm) len pos
      exact ⟨o,h,j,j,ev,ap⟩⟩

/-- The unqualified conjecture, including open Specs. -/
def Unconditional (prepare : Builder) :=
  ∀ input (c : CheckedWorld prepare input), ∃ a,
    c.world.written input = .ok a ∧ AllEntries c.world a

theorem notAll {a : List Module} {w : World} {r : Root}
    (listed : r ∈ entries w a) (empty : arity a r = some 0)
    (stuck : ∀ p o, ¬ source a r.home r.name p [] o) : ¬ AllEntries w a := by
  intro all
  obtain ⟨n,len,A,_,total⟩ := all r listed
  cases Option.some.inj (empty.symm.trans len)
  obtain ⟨_,go⟩ := total [] [] .nil rfl
  obtain ⟨o,ev,_⟩ := go {}
  exact stuck _ o ev

/-- A positive witness to failure, independent of the structural planner
and independent of any bound used by an evaluator. -/
def counter? (prepare : Builder) (input : List Module) (home : String) :
    Option (Shown (¬ Unconditional prepare)) := do
  let .ok checked := Surface.certify prepare input | none
  let c := release checked
  match written : c.world.written input with
  | .error _ => none
  | .ok a =>
    let ⟨blocked⟩ ← blocked? a home
    let ⟨member⟩ ← sure (∃ r ∈ entries c.world a,
      r.home = home ∧ r.name = "use_" ∧ arity a r = some 0)
    some ⟨by
      intro claim
      obtain ⟨b,e,all⟩ := claim input c
      cases Except.ok.inj (written.symm.trans e)
      obtain ⟨r,h,m,x,len⟩ := member
      exact notAll h len (by rw [m,x]; exact blocked) all⟩

/-- A result established before linking still realizes the linked machine
call, provided the original resolutions survive and the linked translation
has a comparison proof. No rerun of the original expression is required. -/
theorem Covered.afterLink (c : Covered w b) (ext : Extends a b)
    (member : r ∈ entries w b) {ws A p o} {xs : List Expr}
    (sig : signature w r = some A)
    (args : Suits w.env.kernel.fams.sig (marksOf (pieces w b)) b ws
      (xs.map (placed w.env.kernel)) A)
    (prior : source a r.home r.name p ws o) :
    let d := w.env.kernel
    let t := xs.foldl Expr.app (.global r.target)
    ∃ B, source b r.home r.name p ws o ∧
      (∀ K, At d.fams.sig (marksOf (pieces w b)) b K o (placed d t) B) ∧
      ∀ ty, Ev (placed d ty) B → d.accepts t ty = true →
        Machine.Runs (fun i => Machine.loadAt d.families i d.module.items (d.entry t))
          (Realizes d (marksOf (pieces w b)) b (placed d ty) o (placed d t)) := by
  obtain ⟨_,eq,calls⟩ := c.allCalls member
  cases Option.some.inj (sig.symm.trans eq)
  obtain ⟨B,go⟩ := calls ws xs args
  exact ⟨B,ext.source prior,go p o (ext.source prior)⟩
end Yuta.Computation.Original
