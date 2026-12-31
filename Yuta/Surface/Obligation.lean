import Yuta.Surface.Reopen

namespace Yuta.Admission
open Yuta.Term Yuta.Metatheory Yuta.Typing
variable {D : Fams} {S : Scope} {t a : Expr}

/-- None denotes a checked query. A declaration has its own consumption mode. -/
def SiteOK (D : Fams) (S : Scope) (t a : Expr) : Option YutaUsage.Grant → Prop
  | none => CheckedTerm D S t a
  | some m => ItemOK D S ⟨m,a,some t⟩

/-- A local equality of types. All non-conversion premises must already hold. -/
structure Gap (D : Fams) (S : Scope) (t a : Expr) (site : Option YutaUsage.Grant) where
  inferred : Expr
  typed : Types D.sig S.ctx (S.at_ t) inferred
  formed : TypeOf D.sig S.ctx inferred
  annotation : TypeOf D.sig S.ctx (S.at_ a)
  missing : ¬ Join inferred (S.at_ a)
  finish : ∀ {s h}, Moved D s S.ctx h →
    Types D.sig h ((S.map s h).at_ t) ((S.map s h).at_ a) → SiteOK D (S.map s h) t a site

variable {site : Option YutaUsage.Grant}

def Gap.expected (_ : Gap D S t a site) := S.at_ a

def Gap.requires (g : Gap D S t a site) (s : Sub) :=
  Join (run s g.inferred) (run s (S.at_ a))

private theorem siteTyped (j : SiteOK D S t a site) :
    Types D.sig S.ctx (S.at_ t) (S.at_ a) := by
  cases site with
  | none => exact j.2.2.choose_spec.typed
  | some m => exact (j.body t rfl).1

theorem Gap.blocked (g : Gap D S t a site) : ¬ SiteOK D S t a site :=
  fun j => g.missing (typeUnique g.typed (siteTyped j))

theorem Gap.exact (g : Gap D S t a site) (ok : Ready D.sig) {s h} (μ : Moved D s S.ctx h) :
    g.requires s ↔ SiteOK D (S.map s h) t a site := by
  have j := substitution ok.tidy g.typed μ.typed
  constructor
  · intro e
    apply g.finish μ
    rw [atMap,atMap]
    exact j.conv e
  · intro r
    have u := siteTyped r
    rw [atMap,atMap] at u
    exact typeUnique j u

/-- Test the obligation under a proposed substitution using the existing conversion decision. -/
def Gap.check (g : Gap D S t a site) (ok : Ready D.sig) {s h} (μ : Moved D s S.ctx h) :
    Decidable (g.requires s) :=
  let j := substitution ok.tidy g.typed μ.typed
  match against ok μ.formed (moveType ok μ g.annotation)
      (.yes _ j (moveType ok μ g.formed)) with
  | .isTrue r => .isTrue (typeUnique j r)
  | .isFalse bad => .isFalse fun e => bad (j.conv e)

def gap? (ok : Ready D.sig) (k : Known D S) (t a : Expr) (site : Option YutaUsage.Grant) :
    Option (Gap D S t a site) := do
  let .isTrue ty := typeR ok k a | none
  let .yes w := sharedWalk ok k t | none
  let .isFalse bad := against ok k.formed ty.1 w.ans | none
  have j : Types D.sig S.ctx (S.at_ t) w.ty := w.eq ▸ w.typed
  have miss : ¬ Join w.ty (S.at_ a) := fun e => bad (w.typed.conv e)
  match es : site with
  | none =>
    let .isTrue use := (w.use true).satisfies (test := Budget S.frame)
      (fun c => budgetR S.frame c.den) | none
    return ⟨w.ty,j,w.formed,ty.1,miss,by
      intro s h μ r
      rw [es]
      obtain ⟨u,ad,b⟩ := use
      obtain ⟨v,sh⟩ := ty.2
      exact ⟨by rw [atMap]; exact moveType ok μ ty.1,
        ⟨v,sh.move ok ⟨_,ty.1.choose_spec⟩ μ⟩,u,r,ad.move ok ⟨_,j⟩ μ,b⟩⟩
  | some m =>
    let .isTrue gives := givesAt ok k.formed m w.eq ⟨_,w.typed⟩ | none
    let .isTrue use := (w.use m.consumes).satisfies
      (test := fun u => m.consumes = true → Reusable S.frame u)
      (fun c => Yuta.Admission.whenR fun _ => reusableR S.frame c) | none
    return ⟨w.ty,j,w.formed,ty.1,miss,by
      intro s h μ r
      rw [es]
      obtain ⟨u,ad,b⟩ := use
      obtain ⟨v,sh⟩ := ty.2
      refine ⟨?_,⟨v,sh.move ok ⟨_,ty.1.choose_spec⟩ μ⟩,?_⟩
      · change TypeOf _ _ ((S.map s h).at_ a)
        rw [atMap]; exact moveType ok μ ty.1
      · intro x eq
        have ex : t = x := Option.some.inj eq
        subst x
        exact ⟨r,by rw [atMap]; exact gives.sub μ,u,ad.move ok ⟨_,j⟩ μ,b⟩⟩

/-- The target is either the query itself or the first blocked definition.
The remaining declarations after a blocked definition have not been checked. -/
structure Requirement (D : Fams) (base : List Item) (mode : YutaUsage.Grant)
    (ty : Expr) (late : List Item) (query expected : Expr) where
  before : List Item
  body : Expr
  target : Expr
  kind : Option YutaUsage.Grant
  location : match kind with
    | none => before = late ∧ body = query ∧ target = expected
    | some m => ∃ rest, late = rest ++ ⟨m,target,some body⟩ :: before
  built : Built D (before ++ ⟨mode,ty,none⟩ :: base)
  gap : Gap D (scope (before ++ ⟨mode,ty,none⟩ :: base)) body target kind

variable {base late : List Item} {mode : YutaUsage.Grant} {ty v : Expr}

def requirementAt? (T : Table D) (late base : List Item) (mode : YutaUsage.Grant) (ty v t a : Expr)
    (b : Built D (late ++ ⟨mode,ty,some v⟩ :: base)) :
    Option (Requirement D base mode ty late t a) := do
  match replayAt T late base mode ty v b with
  | .yes p k =>
    let g ← gap? T.ready k t a none
    return ⟨late,t,a,none,⟨rfl,rfl,rfl⟩,p,g⟩
  | .no _ f =>
    match e : f.item.body with
    | none => none
    | some x =>
      let g ← gap? T.ready f.known x f.item.ty (some f.item.mode)
      return ⟨f.before,x,f.item.ty,some f.item.mode,⟨f.after,by rw [← e]; exact f.cut⟩,f.built,g⟩

theorem Requirement.specialize (r : Requirement D base mode ty late t a) (T : Table D)
    (ok : ItemOK D (scope base) ⟨mode,ty,some v⟩) :
    let S := scope (r.before ++ ⟨mode,ty,none⟩ :: base)
    let U := scope (r.before ++ ⟨mode,ty,some v⟩ :: base)
    ∃ s, Moved D s S.ctx U.ctx ∧ S.map s U.ctx = U ∧
      (r.gap.requires s ↔ SiteOK D U r.body r.target r.kind) := by
  have aux : ∀ U, Follows D (scope (r.before ++ ⟨mode,ty,none⟩ :: base)) U →
      ∃ s, Moved D s (scope (r.before ++ ⟨mode,ty,none⟩ :: base)).ctx U.ctx ∧
        (scope (r.before ++ ⟨mode,ty,none⟩ :: base)).map s U.ctx = U ∧
        (r.gap.requires s ↔ SiteOK D U r.body r.target r.kind) := by
    intro U f
    cases f with
    | mk μ => exact ⟨_,μ,rfl,r.gap.exact T.ready μ⟩
  exact aux _ (r.built.fill T ok).2


/-- Every accepted replacement discharges the generated obligation,
including the original body if the original query was checked. -/
theorem Requirement.realization (r : Requirement D base mode ty late t a) (T : Table D)
    (j : Reopens D (late ++ ⟨mode,ty,some v⟩ :: base) t a) :
    ∃ s, Moved D s (scope (r.before ++ ⟨mode,ty,none⟩ :: base)).ctx
      (scope (r.before ++ ⟨mode,ty,some v⟩ :: base)).ctx ∧
      (scope (r.before ++ ⟨mode,ty,none⟩ :: base)).map s
        (scope (r.before ++ ⟨mode,ty,some v⟩ :: base)).ctx =
        scope (r.before ++ ⟨mode,ty,some v⟩ :: base) ∧ r.gap.requires s := by
  have drop : ∀ (ys zs : List Item), Built D (ys ++ zs) → Built D zs := by
    intro ys zs
    induction ys with
    | nil => exact id
    | cons _ _ ih => intro b; cases b; exact ih (by assumption)
  have prev := drop late _ j.1
  have ok : ItemOK D (scope base) ⟨mode,ty,some v⟩ := by cases prev; assumption
  obtain ⟨s,μ,eq,iff⟩ := r.specialize T ok
  refine ⟨s,μ,eq,iff.mpr ?_⟩
  have loc := r.location
  cases e : r.kind <;> rw [e] at loc
  · obtain ⟨p,q,w⟩ := loc
    rw [p,q,w]
    exact j.2
  · obtain ⟨rest,p⟩ := loc
    have b := j.1
    rw [p,List.append_assoc,List.cons_append] at b
    have h := drop rest _ b
    cases h
    exact by assumption

theorem Requirement.necessary (r : Requirement D base mode ty late t a) (T : Table D)
    (j : Reopens D (late ++ ⟨mode,ty,some v⟩ :: base) t a) :
    ∃ s, Moved D s (scope (r.before ++ ⟨mode,ty,none⟩ :: base)).ctx
      (scope (r.before ++ ⟨mode,ty,some v⟩ :: base)).ctx ∧ r.gap.requires s := by
  obtain ⟨s,μ,_,h⟩ := r.realization T j
  exact ⟨s,μ,h⟩

end Yuta.Admission

namespace Surface.Kernel
open Yuta.Term Yuta.Admission

structure Diagnostic (d : Kernel) (name : String) (t a : Expr) where
  late : List Item
  base : List Item
  mode : YutaUsage.Grant
  ty : Expr
  value : Expr
  named : d.look name 0 = .var late.length
  original : d.module.items = late ++ ⟨mode,ty,some value⟩ :: base
  accepted : d.accepts t a = true
  obligation : Requirement d.fams base mode ty late (d.entry t) (d.entry a)

/-- Only report a conversion lost by opening an originally accepted query. -/
def diagnose? (d : Kernel) (name : String) (t a : Expr) : Option (Diagnostic d name t a) := do
  if h : d.accepts t a then
    d.withDefinition name fun late xs m A v named eq => do
      let r ← requirementAt? d.log.tabled.table.2 late xs m A v (d.entry t) (d.entry a)
        (eq ▸ d.module.built)
      return ⟨_,_,_,_,_,named,eq,h,r⟩
  else none

theorem Diagnostic.original_satisfies {d : Kernel} {name : String} {t a : Expr}
    (r : Diagnostic d name t a) :
    ∃ s, Moved d.fams s
        (Yuta.Admission.scope (r.obligation.before ++ ⟨r.mode,r.ty,none⟩ :: r.base)).ctx
        (Yuta.Admission.scope (r.obligation.before ++ ⟨r.mode,r.ty,some r.value⟩ :: r.base)).ctx ∧
      r.obligation.gap.requires s := by
  apply r.obligation.necessary d.log.tabled.table.2
  rw [← r.original]
  exact ⟨d.module.built,by rw [← d.module.eq]; exact ((d.accepts_iff t a).mp r.accepted).2⟩

end Surface.Kernel
