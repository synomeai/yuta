import Yuta.Kernel_FamilyDecision

open Yuta.Typing (MayShare TypesWith Listed)
open Yuta.Typing.Ordered (asSig)

namespace Yuta.Decision.Total
open Yuta.Term Yuta.Metatheory

def BodyOK (d : Env) (a t : Expr) :=
  TypesWith Listed (asSig d) [] t a ∧ ∃ u, Allow d [] true t u ∧ CapturesOnlyReusable d.globals u

def GlobalOK (d : Env) (e : Entry) :=
  Delta.Fresh d.globals e.name ∧ fixedAt 0 e.binding.ty = true ∧
  TypeOf d [] e.binding.ty ∧ MayShare (TypesWith Listed (asSig d)) (Shareable d.data) [] e.binding ∧
  (∃ u, Allow d [] false e.binding.ty u) ∧
  ∃ t, e.source = .definition t ∧ BodyOK d e.binding.ty t

variable {d : Env} {e : Entry}

/-- A body gives its type and its demand to one walk. -/
def bodyR (v : Ready d) {a : Expr} (ty : TypeOf d [] a) (t : Expr) : Decidable (BodyOK d a t) :=
  @decidable_of_iff _ _ (by
    simp only [require,BodyOK,and_assoc,exists_and_left]
    rw [v.toBasis.judgments])
    (Via.satisfies (claimR v .nil ty true t) (test := CapturesOnlyReusable d.globals) fun _ => by unfold CapturesOnlyReusable; infer_instance)

def sourceR (v : Ready d) {a : Expr} (ty : TypeOf d [] a) (s : Source) :
    Decidable (∃ t, s = .definition t ∧ BodyOK d a t) := by
  cases s with
  | external | moduleInput => exact .isFalse (by simp)
  | definition t =>
    simp only [Source.definition.injEq,exists_eq_left']
    exact bodyR v ty t

def globalR (v : Ready d) (e : Entry) : Decidable (GlobalOK d e) :=
  both (allR (P := fun a : Entry => a.name ≠ e.name) (fun _ => inferInstance) d.globals) fun _ =>
  both inferInstance fun _ =>
  @decidable_of_iff _ _ ⟨fun ⟨⟨⟨ty,u⟩,s⟩,b⟩ => ⟨ty,s,u,b⟩,fun ⟨ty,s,u,b⟩ => ⟨⟨⟨ty,u⟩,s⟩,b⟩⟩
    (both (binderR v .nil e.binding) fun h => sourceR v h.1.1 e.source)

theorem GlobalOK.extend (h : GlobalOK d e) (v : Foundation d) : Foundation (Incremental.push d e) := by
  obtain ⟨fresh,fix,ty,_,_,_,src,j,_⟩ := h
  exact globalStep v src fresh fix ty j

def dataFor : Typing.Ordered.Entries → List String
  | [] => []
  | (k,b,_)::fs => if b then k::dataFor fs else dataFor fs

def prefixEnv (fs : Typing.Ordered.Entries) (es : List Entry := []) : Env := ⟨fs,es,dataFor fs⟩

-- Lists are stored newest first. The tail must be proved before the head.
def Families : Typing.Ordered.Entries → Prop
  | [] => True
  | (k,b,f)::fs => Families fs ∧ FamilyOK (prefixEnv fs) k b f

def Entries (fs : Typing.Ordered.Entries) : List Entry → Prop
  | [] => Families fs
  | a::es => Entries fs es ∧ GlobalOK (prefixEnv fs es) a

def Built (d : Env) := d.data = dataFor d.families ∧ Entries d.families d.globals

theorem Families.foundation {fs} (v : Families fs) : Foundation (prefixEnv fs) := by
  induction fs with
  | nil => exact start
  | cons z fs ih =>
    obtain ⟨k,b,f⟩ := z
    exact v.2.extend (ih v.1)

theorem Entries.foundation {fs es} (v : Entries fs es) : Foundation (prefixEnv fs es) := by
  induction es with
  | nil => exact Families.foundation v
  | cons a es ih => exact v.2.extend (ih v.1)

theorem Built.foundation (v : Built d) : Foundation d := by
  obtain ⟨fs,es,data⟩ := d
  change data = dataFor fs ∧ Entries fs es at v
  obtain ⟨rfl,h⟩ := v
  exact Entries.foundation h

def familiesR : (fs : Typing.Ordered.Entries) → Decidable (Families fs)
  | [] => .isTrue trivial
  | (k,b,f)::fs => both (familiesR fs) fun v => familyR v.foundation k b f

def entriesR (fs : Typing.Ordered.Entries) : (es : List Entry) → Decidable (Entries fs es)
  | [] => familiesR fs
  | a::es => both (entriesR fs es) fun v => globalR v.foundation.ready a

def build (d : Env) : Decidable (Built d) :=
  both inferInstance fun _ => entriesR d.families d.globals

def audit (d : Env) : Bool := @decide _ (build d)

theorem audit_iff (d : Env) : audit d = true ↔ Built d :=
  @decide_eq_true_iff _ (build d)

def accepts (d : Env) (q : Request) (t : Expr) : Bool :=
  @decide _ (both (build d) fun h => decideRequest h.foundation.ready q t)

theorem accepts_iff (d : Env) (q : Request) (t : Expr) :
    accepts d q t = true ↔ Built d ∧ RequestOK d q t :=
  @decide_eq_true_iff _ (both (build d) fun h => decideRequest h.foundation.ready q t)

theorem sound {q t} (h : accepts d q t = true) :
    SN t ∧ SN (expanded d t) ∧ Yuta.Typing.Types (asSig d) q.ctx t q.expected ∧
    ∃ u, Spends d q.ctx t u ∧ InBudget (resources d q.ctx) u := by
  obtain ⟨v,u,⟨w,_,j,_,_,a⟩,b⟩ := (accepts_iff _ _ _).mp h
  have base := v.foundation
  exact ⟨base.ready.strong w j,base.expandedSN w j,base.ready.toBasis.judgments ▸ j,u,spends a,b⟩

theorem agreesOnSharedEnvs (v : Built d) (ok : d.audit true = .ok ()) (q : Request) (t : Expr) :
    accepts d q t = accept d q t := by
  apply Bool.eq_iff_iff.mpr
  simp only [accepts_iff,accept_iff,Admits,v,ok,auditSound ok,true_and]

#print axioms audit_iff
#print axioms accepts_iff
#print axioms sound
#print axioms agreesOnSharedEnvs

theorem builtEmpty : Built {} := ⟨rfl,trivial⟩

theorem extendGlobal_iff (d : Env) (e : Entry) :
    Built (Incremental.push d e) ↔ Built d ∧ GlobalOK d e := by
  rcases d with ⟨fs,es,data⟩
  change (data = dataFor fs ∧ Entries fs es ∧ GlobalOK (prefixEnv fs es) e) ↔
    (data = dataFor fs ∧ Entries fs es) ∧ _
  constructor
  · rintro ⟨rfl,h,k⟩; exact ⟨⟨rfl,h⟩,k⟩
  · rintro ⟨⟨rfl,h⟩,k⟩; exact ⟨rfl,h,k⟩

theorem extendFamily_iff (h : Built d) (no : d.globals = []) (k : String) (b : Bool) (f : Family) :
    Built (pushFamily d k b f) ↔ FamilyOK d k b f := by
  rcases d with ⟨fs,es,data⟩
  change es = [] at no
  subst es
  change data = dataFor fs ∧ Families fs at h
  obtain ⟨rfl,old⟩ := h
  exact ⟨fun v => v.2.2,fun v => ⟨rfl,old,v⟩⟩

/-- A prefix carries its evidence in Prop, erased by the compiler. -/
abbrev Checked := {d : Env // Built d}
def empty : Checked := ⟨{},builtEmpty⟩

def addFamily (p : Checked) (k : String) (b : Bool) (f : Family) : Option Checked :=
  match familyR p.property.foundation k b f with
  | .isTrue h => some ⟨pushFamily p.val k b f,(extendFamily_iff p.property h.1 k b f).mpr h⟩
  | .isFalse _ => none

def addGlobal (p : Checked) (e : Entry) : Option Checked :=
  match globalR p.property.foundation.ready e with
  | .isTrue h => some ⟨Incremental.push p.val e,(extendGlobal_iff _ _).mpr ⟨p.property,h⟩⟩
  | .isFalse _ => none

theorem addFamily_iff (p : Checked) (k : String) (b : Bool) (f : Family) :
    (addFamily p k b f).isSome = true ↔ FamilyOK p.val k b f := by
  unfold addFamily
  cases familyR p.property.foundation k b f <;> simp_all

theorem addGlobal_iff (p : Checked) (e : Entry) :
    (addGlobal p e).isSome = true ↔ GlobalOK p.val e := by
  unfold addGlobal
  cases globalR p.property.foundation.ready e <;> simp_all

def checkIn (p : Checked) (q : Request) (t : Expr) :=
  @decide _ (decideRequest p.property.foundation.ready q t)

theorem checkIn_iff (p : Checked) (q : Request) (t : Expr) :
    checkIn p q t = true ↔ accepts p.val q t = true := by
  rw [accepts_iff,and_iff_right p.property]
  exact @decide_eq_true_iff _ (decideRequest p.property.foundation.ready q t)

#print axioms addGlobal_iff
#print axioms addFamily_iff
#print axioms checkIn_iff
end Yuta.Decision.Total

namespace Yuta.Decision.Total
open Yuta.Term Yuta.Metatheory
variable {d : Env} {t a : Expr}

theorem canonicalResult (h : accepts d ⟨[],a⟩ t = true) :
    ∃ u, Star (expanded d t) u ∧ normal u = true ∧
      Canonical.Value {d with globals := []} (expanded d a) u := by
  obtain ⟨v,_,⟨_,_,j,_⟩,_⟩ := (accepts_iff _ _ _).mp h
  obtain ⟨red,f⟩ := reaches (sound h).2.1
  have j' := multiType v.foundation.erased (v.foundation.translate j) red
  have n := resolvedNormal f (Delta.noGlobals j' rfl)
  exact ⟨_,red,n,Canonical.value j' n⟩

theorem noEmpty {key ix} {f : Family} (found : family d key = .ok f) (none : f.rows = []) :
    accepts d ⟨[],.fam key ix⟩ t = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨_,_,_,v⟩ := canonicalResult h
  simp only [expanded,expand] at v
  exact v.notEmpty found none

#print axioms canonicalResult
#print axioms noEmpty
end Yuta.Decision.Total

namespace Yuta.Decision.Total
open Yuta.Term Yuta.Metatheory

private theorem dataClaims {fs : Typing.Ordered.Entries} (r : Registered fs) (k : String) :
    k ∈ dataFor fs ↔ ∃ f, fs.lookup k = some (true,f) := by
  induction fs with
  | nil => simp [dataFor]
  | cons x fs ih =>
    obtain ⟨key,b,f⟩ := x
    obtain ⟨reg,fresh,_⟩ := r
    by_cases eq : k = key
    · subst key
      have no : k ∉ dataFor fs := by rw [ih reg,fresh]; simp
      cases b <;> simp [dataFor,no]
    · have ne := beq_eq_false_iff_ne.mpr eq
      cases b <;> simp [dataFor,List.lookup_cons,ne,eq,ih reg]

theorem Built.dataExact {d : Env} (v : Built d) (k : String) :
    k ∈ d.data ↔ ∃ f, d.families.lookup k = some (true,f) := by
  rw [v.1]
  exact dataClaims v.foundation.reg k

theorem Built.dataUnique {d : Env} (v : Built d) : d.data.Nodup := by
  rw [v.1]
  have reg := v.foundation.reg
  generalize d.families = fs at reg ⊢
  induction fs with
  | nil => exact .nil
  | cons z fs ih =>
    obtain ⟨k,b,f⟩ := z
    obtain ⟨r,no,_⟩ := reg
    have fresh : k ∉ dataFor fs := by rw [dataClaims r,no]; simp
    cases b <;> simp [dataFor,fresh,ih r]

theorem Built.globalUnique {d : Env} (v : Built d) : (d.globals.map Entry.name).Nodup := by
  have h := v.2
  generalize d.globals = es at h ⊢
  induction es with
  | nil => exact .nil
  | cons a es ih =>
    rw [List.map_cons,List.nodup_cons]
    refine ⟨?_,ih h.1⟩
    intro m
    obtain ⟨z,u,e⟩ := List.mem_map.mp m
    exact h.2.1 z u e

#print axioms Built.dataExact
#print axioms Built.dataUnique
#print axioms Built.globalUnique
end Yuta.Decision.Total

namespace Yuta.Decision.Total
open Yuta.Term Yuta.Metatheory
variable {d : Env}

private theorem storage {k xs g fs} (r : RowOK d k true xs g fs)
    {a : Binder} (m : Field.stored a ∈ fs) (paid : a.mode ≠ .index) :
    ∃ n, Star a.ty n ∧ StableForm n ∧ Shareable d.data n := by
  induction fs generalizing g with
  | nil => contradiction
  | cons z fs ih =>
    rcases List.mem_cons.mp m with eq|later
    · subst z
      obtain ⟨n,⟨_,_,path,stable⟩,share⟩ := r.1.2.2 rfl paid
      exact ⟨n,path,stable,share⟩
    · exact ih r.2.2 later

theorem Families.registry {fs} (h : Families fs) : Registry fs (dataFor fs) := by
  induction fs with
  | nil => exact .empty
  | cons a fs ih =>
    obtain ⟨k,b,f⟩ := a
    cases b with
    | false => exact .opaque (ih h.1)
    | true =>
      apply Registry.data (ih h.1)
      intro b m paid
      obtain ⟨r,u,t⟩ := List.mem_flatMap.mp m
      exact storage (h.2.2.2.2.2 r u) t paid

theorem Entries.valid {fs es} (h : Entries fs es) : ValidEnv (prefixEnv fs es) := by
  refine ⟨scope_iff.mp h.foundation.scopeOK,h.foundation.reg,?_,?_⟩
  · change Registry fs (dataFor fs)
    induction es with
    | nil => exact Families.registry h
    | cons a es ih => exact ih h.1
  · change Definitions (prefixEnv fs) es
    induction es with
    | nil => exact .empty
    | cons a es ih =>
      obtain ⟨prev,fr,_,ty,share,_,t,src,j,u,al,cap⟩ := h
      refine .define (ih prev) fr src ty j ?_ ⟨u,spends al,cap⟩
      · exact MayShare.evidence share

theorem Built.valid (v : Built d) : ValidEnv d := by
  obtain ⟨fs,es,data⟩ := d
  change data = dataFor fs ∧ Entries fs es at v
  obtain ⟨rfl,h⟩ := v
  exact Entries.valid h

theorem accepts_admits (d : Env) (q : Request) (t : Expr) :
    accepts d q t = true ↔ Built d ∧ Admits d q t := by
  rw [accepts_iff]
  exact ⟨fun ⟨v,h⟩ => ⟨v,v.valid,h⟩,fun ⟨v,h⟩ => ⟨v,h.2⟩⟩

#print axioms Built.valid
#print axioms accepts_admits
end Yuta.Decision.Total

namespace Yuta.Decision.Total
open Yuta.Term Yuta.Metatheory

/-- A checked caller can normalize open terms in the original signature.
    Expansion is a separate choice, before normalization. -/
def normalizeIn (p : Checked) (q : Request) (t : Expr) : Option Expr :=
  if h : checkIn p q t = true then
    some (nf t (sound ((checkIn_iff p q t).mp h)).1)
  else none

theorem normalizeIn_iff (p : Checked) (q : Request) (t u : Expr) :
    normalizeIn p q t = some u ↔ RequestOK p.val q t ∧ Normalizes t u := by
  have iff : checkIn p q t = true ↔ RequestOK p.val q t := by
    rw [checkIn_iff,accepts_iff,and_iff_right p.property]
  unfold normalizeIn
  split
  · rename_i h
    rw [Option.some.injEq]
    exact ⟨fun e => ⟨iff.mp h,e ▸ nfSpec _⟩,fun k => normalUnique (nfSpec _) k.2⟩
  · rename_i h
    simp [mt iff.mpr h]

/-- For elaboration, where a term can be typed before the total resource
    budget is known. This is not evidence for admission. -/
def normalizeTyped (p : Checked) (g : Ctx) (t : Expr) : Option Expr :=
  let v := p.property.foundation.ready
  match contextOK v.toBasis v.schema g with
  | .isFalse _ => none
  | .isTrue w =>
    match infer v.toBasis v.schema w t with
    | .no _ => none
    | .yes _ j _ => some (nf t (Yuta.Typing.rawSN (v.toBasis.ready v.schema) w j))

theorem normalizeTyped_iff (p : Checked) (g : Ctx) (t u : Expr) :
    normalizeTyped p g t = some u ↔ Yuta.Typing.Formed (asSig p.val) g ∧
      Yuta.Typing.Has (asSig p.val) g t ∧ Normalizes t u := by
  unfold normalizeTyped
  dsimp only
  split
  · rename_i bad _; simp [bad]
  · rename_i w _
    split
    · rename_i bad _; simp [Yuta.Typing.Has,bad]
    · rename_i a j _ _
      rw [Option.some.injEq]
      exact ⟨fun e => ⟨w,⟨a,j⟩,e ▸ nfSpec _⟩,fun k => normalUnique (nfSpec _) k.2.2⟩

#print axioms normalizeTyped_iff
end Yuta.Decision.Total
