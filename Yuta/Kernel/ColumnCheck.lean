import Yuta.Kernel.Descent
import Yuta.Kernel.FamilyReduction
import Yuta.Kernel.Decide

/-! A column resolves global names before placement. Its step uses the same
context-indexed descent as the checker for resolved expressions. -/
namespace Yuta.Typing
open Yuta.Term Yuta.Metatheory Expr
open YutaUsage (Mode)
open Yuta.Decision.Total (reaches nf same StableForm stableOfSettled stableUnique Real Rule found require thenR yields actual)
open Yuta.Decision.Total.Real

variable {d : Sig} {g : Ctx}

/-- A visible body has the type of its name; a hole is a constant of `sig`. -/
def Slot.Fits (d : Sig) (s : Slot) : Prop := match s.body with
  | some t => Types d [] t s.binding.ty
  | none => d.hole? s.name = some s.toConst

structure Column.Ready (c : Column) : Prop where
  sig : Yuta.Typing.Ready c.sig
  slots : ∀ k s, c.slot? k = some s → TypeOf c.sig [] s.binding.ty ∧ s.Fits c.sig
  rest : ∀ k, c.slot? k = none → c.sig.hole? k = none

/-- `out` is the term with the visible bodies in place. It is typed once, in a
context that is known to be well formed. The demand is wanted only for typed
terms. It depends on `live`, which the type of an enclosing head may decide, so
it waits for that. -/
structure Walk (c : Column) (g : Ctx) (t : Expr) where
  out : Expr
  eq : out = c.view.act t
  ans : Answer c.sig g out
  use : Has c.sig g out → (live : Bool) → Real (Allow c g live t)

variable {c : Column}

@[inline] def Walk.demand {t a} (r : Walk c g t) (ok : Ready c.sig) (w : Formed c.sig g)
    (ty : TypeOf c.sig g a) (live : Bool) :
    Real (fun u => Types c.sig g (c.view.act t) a ∧ Allow c g live t u) :=
  (r.ans.demand ok w ty (fun h => r.use h live)).recast fun _ => by rw [r.eq]

def Walk.no {t out : Expr} (eq : out = c.view.act t) (bad : ¬ Has c.sig g out) : Walk c g t :=
  ⟨out,eq,.no bad,fun h => (bad h).elim⟩

def Walk.sort (ok : Ready c.sig) (w : Formed c.sig g) {a : Expr} (r : Walk c g a) : SortAnswer c.sig g r.out :=
  asSort ok w r.ans

/-- The normal form of a type that is known to be one. -/
def normalR (ok : Ready d) (w : Formed d g) {a : Expr} (u : TypeOf d g a) : Real (Normal d g a) := by
  have sn := typeSN ok w u
  refine ⟨some (nf a sn),fun y => ?_⟩
  obtain ⟨r,n⟩ := reaches sn
  rw [Option.map_id,id_eq,Option.some.injEq]
  exact ⟨fun e => e ▸ (show Normal d g a (nf a sn) from ⟨w,u,r,stableOfSettled n⟩),
    fun h => stableUnique (r.join.symm.trans h.2.2.1.join) (stableOfSettled n) h.2.2.2⟩

def headR (ok : Ready d) (w : Formed d g) {t : Expr} (r : Answer d g t) : Real (Head d g t) := by
  refine r.withHead ok w (fun bad => impossible fun _ v => bad ⟨_,v.2.1⟩) ?_
  intro a j _ n
  refine ⟨some a,fun y => ?_⟩
  rw [Option.map_id,id_eq,Option.some.injEq]
  exact ⟨fun e => e ▸ (show Head d g t a from ⟨w,j,stableOfSettled n⟩),
    fun h => stableUnique (typeUnique j h.2.1) (stableOfSettled n) h.2.2⟩

def shareR (ok : Ready d) (w : Formed d g) (b : Binder) (u : TypeOf d g b.ty) :
    Decidable (MayShare d g b) := by
  unfold MayShare
  split
  · exact satisfies (normalR ok w u) fun x => decidable_of_iff _ (Iff.rfl)
  · exact .isTrue trivial

def lamR (c : Column) (g : Ctx) (live : Bool) (k : YutaUsage.Calls) (b : Mode) (u : Uses) :
    Decidable (LambdaOK c g live k b u) := by
  unfold LambdaOK Yuta.Decision.Total.FreeCapture
  infer_instance

theorem instHas {seen bs xs} (h : Insts d g seen bs xs) : ∀ x ∈ xs, Has d g x := by
  induction bs generalizing seen xs with
  | nil => cases h; simp
  | cons _ _ ih =>
    cases h with
    | cons j r => exact List.forall_mem_cons.mpr ⟨⟨_,j⟩,ih r⟩

theorem Has.indices {k xs} (h : Has d g (.fam k xs)) : ∀ x ∈ xs, Has d g x := by
  obtain ⟨_,o⟩ := h.origin
  cases o with | fam _ i => exact instHas i

theorem Has.fields {k j xs} (h : Has d g (.intro k j xs)) : ∀ x ∈ xs, Has d g x := by
  obtain ⟨_,o⟩ := h.origin
  cases o with | intro _ _ i => exact instHas i

theorem armsHave {n Ps k ps m} {cs : Yuta.Metatheory.Cases} (h : Arms d g n Ps k ps m cs) : ∀ z ∈ cs, Has d g z.2.2 := by
  induction cs with
  | nil => simp
  | cons z cs ih =>
    cases h with
    | branch _ _ j r => exact List.forall_mem_cons.mpr ⟨⟨_,j⟩,ih r⟩

/-- The walks over a list, with the terms put side by side. -/
def outs : {xs : List Expr} → Each (Walk c g) xs → List Expr
  | _,.nil => []
  | _,.cons x xs => x.out::outs xs

theorem outsEq : {xs : List Expr} → (ws : Each (Walk c g) xs) → outs ws = xs.map c.view.act
  | _,.nil => rfl
  | _,.cons x xs => by rw [outs,x.eq,outsEq xs,List.map_cons]

def answers : {xs : List Expr} → (ws : Each (Walk c g) xs) → Each (Answer c.sig g) (outs ws)
  | _,.nil => .nil
  | _,.cons x xs => .cons x.ans (answers xs)

def actualR (live : Bool) : (ms : List Mode) → {xs : List Expr} → (ws : Each (Walk c g) xs) →
    (∀ x ∈ outs ws, Has c.sig g x) → Real (actual live ms xs (fun x _ b => Allow c g b x))
  | [],_,.nil,_ => done _
  | [],_,.cons _ _,_ => fail
  | _::_,_,.nil,_ => fail
  | b::ms,_,.cons x xs,h => by
    rw [actual]
    exact seq (x.use (h _ (by simp [outs])) _) fun _ =>
      seq (actualR live ms xs fun y m => h y (by simp [outs,m])) fun _ => done _

def famR {p : Rule Expr} (a : Real p) {f : List Expr → Rule Uses} (b : ∀ x, Real (f x)) : Real (viaFam p f) := by
  unfold viaFam
  refine seq a ?_
  intro x
  cases x <;> first | exact fail | exact b _

def armsR (n : Nat) (k : String) (ps : List Expr) (m : Expr) (live : Bool) : (rs : List (Row × Nat)) → (p : Routes) →
    {xs : List Expr} → (ws : Each (Walk c g) xs) → (∀ z ∈ rs.zip (p.zip (outs ws)), Has c.sig g z.2.2) →
    Real (arms n k ps m live rs p xs (fun x _ b => Allow c g b x))
  | [],[],_,.nil,_ => done _
  | [],[],_,.cons _ _,_ => fail
  | [],_::_,_,_,_ => fail
  | _::_,[],_,_,_ => fail
  | _::_,_::_,_,.nil,_ => fail
  | (r,_)::rs,bits::p,_,.cons x xs,h => by
    rw [arms]
    exact seq (lookup _) fun _ => seq (x.use (h _ (List.mem_cons_self ..)) _) fun _ =>
      seq (armsR n k ps m live rs p xs fun z e => h z (by simp [outs,e])) fun _ => done _

/-- A closed term keeps its type in every context. -/
theorem closedAny (sig : Tidy d) {t a} (j : Types d [] t a) (g : Ctx) : Types d g t a := by
  have w : Maps d Expr.var [] g := by intro i b v; simp at v
  simpa only [idRun,id_eq] using substitution sig j w

/-- The type of a name was found when it was declared. -/
def nameAnswer (ok : c.Ready) (k : String) : Answer c.sig g (c.view.act (.global k)) := by
  rw [SigMap.act]
  cases h : c.slot? k with
  | none =>
    refine .no fun j => ?_
    simp only [Column.view,h,Option.bind_none,Option.getD_none] at j
    obtain ⟨_,o⟩ := Has.origin j
    cases o with | global e => rw [ok.rest k h] at e; contradiction
  | some s =>
    refine .yes s.binding.ty ?_ ((ok.slots k s h).1.elim fun _ j => ⟨_,closedAny ok.sig.tidy j g⟩)
    have fit := (ok.slots k s h).2
    simp only [Column.view,h,Option.bind_some]
    unfold Slot.Fits at fit
    cases e : s.body with
    | none =>
      rw [e] at fit
      have name : s.name = k := by
        unfold Column.slot? at h
        have := List.find?_some h
        exact eq_of_beq this
      rw [name] at fit; exact .global fit
    | some t => rw [e] at fit; exact closedAny ok.sig.tidy fit g

open Yuta.Admission.WalkWith (descend Requests)

/-- One step before name resolution. Globals use the column and applications
retain their written head, even for a lambda. -/
@[inline] def Column.rule (ok : c.Ready) {g : Ctx} (w : Formed c.sig g) :
    (t : Expr) → Requests (M := Formed c.sig) (fun {r} _ x => Walk c r x) t → Walk c g t
  | .univ i, _ => ⟨.univ i,by simp only [SigMap.act],.fromRule .univ ⟨_,.univ⟩,fun _ _ => by rw [Allow]; exact done _⟩
  | .var i, _ =>
    ⟨.var i,by simp only [SigMap.act],match e : g[i]? with
      | some _ => .fromRule (.var e) (lookupType ok.sig w e)
      | none => .no (by
          intro j
          obtain ⟨_,o⟩ := j.origin
          cases o with | var h => rw [e] at h; contradiction),
     fun _ _ => by rw [Allow]; exact guardR inferInstance fun _ => done _⟩
  | .global k, _ => ⟨_,rfl,nameAnswer ok k,fun _ _ => by rw [Allow]; exact seq (lookup _) fun _ => done _⟩
  | .app f x, child =>
    let f' := child w f (by simp_wf; omega)
    let x' := child w x (by simp_wf; omega)
    ⟨.app f'.out x'.out,by rw [SigMap.act,f'.eq,x'.eq],applyChecked ok.sig w f'.ans x'.ans,fun h live => by
      have p : Has c.sig g f'.out ∧ Has c.sig g x'.out := by
        obtain ⟨_,_,_,_,a,b⟩ := h.app
        exact ⟨⟨_,a⟩,⟨_,b⟩⟩
      rw [Allow,← f'.eq]
      exact piR (headR ok.sig w f'.ans) fun _ => seq (f'.use p.1 _) fun _ => seq (x'.use p.2 _) fun _ => done _⟩
  | .pack s x y, child =>
    let s' := child w s (by simp_wf; omega)
    let x' := child w x (by simp_wf; omega)
    let y' := child w y (by simp_wf; omega)
    have eq : Expr.pack s'.out x'.out y'.out = c.view.act (.pack s x y) := by rw [SigMap.act,s'.eq,x'.eq,y'.eq]
    match s'.sort ok.sig w with
    | .no bad => .no eq fun p => bad p.pack.1
    | .yes l u => ⟨_,eq,packChecked ok.sig w (.yes l u) x'.ans y'.ans,fun h live => by
        have p : Has c.sig g x'.out ∧ Has c.sig g y'.out := by
          obtain ⟨_,_,_,_,_,_,a,b⟩ := h.pack
          exact ⟨⟨_,a⟩,⟨_,b⟩⟩
        rw [Allow,← s'.eq]
        exact pairR (normalR ok.sig w ⟨l,u⟩) fun _ _ _ _ => seq (s'.use ⟨_,u⟩ _) fun _ =>
          seq (x'.use p.1 _) fun _ => seq (y'.use p.2 _) fun _ => done _⟩
  | .pi k b a e, child =>
    let a' := child w a (by simp_wf; omega)
    match a'.sort ok.sig w with
    | .no bad => .no (out := c.view.act (.pi k b a e)) rfl (by
        rw [SigMap.act,← a'.eq]; exact fun h => bad h.pi.1)
    | .yes i u =>
      let w' := Formed.cons (b := ⟨b,a'.out⟩) w u
      let e' := child w' e (by simp_wf; omega)
      have eq : Expr.pi k b a'.out e'.out = c.view.act (.pi k b a e) := by rw [SigMap.act,← e'.eq,← a'.eq]
      match e'.sort ok.sig w' with
      | .no bad => .no eq fun h => bad h.pi.2
      | .yes _ z => ⟨_,eq,.fromRule (.pi u z) ⟨_,.univ⟩,fun _ _ => by
          rw [Allow,← a'.eq]
          exact guardR (shareR ok.sig w ⟨b,_⟩ ⟨i,u⟩) fun _ => seq (a'.use ⟨_,u⟩ _) fun _ =>
            seq (e'.use ⟨_,z⟩ _) fun _ => done _⟩
  | .sigma b q a e, child =>
    let a' := child w a (by simp_wf; omega)
    match a'.sort ok.sig w with
    | .no bad => .no (out := c.view.act (.sigma b q a e)) rfl (by
        rw [SigMap.act,← a'.eq]; exact fun h => bad h.sigma.1)
    | .yes i u =>
      let w' := Formed.cons (b := ⟨b,a'.out⟩) w u
      let e' := child w' e (by simp_wf; omega)
      have eq : Expr.sigma b q a'.out e'.out = c.view.act (.sigma b q a e) := by rw [SigMap.act,← e'.eq,← a'.eq]
      match e'.sort ok.sig w' with
      | .no bad => .no eq fun h => bad h.sigma.2
      | .yes l z => ⟨_,eq,.fromRule (.sigma u z) ⟨_,.univ⟩,fun _ _ => by
          rw [Allow,← a'.eq,← e'.eq]
          exact guardR (shareR ok.sig w ⟨b,_⟩ ⟨i,u⟩) fun _ =>
            guardR (shareR ok.sig w' ⟨q,_⟩ ⟨l,z⟩) fun _ =>
            seq (a'.use ⟨_,u⟩ _) fun _ => seq (e'.use ⟨_,z⟩ _) fun _ => done _⟩
  | .lam k b a e, child =>
    let a' := child w a (by simp_wf; omega)
    match a'.sort ok.sig w with
    | .no bad => .no (out := c.view.act (.lam k b a e)) rfl (by
        rw [SigMap.act,← a'.eq]; exact fun h => bad h.lam.1)
    | .yes i u =>
      let w' := Formed.cons (b := ⟨b,a'.out⟩) w u
      let e' := child w' e (by simp_wf; omega)
      ⟨.lam k b a'.out e'.out,by rw [SigMap.act,← e'.eq,← a'.eq],match e'.ans with
        | .no bad => .no fun h => bad h.lam.2
        | .yes _ z ty => .fromRule (.lam u z) (by obtain ⟨_,r⟩ := ty; exact ⟨_,.pi u r⟩),
       fun h _ => by
        have p : Has c.sig (⟨b,a'.out⟩::g) e'.out := h.lam.2
        rw [Allow,← a'.eq]
        exact guardR (shareR ok.sig w ⟨b,_⟩ ⟨i,u⟩) fun _ => seq (a'.use ⟨_,u⟩ _) fun _ =>
          seq (e'.use p _) fun _ => guardR (lamR _ _ _ _ _ _) fun _ => done _⟩
  | .split x m t, child =>
    let x' := child w x (by simp_wf; omega)
    match opens ok.sig w x'.ans with
    | .no bad => .no (out := c.view.act (.split x m t)) rfl (by
        rw [SigMap.act,← x'.eq]; exact fun h => bad (splitPair h))
    | .yes b q A B j ty st =>
      have wm : Formed c.sig (.index (.sigma b q A B)::g) := by obtain ⟨_,h⟩ := ty; exact .cons w h
      let m' := child wm m (by simp_wf; omega)
      let t' := child (pairScope w ty) t (by simp_wf; omega)
      ⟨.split x'.out m'.out t'.out,by rw [SigMap.act,x'.eq,m'.eq,t'.eq],
       splitAnswer ok.sig w j ty (m'.sort ok.sig wm) t'.ans,fun h live => by
        have p := Has.split ok.sig.tidy j h
        rw [Allow,← x'.eq]
        exact atPair ⟨w,j,st⟩ (fun _ n => stableUnique (typeUnique j n.2.1) st n.2.2)
          (seq (x'.use ⟨_,j⟩ _) fun _ => seq (m'.use (p.1.elim fun _ q => ⟨_,q⟩) _) fun _ =>
            seq (t'.use ⟨_,p.2⟩ _) fun _ => guardR inferInstance fun _ => done _)⟩
  | .fam k xs, child =>
    let ws := Each.build xs fun x h => child w x (by have := List.sizeOf_lt_of_mem h; simp_wf; omega)
    ⟨.fam k (outs ws),by rw [SigMap.act,outsEq]; rfl,familyAnswer ok.sig w k _ (answers ws),fun h _ => by
      have p : ∀ x ∈ outs ws, Has c.sig g x := h.indices
      rw [Allow]
      exact seq (lookup _) fun _ => seq (actualR _ _ ws p) fun _ => done _⟩
  | .intro k i xs, child =>
    let ws := Each.build xs fun x h => child w x (by have := List.sizeOf_lt_of_mem h; simp_wf; omega)
    ⟨.intro k i (outs ws),by rw [SigMap.act,outsEq]; rfl,constructorAnswer ok.sig w k i _ (answers ws),fun h _ => by
      have p : ∀ x ∈ outs ws, Has c.sig g x := h.fields
      rw [Allow]
      exact seq (lookup _) fun _ => seq (lookup _) fun _ => actualR _ _ ws p⟩
  | .elim k p m bs x, child =>
    let m' := child w m (by simp_wf; omega)
    let ws := Each.build bs fun b h => child w b (by have := List.sizeOf_lt_of_mem h; simp_wf; omega)
    let x' := child w x (by simp_wf; omega)
    ⟨.elim k p m'.out (outs ws) x'.out,by rw [SigMap.act,outsEq,m'.eq,x'.eq]; rfl,
     elimAnswer ok.sig w k p _ _ _ m'.ans (answers ws) x'.ans,fun h live => by
      rw [Allow,← m'.eq,← x'.eq]
      exact seqWith (lookup _) fun f found => guardR inferInstance fun _ => by
        have q : Has c.sig g m'.out ∧ Has c.sig g x'.out ∧ ∀ z ∈ f.shape.rows.zipIdx.zip (p.zip (outs ws)), Has c.sig g z.2.2 := by
          obtain ⟨_,_,_,⟨e,_,_,_,_,⟨_,a⟩,r⟩,b,_⟩ := h.choose_spec.elimination
          cases (show c.sig.find k = some f from found).symm.trans e
          exact ⟨⟨_,a⟩,⟨_,b⟩,armsHave r⟩
        exact famR (headR ok.sig w x'.ans) fun ix => seq (m'.use q.1 _) fun _ => seq (x'.use q.2.1 _) fun _ =>
          seq (armsR _ _ _ _ _ _ _ ws q.2.2) fun _ => done _⟩

/-- The proof of formation is erased. No table of local cells is built. -/
def Column.check (ok : c.Ready) (w : Formed c.sig g) (t : Expr) : Walk c g t :=
  descend (M := Formed c.sig) (A := fun {r} _ x => Walk c r x) (Column.rule ok) w t

/-- The structural equations characterize the entire answer, including
the output syntax, refusal, and the suspended usage function. -/
theorem Column.check_unique (ok : c.Ready)
    (f : ∀ {r}, Formed c.sig r → ∀ t, Walk c r t)
    (eq : ∀ {r} (p : Formed c.sig r) t, f p t = Column.rule ok p t (fun q x _ => f q x))
    (w : Formed c.sig g) (t : Expr) : f w t = Column.check ok w t :=
  descend.unique (M := Formed c.sig) (A := fun {r} _ x => Walk c r x)
    (Column.rule ok) f eq w t

private theorem flatReady (ok : Ready d) : (flat d).Ready := by
  have lookup (k : String) : (flat d).slot? k =
      (d.hole? k).map (fun c => {c with body := none} : Const → Slot) := by
    unfold Column.slot? flat Sig.hole?
    rw [List.find?_map]
    rfl
  refine ⟨ok,?_,?_⟩
  · intro k s h
    rw [lookup] at h
    obtain ⟨c,hc,rfl⟩ := Option.map_eq_some_iff.mp h
    have name : c.name = k := eq_of_beq (List.find?_some (p := fun c : Const => c.name == k) hc)
    exact ⟨ok.schema.consts [] k c hc,show d.hole? c.name = some c by rw [name,hc]⟩
  · intro k h
    change d.hole? k = none
    simpa [lookup] using h

/-- Project the existing checker onto an unexpanded subject, including
declared holes. No assumption that the signature is closed is required. -/
@[inline] def inferType (ok : Ready d) (w : Formed d g) (t : Expr) : Answer d g t :=
  let r := Column.check (c := flat d) (flatReady ok) w t
  cast (congrArg (Answer d g) (r.eq.trans (flatAct d t))) r.ans

/-- The syntax rule may infer a different representative from the normalized
answer. This decides existence, not syntactic equality with the requested type. -/
@[inline] def Answer.origin {t} : Answer d g t → Decidable (∃ a, Origin d g t a)
  | .yes _ j _ => .isTrue (has_iff_origin.mp ⟨_,j⟩)
  | .no bad => .isFalse fun h => bad (has_iff_origin.mpr h)

#print axioms Column.check
end Yuta.Typing
