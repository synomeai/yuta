import Yuta.Kernel.Descent
import Yuta.Kernel.FamilyReduction
import Yuta.Kernel.Decide

/-! A column resolves global names before placement. Its step uses the same
context-indexed descent as the checker for resolved expressions. -/
namespace Yuta.Typing
open Yuta.Term Yuta.Metatheory Expr
open YutaUsage (Grant)
open Yuta.Decision.Total (One reaches nf same stableOfSettled stableUnique Real Rule actual)
open Yuta.Admission (Demand)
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
structure WalkFor (share : Ctx → Binder → Prop) (c : Column) (g : Ctx) (t : Expr) where
  out : Expr
  eq : out = c.view.act t
  ans : Answer c.sig g out
  use : Has c.sig g out → (live : Bool) → Real (Column.admit share c g live t)

variable {c : Column} {share : Ctx → Binder → Prop}

/-- The expected type is checked after placement. The usage is charged
to the written term. Both are conclusions of the same inductive family. -/
abbrev Accounting.joint (d : Accounting) (s : Yuta.Admission.Scope) (t a : Expr)
    (live : Bool) : Rule Uses := fun u =>
  Derivation Selected (.ty d.sig s.ctx (d.act s t) a) ∧
  Derivation Selected (.use d s live t u)

/-- A representative determines the whole conversion class. A bill, in
contrast, denotes exactly one usage when it succeeds. Both observations
are independent of the representation of the bill. -/
theorem observe_iff {t a : Expr} {β : Type} {den : β → Uses} {p : Bool → Rule Uses}
    (j : Types d g t a) (bill : ∀ live, Yuta.Decision.Total.Via den (p live))
    (ask : (Expr → Prop) → (Bool → Uses → Prop) → Prop) :
    ask (Join a) (fun live u => (bill live).run.map den = some u) ↔ ask (Types d g t) p := by
  have types : Join a = Types d g t := funext fun _ => propext (exactTarget j)
  have uses : (fun live u => (bill live).run.map den = some u) = p :=
    funext fun live => funext fun u => propext ((bill live).iff_run u)
  rw [types,uses]

/-- The column can refuse only for lack of a type. No bill is required
to observe the type, even if both usage modes fail. -/
def WalkFor.observes {t} (r : WalkFor share c g t)
    (ask : (Expr → Prop) → (Bool → Uses → Prop) → Prop) : Prop :=
  match r.ans with
  | .no _ => False
  | .yes a j _ => ask (Join a) (fun live u => (r.use ⟨_,j⟩ live).run.map id = some u)

theorem WalkFor.observes_iff {t} (r : WalkFor share c g t)
    (ask : (Expr → Prop) → (Bool → Uses → Prop) → Prop) :
    r.observes ask ↔ Has c.sig g (c.view.act t) ∧
      ask (Types c.sig g (c.view.act t)) (fun live => Column.admit share c g live t) := by
  obtain ⟨out,eq,ans,bill⟩ := r
  subst out
  cases ans with
  | no bad => exact iff_of_false id (fun h => bad h.1)
  | yes a j _ => exact (observe_iff j (bill ⟨_,j⟩) ask).trans (and_iff_right ⟨a,j⟩).symm

@[inline] def WalkFor.demand {t a} (r : WalkFor share c g t) (ok : Ready c.sig) (w : Formed c.sig g)
    (ty : TypeOf c.sig g a) (live : Bool) :
    Real (fun u => Types c.sig g (c.view.act t) a ∧ Column.admit share c g live t u) :=
  (r.ans.demand ok w ty (fun h => r.use h live)).recast fun _ => by rw [r.eq]

def WalkFor.no {t out : Expr} (eq : out = c.view.act t) (bad : ¬ Has c.sig g out) : WalkFor share c g t :=
  ⟨out,eq,.no bad,fun h => (bad h).elim⟩

def WalkFor.sort (ok : Ready c.sig) (w : Formed c.sig g) {a : Expr} (r : WalkFor share c g a) : SortAnswer c.sig g r.out :=
  asSort ok w r.ans

theorem Head.one {J : Ctx → Expr → Expr → Prop} {t}
    (unique : ∀ {a b}, J g t a → J g t b → Join a b) : One (Head J g t) := fun _ _ x y =>
  stableUnique (unique x.2.1 y.2.1) x.2.2 y.2.2

theorem Normal.one {J : Ctx → Expr → Expr → Prop} {a} : One (Normal J g a) := fun _ _ x y =>
  stableUnique (x.2.2.1.join.symm.trans y.2.2.1.join) x.2.2.2 y.2.2.2

/-- The normal form of a type that is known to be one. -/
def normalR (ok : Ready d) (w : Formed d g) {a : Expr} (u : TypeOf d g a) : Real (Normal (Types d) g a) := by
  have sn := typeSN ok w u
  obtain ⟨r,n⟩ := reaches sn
  exact Normal.one.realize (nf a sn) ⟨w,u,r,stableOfSettled n⟩

def headR (ok : Ready d) (w : Formed d g) {t : Expr} (r : Answer d g t) : Real (Head (Types d) g t) := by
  refine r.withHead ok w (fun bad => impossible fun _ v => bad ⟨_,v.2.1⟩) ?_
  intro a j _ n
  exact (Head.one typeUnique).realize a ⟨w,j,stableOfSettled n⟩

@[inline] def decideSharing {copy : Expr → Prop} (test : DecidablePred copy)
    (ok : Ready d) (w : Formed d g) (b : Binder) (u : TypeOf d g b.ty) :
    Decidable (MayShare (Types d) copy g b) := by
  unfold MayShare
  split
  · exact satisfies (normalR ok w u) test
  · exact .isTrue trivial

@[inline] def shareR (ok : Ready d) (w : Formed d g) (b : Binder) (u : TypeOf d g b.ty) :
    Decidable (MayShare (Types d) (Yuta.Typing.copies d (fun _ => false) · = true) g b) :=
  decideSharing (fun _ => inferInstance) ok w b u

theorem Has.indices {k xs} (h : Has d g (.fam k xs)) : ∀ x ∈ xs, Has d g x := by
  obtain ⟨_,o⟩ := h.origin
  cases o with | fam _ i => exact instHas i

theorem Has.fields {k j xs} (h : Has d g (.intro k j xs)) : ∀ x ∈ xs, Has d g x := by
  obtain ⟨_,o⟩ := h.origin
  cases o with | intro _ _ i => exact instHas i

/-- The walks over a list, with the terms put side by side. -/
def outs : {xs : List Expr} → Each (WalkFor share c g) xs → List Expr
  | _,.nil => []
  | _,.cons x xs => x.out::outs xs

theorem outsEq : {xs : List Expr} → (ws : Each (WalkFor share c g) xs) → outs ws = xs.map c.view.act
  | _,.nil => rfl
  | _,.cons x xs => by rw [outs,x.eq,outsEq xs,List.map_cons]

def answers : {xs : List Expr} → (ws : Each (WalkFor share c g) xs) → Each (Answer c.sig g) (outs ws)
  | _,.nil => .nil
  | _,.cons x xs => .cons x.ans (answers xs)

def actualR (live : Bool) : (ms : List Grant) → {xs : List Expr} → (ws : Each (WalkFor share c g) xs) →
    (∀ x ∈ outs ws, Has c.sig g x) → Real (actual live ms xs (fun x _ b => Column.admit share c g b x))
  | [],_,.nil,_ => done _
  | [],_,.cons _ _,_ => fail
  | _::_,_,.nil,_ => fail
  | b::ms,_,.cons x xs,h => by
    rw [actual]
    exact seq (x.use (h _ (by simp [outs])) _) fun _ =>
      seq (actualR live ms xs fun y m => h y (by simp [outs,m])) fun _ => done _

def armsR (n : Nat) (k : String) (ps : List Expr) (m : Expr) (live : Bool) : (rs : List (Row × Nat)) → (p : Routes) →
    {xs : List Expr} → (ws : Each (WalkFor share c g) xs) → (∀ z ∈ rs.zip (p.zip (outs ws)), Has c.sig g z.2.2) →
    Real (arms n k ps m live rs p xs (fun x _ b => Column.admit share c g b x))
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
@[inline] def nameAnswer (ok : c.Ready) (k : String) (slot : {o // c.slot? k = o} := ⟨_,rfl⟩) : Answer c.sig g (c.view.act (.global k)) := by
  rw [SigMap.act]
  obtain ⟨o,h⟩ := slot
  cases o with
  | none =>
    refine .no fun j => ?_
    simp only [Column.view,h,Option.bind_none,Option.getD_none] at j
    obtain ⟨_,o⟩ := Has.origin j
    cases o with | global e => cases (ok.rest k h).symm.trans e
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

open Yuta.Admission.WalkWith (descend Requests premises)

/-- The column specifies lookup. Its implementation can read the original declarations. -/
class Access (α : Type) (column : outParam (α → Column)) where
  family : ∀ d k, {o // (column d).sig.find k = o}
  Entry : Type
  entries : α → List Entry
  slot : Entry → Slot
  slots : ∀ d, (column d).slots = (entries d).map slot
  act : ∀ d t, {x // x = (column d).view.act t}

instance : Access Column id where
  family _ _ := ⟨_,rfl⟩
  Entry := Slot
  entries := Column.slots
  slot := id
  slots _ := List.map_id .. |>.symm
  act _ _ := ⟨_,rfl⟩

instance : Access Sig flat where
  family d k := ⟨d.find k,rfl⟩
  Entry := Const
  entries := Sig.holes
  slot e := {e with body := none}
  slots _ := rfl
  act _ t := ⟨t,(flatAct _ _).symm⟩

/-- Read the first declaration and its position together. No intermediate
slot table or indexed list is needed, even for a missing name. -/
@[specialize project] private def locate {β : Type} (project : β → Slot) (k : String) :
    (es : List β) → (i : Nat) →
    {o // ((es.map project).zipIdx i).find? (fun z => z.1.name == k) = o}
  | [],_ => ⟨none,rfl⟩
  | e::es,i => by
    by_cases h : (project e).name == k
    · exact ⟨some (project e,i),by simp [h]⟩
    · exact ⟨_,by simpa [h] using (locate project k es (i+1)).property⟩

@[inline] private def WalkFor.binder (act : ∀ t, {x // x = c.view.act t})
    {a e t : Expr} (ok : c.Ready) (w : Formed c.sig g)
    (b : Grant) (arg : WalkFor share c g a)
    (need : Has c.sig g (c.view.act t) →
      TypeOf c.sig g (c.view.act a))
    (body : Formed c.sig (⟨b,arg.out⟩ :: g) → WalkFor share c (⟨b,arg.out⟩ :: g) e)
    (next : ∀ i, Types c.sig g arg.out (.univ i) →
      Formed c.sig (⟨b,arg.out⟩ :: g) → WalkFor share c (⟨b,arg.out⟩ :: g) e →
      WalkFor share c g t) : WalkFor share c g t :=
  arg.ans.underBinder ok.sig w b
    (fun bad => .no (act t).property fun h =>
      bad (arg.eq ▸ need ((act t).property ▸ h)))
    (fun _ => body) next

/-- One step before name resolution. Globals use the column and applications
retain their written head, even for a lambda. -/
@[specialize cv view src test] def Column.rule [cv : Conversion] {α : Type} {view : α → Column} [src : Access α view] (env : α)
    (test : ∀ {g}, Formed (view env).sig g → ∀ b : Binder, TypeOf (view env).sig g b.ty → Decidable (share g b))
    (ok : (view env).Ready) {g : Ctx} (w : Formed (view env).sig g)
    (t : Expr) (child : Requests (M := Formed (view env).sig) (fun {r} _ x => WalkFor share (view env) r x) t) :
    WalkFor share (view env) g t :=
  premises (A := WalkFor share (view env) g)
    (B := fun x => ∀ {r}, Formed (view env).sig r → WalkFor share (view env) r x)
    (L := Each (WalkFor share (view env) g)) t (child w) (fun x h _ u => child u x h) Each.build
    (univ := fun i => ⟨.univ i,by simp only [SigMap.act],.fromRule .univ ⟨_,.univ⟩,fun _ _ =>
      Accounting.univR Yuta.Metatheory.zero rfl⟩)
    (var := fun i =>
      ⟨.var i,by simp only [SigMap.act],match e : g[i]? with
        | some _ => .fromRule (.var e) (lookupType ok.sig w e)
        | none => .no (by
            intro j
            obtain ⟨_,o⟩ := Has.origin j
            cases o with | var h => rw [e] at h; contradiction),
       fun _ _ => by
         refine (guardR (inferInstance : Decidable (g[i]?.isSome = true)) fun _ => done (delta i)).recast ?_
         intro z; constructor
         · rintro ⟨p,rfl⟩; exact .useVar p
         · intro h; cases h with | useVar p => exact ⟨p,rfl⟩⟩)
    (global := fun k => by
      obtain ⟨v,h⟩ := locate src.slot k (src.entries env) 0
      rw [← src.slots] at h
      have slot : (view env).slot? k = v.map Prod.fst := by
        rw [← h]
        simpa only [Column.slot?,Function.comp_def,List.zipIdx_map_fst] using
          (List.find?_map (p := fun s : Slot => s.name == k) (f := Prod.fst)
            (l := (view env).slots.zipIdx))
      have eq : (((v.map Prod.fst).bind Slot.body).getD (.global k)) =
          (view env).view.act (.global k) := by rw [← slot, SigMap.act]; rfl
      exact ⟨_,eq,eq.symm ▸ nameAnswer ok k ⟨_,slot⟩,fun _ _ => by
        refine (seq (lookup v) fun s => done (delta (g.length+s.2))).recast ?_
        intro z; constructor
        · rintro ⟨s,p,rfl⟩; exact .useGlobal ⟨s,h.trans p,rfl⟩
        · intro a; cases a with
          | useGlobal hit => obtain ⟨s,j,rfl⟩ := hit; exact ⟨s,h.symm.trans j,rfl⟩⟩)
    (app := fun f x left x' _ =>
      let f' := left f (Nat.le_refl _)
      have eq : Expr.app f'.out x'.out = (view env).view.act (.app f x) := by rw [SigMap.act,f'.eq,x'.eq]
      applyWith ok.sig w f'.ans x'.ans (.no eq) fun {k b A} B fn n arg j u =>
        ⟨_,eq,.fromRule j u,fun _ _ =>
          Accounting.appR Demand.logical (x'.use ⟨_,arg⟩) (fun _ => .isTrue trivial)
            (f'.use ⟨_,fn⟩) ⟨w,stableOfSettled n⟩ (by rw [f'.eq] at fn; exact fn) (fun _ _ => rfl)⟩)
    (pack := fun s x y s' x' y' =>
      have eq : Expr.pack s'.out x'.out y'.out = (view env).view.act (.pack s x y) := by rw [SigMap.act,s'.eq,x'.eq,y'.eq]
      match s'.sort ok.sig w with
      | .no bad => .no eq fun p => bad p.pack.1
      | .yes l u =>
        packAt ok.sig w u _ (reaches (rawSN ok.sig w u)) x'.ans y'.ans (.no eq)
          fun {b q A B} red n ax ay j => ⟨_,eq,.fromRule j ⟨_,u⟩,fun _ _ =>
            Accounting.packR Demand.logical (x'.use ⟨_,ax⟩) (fun _ => .isTrue trivial)
              (by rw [s'.eq] at red u; exact ⟨w,⟨_,u⟩,red,stableOfSettled n⟩)
              (fun h => h.2.2.1.join) (s'.use ⟨_,u⟩) (y'.use ⟨_,ay⟩) (fun _ => .isTrue trivial)
              (fun _ _ => rfl)⟩)
    (pi := fun k b a e a' body =>
      WalkFor.binder (e := e) (src.act env) ok w b a' (fun h => by rw [SigMap.act] at h; exact h.pi.1)
        body fun i u w' e' =>
        have eq : Expr.pi k b a'.out e'.out = (view env).view.act (.pi k b a e) := by rw [SigMap.act,← e'.eq,← a'.eq]
        match e'.sort ok.sig w' with
        | .no bad => .no eq fun h => bad h.pi.2
        | .yes _ z => ⟨_,eq,.fromRule (.pi u z) ⟨_,.univ⟩,fun _ _ =>
            Accounting.piR a'.eq (test w ⟨b,_⟩ ⟨i,u⟩)
              (a'.use ⟨_,u⟩) (e'.use ⟨_,z⟩) Yuta.Metatheory.zero rfl⟩)
    (sigma := fun b q a e a' body =>
      WalkFor.binder (e := e) (src.act env) ok w b a' (fun h => by rw [SigMap.act] at h; exact h.sigma.1)
        body fun i u w' e' =>
        have eq : Expr.sigma b q a'.out e'.out = (view env).view.act (.sigma b q a e) := by rw [SigMap.act,← e'.eq,← a'.eq]
        match e'.sort ok.sig w' with
        | .no bad => .no eq fun h => bad h.sigma.2
        | .yes l z => ⟨_,eq,.fromRule (.sigma u z) ⟨_,.univ⟩,fun _ _ =>
            Accounting.sigmaR a'.eq (test w ⟨b,_⟩ ⟨i,u⟩)
              (a'.use ⟨_,u⟩) (e'.use ⟨_,z⟩) Yuta.Metatheory.zero rfl
              e'.eq (fun _ => test w' ⟨q,_⟩ ⟨l,z⟩)⟩)
    (lam := fun k b a e a' body =>
      WalkFor.binder (e := e) (src.act env) ok w b a' (fun h => by rw [SigMap.act] at h; exact h.lam.1)
        body fun i u _ e' =>
        ⟨.lam k b a'.out e'.out,by rw [SigMap.act,← e'.eq,← a'.eq],match e'.ans with
          | .no bad => .no fun h => bad (Has.lam h).2
          | .yes _ z ty => .fromRule (.lam u z) (by obtain ⟨_,r⟩ := ty; exact ⟨_,.pi u r⟩),
         fun h live => by
          have p : Has (view env).sig (⟨b,a'.out⟩::g) e'.out := h.lam.2
          exact Accounting.lamR a'.eq (test w ⟨b,_⟩ ⟨i,u⟩) (a'.use ⟨_,u⟩) (e'.use p)
            (fun v => show Decidable (LambdaOK (resources (view env) g) live k b v) from by
              simp only [LambdaOK,Capture.iff_fin,resources]
              rw [src.slots,List.map_map]
              infer_instance) tail (fun _ => rfl)⟩)
    (split := fun x m t x' motive body =>
      match opens ok.sig w x'.ans with
      | .no bad => .no (src.act env (.split x m t)).property (by
          rw [(src.act env (.split x m t)).property,SigMap.act,← x'.eq]; exact fun h => bad (splitPair h))
      | .yes b q A B j ty st =>
        have wm : Formed (view env).sig (.index (.sigma b q A B)::g) := by obtain ⟨_,h⟩ := ty; exact .cons w h
        let m' := motive wm
        let t' := body (pairScope w ty)
        ⟨.split x'.out m'.out t'.out,by rw [SigMap.act,x'.eq,m'.eq,t'.eq],
         splitAnswer ok.sig w j ty (m'.sort ok.sig wm) t'.ans,fun h live => by
          have p := Has.split ok.sig.tidy j h
          have hd : Head (Types (view env).sig) g x'.out (.sigma b q A B) := ⟨w,j,st⟩
          rw [x'.eq] at hd
          refine (seq (x'.use ⟨_,j⟩ live) fun u => seq (m'.use (p.1.elim fun _ q => ⟨_,q⟩) false) fun _ =>
            seq (t'.use ⟨_,p.2⟩ live) fun v => guardR (inferInstance : Decidable (Demand.fields live b q v))
              fun _ => done (Demand.logical.split u v)).recast ?_
          intro z; constructor
          · rintro ⟨_,a,_,r,_,t,f,rfl⟩; exact .useSplit (l := 0) hd.2.1 (.stable ⟨w,st⟩) a r t f
          · intro a; cases a with
            | useSplit j' ty' x m t f =>
              cases ty' with
              | stable s =>
                cases Head.one typeUnique hd ⟨s.1,j',s.2⟩
                exact ⟨_,x,_,m,_,t,f,rfl⟩⟩)
    (fam := fun k xs ws =>
      have eq : Expr.fam k (outs ws) = (view env).view.act (.fam k xs) := by rw [SigMap.act,outsEq]; rfl
      familyWith (result := src.family env k) (typeSN ok.sig w) typeUnique ok.sig.schema k _ (answers ws) (.no eq) fun f key ans =>
        ⟨_,eq,ans,fun h _ => by
          refine (seq (actualR false (f.shape.indices.map fun _ => .index) ws h.indices) fun _ =>
            done Yuta.Metatheory.zero).recast ?_
          intro z; constructor
          · rintro ⟨_,p,rfl⟩; exact .useFam key (pass_iff.mpr p) trivial
          · intro a; cases a with
            | useFam j p _ => cases key.symm.trans j; exact ⟨_,pass_iff.mp p,rfl⟩⟩)
    (intro := fun k i xs ws =>
      have eq : Expr.intro k i (outs ws) = (view env).view.act (.intro k i xs) := by rw [SigMap.act,outsEq]; rfl
      constructorWith (result := src.family env k) (typeSN ok.sig w) typeUnique ok.sig.schema k i _ (answers ws) (.no eq) fun _ key row tag ans =>
        ⟨_,eq,ans,fun h live => by
          refine (actualR live ((row.fields.map (Field.binding k)).map Binder.mode) ws h.fields).recast ?_
          intro z; constructor
          · exact fun p => .useIntro key tag (pass_iff.mpr p) trivial
          · intro a; cases a with
            | useIntro j t p _ => cases key.symm.trans j; cases tag.symm.trans t; exact pass_iff.mp p⟩)
    (elim := fun k p m bs x m' ws x' =>
      have eq : Expr.elim k p m'.out (outs ws) x'.out = (view env).view.act (.elim k p m bs x) := by
        rw [SigMap.act,outsEq,m'.eq,x'.eq]; rfl
      elimWith (result := src.family env k) ok.sig w k p _ _ _ m'.ans (answers ws) x'.ans (.no eq) fun f key ix j n ans =>
        ⟨_,eq,ans,fun h live => by
          have hd : Head (Types (view env).sig) g x'.out (.fam k ix) := ⟨w,j,stableOfSettled n⟩
          have q : (p.length = f.shape.rows.length ∧ bs.length = f.shape.rows.length) ∧
              Has (view env).sig g m'.out ∧ ∀ z ∈ f.shape.rows.zipIdx.zip (p.zip (outs ws)), Has (view env).sig g z.2.2 := by
            obtain ⟨_,_,_,⟨e,lp,lb,_,_,⟨_,a⟩,r⟩,_⟩ := Yuta.Typing.Types.elimination h.choose_spec
            cases key.symm.trans e
            rw [outsEq,List.length_map] at lb
            exact ⟨⟨lp,lb⟩,⟨_,a⟩,armsHave r⟩
          rw [x'.eq] at hd
          refine (seq (m'.use q.2.1 false) fun _ => seq (x'.use ⟨_,j⟩ live) fun u =>
            seq (armsR f.params k (ix.take f.params) m'.out live f.shape.rows.zipIdx p ws q.2.2) fun ps =>
              done (plus u (charge ps))).recast ?_
          intro z; constructor
          · rintro ⟨_,a,_,b,_,t,rfl⟩
            obtain ⟨_,br,rfl⟩ := (bills_iff (by simpa using q.1.1) (by simpa using q.1.2)).mp t
            exact .useElim key q.1.1 ⟨q.1.2,k,ix,hd⟩ a b br
          · intro a; cases a with
            | useElim e _ _ m x br =>
              cases key.symm.trans e
              refine ⟨_,m,_,x,_,?_,rfl⟩
              exact (bills_iff (by simpa using q.1.1) (by simpa using q.1.2)).mpr ⟨_,br,rfl⟩⟩)

/-- The proof of formation is erased. No table of local cells is built. -/
@[specialize cv view src test] def Column.checkWith [cv : Conversion] {α : Type} {view : α → Column} [src : Access α view] (env : α)
    (test : ∀ {g}, Formed (view env).sig g → ∀ b : Binder, TypeOf (view env).sig g b.ty → Decidable (share g b))
    (ok : (view env).Ready) (w : Formed (view env).sig g) (t : Expr) : WalkFor share (view env) g t :=
  descend (M := Formed (view env).sig) (A := fun {r} _ x => WalkFor share (view env) r x) (Column.rule env test ok) w t

/-- Specialize structural derivation to any column, including abstract
declarations. Failure discards usage only on an untypable subject. -/
theorem Column.derives_iff [cv : Conversion] {α : Type} {view : α → Column} [src : Access α view] (env : α)
    (test : ∀ {g}, Formed (view env).sig g → ∀ b : Binder, TypeOf (view env).sig g b.ty → Decidable (share g b))
    (ok : (view env).Ready) (w : Formed (view env).sig g) (t : Expr)
    (ask : (Expr → Prop) → (Bool → Uses → Prop) → Prop) :
    descend.Derives (M := Formed (view env).sig) (A := fun {r} _ x => WalkFor share (view env) r x)
      (Column.rule env test ok) w t (fun v => v.observes ask) ↔
    Has (view env).sig g ((view env).view.act t) ∧
      ask (Types (view env).sig g ((view env).view.act t))
        (fun live => Column.admit share (view env) g live t) := by
  rw [descend.derives_iff]
  exact WalkFor.observes_iff _ _

/-- The structural equations characterize the entire answer, including
the output syntax, refusal, and the suspended usage function. -/
theorem Column.check_unique [cv : Conversion] {α : Type} {view : α → Column} [src : Access α view] (env : α)
    (test : ∀ {g}, Formed (view env).sig g → ∀ b : Binder, TypeOf (view env).sig g b.ty → Decidable (share g b))
    (ok : (view env).Ready)
    (f : ∀ {r}, Formed (view env).sig r → ∀ t, WalkFor share (view env) r t)
    (eq : ∀ {r} (p : Formed (view env).sig r) t, f p t = Column.rule env test ok p t (fun q x _ => f q x))
    (w : Formed (view env).sig g) (t : Expr) : f w t = Column.checkWith env test ok w t :=
  descend.unique (M := Formed (view env).sig) (A := fun {r} _ x => WalkFor share (view env) r x)
    (Column.rule env test ok) f eq w t

def Column.check (ok : c.Ready) (w : Formed c.sig g) (t : Expr) :
    WalkFor (MayShare (Types c.sig) (copies c.sig (fun _ => false) · = true)) c g t :=
  Column.checkWith (cv := Conversion.direct) c (shareR ok.sig) ok w t

/-- A declaration-only slot remains observable in the named judgment. -/
@[inline] def Column.demand (ok : c.Ready) (w : Formed c.sig g) (t : Expr)
    {a : Expr} (ty : TypeOf c.sig g a) (live : Bool) :
    Real (fun u => Types c.sig g (c.view.act t) a ∧ Allow c g live t u) :=
  (Column.check ok w t).demand ok.sig w ty live

theorem Column.demand_run (ok : c.Ready) (w : Formed c.sig g) (t : Expr)
    {a : Expr} (ty : TypeOf c.sig g a) (live : Bool) :
    (Column.demand ok w t ty live).run = ((Column.check ok w t).demand ok.sig w ty live).run := rfl

theorem flatReady (ok : Ready d) : (flat d).Ready := by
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

/-- Type inference projects only the answer. No sharing test is demanded. -/
@[inline] def Access.infer {α : Type} {view : α → Column} [src : Access α view] (env : α)
    (ok : (view env).Ready) (plain : ∀ t, (view env).view.act t = t)
    (w : Formed (view env).sig g) (t : Expr) : Answer (view env).sig g t :=
  let r := Column.checkWith (cv := Conversion.direct) (share := fun _ _ => True)
    env (fun _ _ _ => .isTrue trivial) ok w t
  cast (congrArg (Answer _ g) (r.eq.trans (plain t))) r.ans

/-- The typing projection of the very step used by inference. The target
need not be formed: this is an equality of predicates, not a decision
procedure for conversion on arbitrary terms. -/
def derivedTypes (ok : Ready d) (w : Formed d g) (t a : Expr) : Prop :=
  descend.Derives (M := Formed (flat d).sig)
    (A := fun {r} _ x => WalkFor (fun _ _ => True) (flat d) r x)
    (Column.rule (cv := Conversion.direct) (share := fun _ _ => True)
      d (fun _ _ _ => .isTrue trivial) (flatReady ok)) w t (fun v => v.observes (fun ty _ => ty a))

theorem derivedTypes_eq (ok : Ready d) (w : Formed d g) :
    derivedTypes ok w = fun t a => Derivation Selected (.ty d g t a) := by
  funext t a
  apply propext
  refine (Column.derives_iff (cv := Conversion.direct) (share := fun _ _ => True)
    d (fun _ _ _ => .isTrue trivial) (flatReady ok) w t (fun ty _ => ty a)).trans ?_
  rw [flatAct]
  exact ⟨And.right,fun j => ⟨⟨a,j⟩,j⟩⟩

def inferType (ok : Ready d) (w : Formed d g) (t : Expr) : Answer d g t :=
  Access.infer d (flatReady ok) (flatAct d) w t

/-- The syntax rule may infer a different representative from the normalized
answer. This decides existence, not syntactic equality with the requested type. -/
@[inline] def Answer.origin {t} : Answer d g t → Decidable (∃ a, Origin d g t a)
  | .yes _ j _ => .isTrue (has_iff_origin.mp ⟨_,j⟩)
  | .no bad => .isFalse fun h => bad (has_iff_origin.mpr h)

#print axioms Column.check
end Yuta.Typing
