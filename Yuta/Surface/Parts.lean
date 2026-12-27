import Yuta.Surface.Halts
import Yuta.Surface.Calm

/-! **Putting parts together.** A part is checked while some of its names are
unknown: the holes of the Specs that it uses. Here the names of the part get
terms in two steps. `θ` gives them terms in which the holes are still constants
(`Unknown types` are families called `?H`). A filling `τ` gives each hole a
closed term, and `after τ θ` is both steps. What was found of `θ` once is true
of `after τ θ` for every `τ` that gives each hole a member of its type
(`Ground.here`). So a part is read once, whatever fills its holes. -/
namespace Surface.Reread
open UK2 UK2.Expr UK3
open _root_.Param (Sig Declared Decl Types)
open OneContext.Moves (Even El Ty Vals Shut Ev First Front SameTypes indicesFrom indicesSame indicesAt fieldsAt resultAt)
open OneContext.Many (erase eraseJoin eraseSub Each)

/-! ### Terms that a filling does not change -/

/-- The family that an unknown type is, until it is filled. -/
def unknown (k : String) : Bool := k.toList.head? == some '?'
mutual
/-- Without constants and unknown types. -/
def still : Expr → Bool
  | .univ _ | .var _ => true
  | .global _ => false
  | .pi _ _ a t | .lam _ _ a t | .sigma _ _ a t | .app a t => still a && still t
  | .pack a b c | .split a b c => still a && (still b && still c)
  | .fam k xs | .intro k _ xs => !unknown k && stills xs
  | .elim k _ m bs x => !unknown k && (still m && (stills bs && still x))
def stills : List Expr → Bool
  | [] => true
  | x::xs => still x && stills xs
end

/-- `τ` changes constants and unknown types only. -/
structure Fills (τ : SigMap) : Prop where
  steady : τ.Steady
  known : ∀ k, unknown k = false → τ.fam k = {name := k}

variable {τ θ : SigMap}

theorem Fills.still (F : Fills τ) (t : Expr) : still t = true → τ.act t = t := by
  induction t using Expr.rec (motive_2 := fun xs => stills xs = true → xs.map τ.act = xs) with
  | nil => rfl
  | cons _ _ a b => rename_i h; simp only [stills,Bool.and_eq_true] at h; rw [List.map_cons,a h.1,b h.2]
  | univ | var => intro; simp only [SigMap.act]
  | global => intro h; simp [Reread.still] at h
  | fam k xs a | intro k _ xs a =>
    intro h; simp only [Reread.still,Bool.and_eq_true,Bool.not_eq_true'] at h
    simp only [SigMap.act,F.known k h.1,a h.2,List.nil_append]
  | elim k p m bs x a b c =>
    intro h; simp only [Reread.still,Bool.and_eq_true,Bool.not_eq_true'] at h
    have id_ : ∀ c, Needs.idle {name := k} c = id := fun c => rfl
    simp only [SigMap.act,F.known k h.1,a h.2.1,b h.2.2.1,c h.2.2.2,id_,List.map_id,id]
    congr 1; simp
  | pack _ _ _ a b c | split _ _ _ a b c => intro h; simp only [Reread.still,Bool.and_eq_true] at h; simp only [SigMap.act,a h.1,b h.2.1,c h.2.2]
  | _ => intro h; simp only [Reread.still,Bool.and_eq_true] at h; simp_all [SigMap.act]

/-! ### Two steps -/

/-- First `θ`, then `τ`. -/
def after (τ θ : SigMap) : SigMap where
  fam := fun k => let f := θ.fam k; if unknown f.name then τ.fam f.name else {f with args := f.args.map τ.act}
  glob := fun k => τ.act (θ.glob k)

/-- What `θ` has to be like. An unknown type has no first arguments, and the
types of the first arguments are those of a closed family. -/
structure Bare (θ : SigMap) : Prop where
  bare : ∀ k, unknown (θ.fam k).name = true → (θ.fam k).args = [] ∧ (θ.fam k).types = []
  types : ∀ k, ∀ a ∈ (θ.fam k).types, still a = true

theorem afterUnknown {k} (h : unknown (θ.fam k).name = true) : (after τ θ).fam k = τ.fam (θ.fam k).name := by simp only [after]; rw [ite_eq_left h]
theorem afterKnown {k} (h : unknown (θ.fam k).name = false) : (after τ θ).fam k = {θ.fam k with args := (θ.fam k).args.map τ.act} := by
  simp only [after]; rw [ite_eq_right (by simp [h])]

theorem Fills.idle (F : Fills τ) (f : Needs) (h : ∀ a ∈ f.types, Reread.still a = true) (c t) :
    τ.act (f.idle c t) = ({f with args := f.args.map τ.act} : Needs).idle c (τ.act t) := by
  unfold Needs.idle
  have : ∀ qs : List (Expr × Nat), (∀ q ∈ qs, Reread.still q.1 = true) →
      τ.act (qs.foldr (fun (a,i) t => .lam c .index (UK2.subst (f.args.take i).reverse a) (lift 1 t)) t) =
      qs.foldr (fun (a,i) t => .lam c .index (UK2.subst ((f.args.map τ.act).take i).reverse a) (lift 1 t)) (τ.act t) := by
    intro qs
    induction qs with
    | nil => intro; rfl
    | cons q qs ih =>
      intro h
      simp only [List.foldr_cons,SigMap.act]
      rw [SigMap.actSub F.steady,SigMap.actLift F.steady,ih fun q m => h q (.tail _ m),F.still _ (h q (.head _)),List.map_reverse,List.map_take]
  exact this _ fun q m => h _ (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp m))

theorem actAfter (F : Fills τ) (B : Bare θ) (t : Expr) : (after τ θ).act t = τ.act (θ.act t) := by
  induction t using Expr.rec (motive_2 := fun xs => xs.map (after τ θ).act = (xs.map θ.act).map τ.act) with
  | nil => rfl
  | cons _ _ a b => simp only [List.map_cons,a,b]
  | global k => simp only [SigMap.act]; rfl
  | fam k xs a | intro k _ xs a =>
    simp only [SigMap.act]
    cases u : unknown (θ.fam k).name with
    | true => rw [afterUnknown u,(B.bare k u).1,a]; rfl
    | false => rw [afterKnown u,F.known _ u,a,List.map_append]; rfl
  | elim k p m bs x a b c =>
    simp only [SigMap.act]
    cases u : unknown (θ.fam k).name with
    | true =>
      have id_ : ∀ c, (θ.fam k).idle c = id := fun c => by unfold Needs.idle; rw [(B.bare k u).2]; rfl
      rw [afterUnknown u,a,b,c,(B.bare k u).1,id_,id_]
      simp
    | false =>
      have id_ : ∀ c, Needs.idle {name := (θ.fam k).name} c = id := fun c => rfl
      rw [afterKnown u,F.known _ u,a,b,c,F.idle _ (B.types k)]
      simp only [id_,List.map_id,id,List.length_map,List.length_nil,List.replicate_zero,List.nil_append,List.map_map]
      congr 1
      · exact List.map_congr_left fun t _ => (F.idle _ (B.types k) .once (θ.act t)).symm
  | _ => simp_all [SigMap.act]
theorem actsAfter (F : Fills τ) (B : Bare θ) (ts : List Expr) : ts.map (after τ θ).act = (ts.map θ.act).map τ.act := by
  rw [List.map_map]; exact List.map_congr_left fun t _ => actAfter F B t
theorem binderAfter (F : Fills τ) (B : Bare θ) (b : Binder) : (after τ θ).binder b = τ.binder (θ.binder b) := by unfold SigMap.binder; rw [actAfter F B]

/-! ### What is decided once -/

/-- Both compute to one term, up to the annotations. -/
def Level (a b : Expr) : Prop := ∃ x y, Star a x ∧ Star b y ∧ erase x = erase y
theorem Level.act (cl : τ.Steady) {a b} (h : Level a b) : Ev (τ.act a) (τ.act b) := by
  obtain ⟨x,y,p,q,e⟩ := h
  have p := Even.of (eraseJoin (SigMap.join cl p))
  have q := Even.of (eraseJoin (SigMap.join cl q))
  rw [actErase (θ := τ) x e] at p
  exact p.trans q.symm
theorem Level.refl (a) : Level a a := ⟨a,a,.refl,.refl,rfl⟩
/-- The same number of binders, whose types compute to the same. -/
def Levels (bs cs : Ctx) : Prop := Each Level (bs.map Binder.ty) (cs.map Binder.ty)
theorem Level.each (cl : τ.Steady) {xs ys} (h : Each Level xs ys) : Each Ev (xs.map τ.act) (ys.map τ.act) := by
  induction h with | nil => exact .nil | cons e _ ih => exact .cons (e.act cl) ih
theorem Levels.act (cl : τ.Steady) {bs cs} (h : Levels bs cs) : SameTypes (bs.map τ.binder) (cs.map τ.binder) := by
  have := Level.each cl h
  unfold SameTypes
  rw [List.map_map] at this ⊢
  rwa [List.map_map] at this ⊢

theorem evSubst {xs ys : List Expr} (h : Each Ev xs ys) (t : Expr) : Ev (UK2.subst xs t) (UK2.subst ys t) := by
  unfold OneContext.Moves.Ev
  rw [eraseSub,eraseSub]
  refine Even.inst (.refl _) ?_
  induction h with | nil => exact .nil | cons a _ ih => exact .cons a ih

theorem runWithin (t : Expr) : ∀ {n} {s r : Sub}, OneContext.within n t = true → (∀ i, i < n → s i = r i) → UK3.run s t = UK3.run r t := by
  have next : ∀ {n} {s r : Sub}, (∀ i, i < n → s i = r i) → ∀ i, i < n+1 → UK3.up s i = UK3.up r i := by
    intro n s r h i l
    cases i with
    | zero => rfl
    | succ i => exact congrArg (lift 1) (h i (by omega))
  induction t using Expr.rec (motive_2 := fun xs => ∀ {n} {s r : Sub}, OneContext.withinAll n xs = true → (∀ i, i < n → s i = r i) → xs.map (UK3.run s) = xs.map (UK3.run r)) with
  | nil => rfl
  | cons _ _ a b => rename_i h e; simp only [OneContext.withinAll,Bool.and_eq_true] at h; rw [List.map_cons,List.map_cons,a h.1 e,b h.2 e]
  | univ => intros; rw [runUniv,runUniv]
  | global => intros; rw [runGlobal,runGlobal]
  | var i => intro n s r h e; rw [runVar,runVar]; exact e i (by simpa [OneContext.within] using h)
  | pi _ _ _ _ a b => intro n s r h e; simp only [OneContext.within,Bool.and_eq_true] at h; rw [runPi,runPi,a h.1 e,b h.2 (next e)]
  | lam _ _ _ _ a b => intro n s r h e; simp only [OneContext.within,Bool.and_eq_true] at h; rw [runLam,runLam,a h.1 e,b h.2 (next e)]
  | sigma _ _ _ _ a b => intro n s r h e; simp only [OneContext.within,Bool.and_eq_true] at h; rw [runSigma,runSigma,a h.1 e,b h.2 (next e)]
  | app _ _ a b => intro n s r h e; simp only [OneContext.within,Bool.and_eq_true] at h; rw [runApp,runApp,a h.1 e,b h.2 e]
  | pack _ _ _ a b c => intro n s r h e; simp only [OneContext.within,Bool.and_eq_true] at h; rw [runPack,runPack,a h.1.1 e,b h.1.2 e,c h.2 e]
  | split _ _ _ a b c => intro n s r h e; simp only [OneContext.within,Bool.and_eq_true] at h; rw [runSplit,runSplit,a h.1.1 e,b h.1.2 (next e),c h.2 (next (next e))]
  | fam _ _ a => intro n s r h e; simp only [OneContext.within] at h; rw [runFam,runFam,a h e]
  | intro _ _ _ a => intro n s r h e; simp only [OneContext.within] at h; rw [runIntro,runIntro,a h e]
  | elim _ _ _ _ _ a b c => intro n s r h e; simp only [OneContext.within,Bool.and_eq_true] at h; rw [runElim,runElim,a h.1.1 e,b h.1.2 e,c h.2 e]

/-- `t` is a member of `a` for every value of the holes `g`, which are called `hs` in both. -/
def Open (D : Sig) (g : Ctx) (hs : List Expr) (t a : Expr) : Prop :=
  ∃ t' a', Types D g t' a' ∧ (still t' = true ∧ OneContext.within g.length t' = true) ∧ (still a' = true ∧ OneContext.within g.length a' = true) ∧
    Level (UK2.subst hs t') t ∧ Level (UK2.subst hs a') a

/-- The holes `g`, called `hs`, have the values `σ` in the table `L`, and `τ` says so. -/
structure Given (D L : Sig) (g : Ctx) (hs : List Expr) (τ : SigMap) (σ : Sub) : Prop where
  fills : Fills τ
  grow : ∀ {t a}, Types D g t a → Types L g t a
  typed : _root_.Param.Maps L σ g []
  size : hs.length = g.length
  same : ∀ i h, hs[i]? = some h → Ev (σ i) (τ.act h)
  find : ∀ k f, D.find k = some f → L.find k = some f

/-- A term of the part, with the values in place of the holes. -/
theorem Given.term {D L : Sig} {g hs σ u} (G : Given D L g hs τ σ) (s : still u = true) (w : OneContext.within g.length u = true) :
    Ev (UK3.run σ u) (τ.act (UK2.subst hs u)) := by
  rw [SigMap.actSub G.fills.steady,G.fills.still _ s,← runPlug,
    runWithin u (s := σ) (r := plug ((List.range hs.length).map σ)) w (fun i l => by simp [plug,G.size,l]),runPlug,runPlug]
  refine evSubst ?_ u
  have go : ∀ (ys : List Expr) (r : Sub), (∀ i h, ys[i]? = some h → Ev (r i) (τ.act h)) → Each Ev ((List.range ys.length).map r) (ys.map τ.act) := by
    intro ys
    induction ys with
    | nil => intros; exact .nil
    | cons y ys ih =>
      intro r e
      rw [List.length_cons,List.range_succ_eq_map,List.map_cons,List.map_map,List.map_cons]
      exact .cons (e 0 y rfl) (ih (r ∘ Nat.succ) fun i h q => e (i+1) h (by simpa using q))
  exact go hs σ G.same

theorem Open.given {D L : Sig} {g hs σ t a} (G : Given D L g hs τ σ) (d : Declared L) (full : L.holes = []) (h : Open D g hs t a) :
    El L.fams (τ.act t) (τ.act a) := by
  obtain ⟨t',a',j,⟨st,wt⟩,⟨sa,wa⟩,et,ea⟩ := h
  have j := _root_.Param.substitution d.tidy (G.grow j) G.typed
  exact ((El.of d full j).conv ((G.term sa wa).trans (ea.act G.fills.steady))).even ((G.term st wt).trans (et.act G.fills.steady))

/-- The same of a list of arguments. -/
def OpenAll (D : Sig) (g : Ctx) (hs : List Expr) : List Expr → Ctx → List Expr → Prop
  | _,[],[] => True
  | seen,b::bs,x::xs => Open D g hs x (UK2.subst seen b.ty) ∧ OpenAll D g hs (x::seen) bs xs
  | _,_,_ => False
theorem OpenAll.given {D L : Sig} {g hs σ} (G : Given D L g hs τ σ) (d : Declared L) (full : L.holes = []) :
    ∀ {bs seen ys}, OpenAll D g hs seen bs ys → Vals L.fams (seen.map τ.act) (bs.map τ.binder) (ys.map τ.act)
  | [],_,[],_ => trivial
  | b::bs,seen,y::ys,h => ⟨by have := h.1.given G d full; rwa [SigMap.actSub G.fills.steady] at this,OpenAll.given G d full h.2⟩
  | [],_,_::_,h => h.elim
  | _::_,_,[],h => h.elim

theorem shutAct (cl : τ.Steady) {t : Expr} (h : ∀ s, UK3.run s t = t) (s : Sub) : UK3.run s (τ.act t) = τ.act t := by
  have e : τ.act t = UK3.run (fun _ => .univ 0) (τ.act t) := by
    conv => lhs; rw [← h fun _ => .univ 0,SigMap.actRun cl]
    congr 1; funext i; simp [SigMap.act]
  rw [e,runRun]
  congr 1; funext i; simp [runUniv]

/-! ### Families -/

theorem plugAct (xs : List Expr) : τ.act ∘ plug xs = plug (xs.map τ.act) := by
  funext i
  simp only [Function.comp_apply,plug,List.getElem?_map,List.length_map]
  cases xs[i]? <;> simp [SigMap.act]
theorem raisesAct (cl : τ.Steady) (s : Sub) : ∀ n, τ.act ∘ raises s n = raises (τ.act ∘ s) n
  | 0 => rfl
  | n+1 => by
    show τ.act ∘ UK3.up (raises s n) = UK3.up (raises (τ.act ∘ s) n)
    rw [← raisesAct cl s n]
    funext i
    cases i with
    | zero => simp [UK3.up,SigMap.act]
    | succ i => exact SigMap.actLift cl 1 _
theorem telAct (cl : τ.Steady) : ∀ (bs : Ctx) (s : Sub), (tel s bs).map τ.binder = tel (τ.act ∘ s) (bs.map τ.binder)
  | [],_ => rfl
  | b::bs,s => by
    simp only [tel,List.map_cons]
    rw [telAct cl bs,show τ.act ∘ UK3.up s = UK3.up (τ.act ∘ s) from raisesAct cl s 1]
    congr 1
    simp only [SigMap.binder,onBinder,SigMap.actRun cl]

/-- A declaration without constants and unknown types. -/
def stillDecl (f : Decl) : Bool := !unknown f.name && (stills f.shape.indices && f.shape.rows.all fun r =>
  stills r.result && r.fields.all fun | .stored b => still b.ty | .child _ ix => stills ix)

theorem stillMem : ∀ {xs : List Expr}, stills xs = true → ∀ x ∈ xs, still x = true
  | _::_,h,_,m => by
    simp only [stills,Bool.and_eq_true] at h
    cases m with | head => exact h.1 | tail _ m => exact stillMem h.2 _ m
theorem Fills.binders (F : Fills τ) {bs : Ctx} (h : ∀ b ∈ bs, Reread.still b.ty = true) : bs.map τ.binder = bs :=
  (List.map_congr_left fun b m => by unfold SigMap.binder; rw [F.still _ (h b m)]; rfl).trans (List.map_id _)
theorem Fills.terms (F : Fills τ) {xs : List Expr} (h : ∀ x ∈ xs, Reread.still x = true) : xs.map τ.act = xs :=
  (List.map_congr_left fun x m => F.still _ (h x m)).trans (List.map_id _)

section
variable {f : Decl} (F : Fills τ) (h : stillDecl f = true)
include h
theorem stillIndices : ∀ b ∈ f.shape.indices.map Binder.index, still b.ty = true := by
  intro b m
  obtain ⟨a,m',rfl⟩ := List.mem_map.mp m
  simp only [stillDecl,Bool.and_eq_true] at h
  exact stillMem h.2.1 _ m'
theorem stillFields {r} (m : r ∈ f.shape.rows) {k} (n : unknown k = false) : ∀ b ∈ r.fields.map (Field.binding k), still b.ty = true := by
  intro b q
  obtain ⟨a,q',rfl⟩ := List.mem_map.mp q
  simp only [stillDecl,Bool.and_eq_true,List.all_eq_true] at h
  have := (h.2.2 r m).2 a q'
  cases a with
  | stored => exact this
  | child => simp only [Field.binding,still,n,this]; rfl
theorem stillResult {r} (m : r ∈ f.shape.rows) : ∀ x ∈ r.result, still x = true := by
  simp only [stillDecl,Bool.and_eq_true,List.all_eq_true] at h
  exact stillMem (h.2.2 r m).1
include F
theorem indicesFilled (as : List Expr) : indicesAt f (as.map τ.act) = (indicesAt f as).map τ.binder := by
  unfold indicesAt
  rw [telAct F.steady,plugAct,F.binders fun b m => stillIndices h b (by rw [List.map_drop] at m; exact List.mem_of_mem_drop m),List.map_reverse]
theorem rowsFilled {k} (n : unknown k = false) (as : List Expr) {r} (m : r ∈ f.shape.rows) :
    fieldsAt f k (as.map τ.act) r = (fieldsAt f k as r).map τ.binder ∧ resultAt f (as.map τ.act) r = (resultAt f as r).map τ.act := by
  unfold fieldsAt resultAt
  refine ⟨?_,?_⟩
  · rw [telAct F.steady,plugAct,F.binders fun b q => stillFields h m n b (by rw [List.map_drop] at q; exact List.mem_of_mem_drop q),List.map_reverse]
  · rw [List.map_map]
    refine List.map_congr_left fun x q => ?_
    simp only [Function.comp_apply]
    rw [SigMap.actRun F.steady,raisesAct F.steady,plugAct,List.map_reverse,F.still x (stillResult h m x (List.mem_of_mem_drop q))]
end

/-! ### A part -/

/-- Nothing is known yet, and there are no unknown values. -/
def startOf (w : World) : Case := {env := w.env.toEnv}

/-- **What is decided of a part, once.** `D` is its table of families, `g` are
its holes, which are called `hs`, and `v` is a way to read its world. Nothing
here says what fills a hole. -/
structure Ground (D : Sig) (g : Ctx) (hs : List Expr) (θ : SigMap) (v : View) : Prop where
  known : Known v v.w.env.families
  bodies : ∀ k, v.bodies k = none
  steady : θ.Steady
  bare : Bare θ
  sized : ∀ k, unknown (θ.fam k).name = false → ∃ f, D.find (θ.fam k).name = some f ∧ (θ.fam k).args.length = f.params
  table : ∀ k f, D.find k = some f → stillDecl f = true
  defs : ∀ k t, v.w.defs.lookup k = some t → Level (θ.glob k) (θ.act t)
  tables : ∀ k b f, v.w.env.families.lookup k = some (b,f) → (unknown (θ.fam k).name = true ∧ Hidden v k) ∨ (unknown (θ.fam k).name = false ∧
    ∃ g', D.find (θ.fam k).name = some g' ∧ (θ.fam k).args.length = g'.params ∧ OpenAll D g hs [] ((g'.shape.indices.take g'.params).map Binder.index) (θ.fam k).args ∧
      RowsBy Level (rowsAt θ k g') (rowsOf θ k f) ∧ Levels (indicesAt g' (θ.fam k).args) ((f.indices.map Binder.index).map θ.binder))
  insts : ∀ i ∈ v.w.insts, ∀ b f, v.w.env.families.lookup i.family = some (b,f) →
    OpenAll D g hs [] ((f.indices.take i.sort.length).map fun a => θ.binder (.index a)) (i.sort.map θ.act)
  fns : ∀ k e f, (k,e) ∈ v.w.fns → e.state = .done f → Open D g hs (θ.glob f.key) (θ.act f.ty)
  names : ∀ x ∈ v.w.env.globals, Plain x.name
  typed : ∀ x ∈ v.w.env.globals, x.source = .external → In Plain 0 x.binding.ty ∧ Open D g hs (θ.glob x.name) (θ.act x.binding.ty)

/-- **What has to hold of what fills the holes.** Each has the type of its hole
(`given`), and an unknown type becomes a family with the same indices. If that
type and another refer to each other, they are one family of the kernel, and
what is fixed of it goes on with the index that tells them apart. -/
structure Fit (D L : Sig) (g : Ctx) (hs : List Expr) (θ : SigMap) (v : View) (τ : SigMap) (σ : Sub) : Prop where
  given : Given D L g hs τ σ
  alike : ∀ k k', unknown k = true → unknown k' = true → (τ.fam k).name = (τ.fam k').name → (τ.fam k).args.length = (τ.fam k').args.length
  apart : ∀ k f, unknown k = true → D.find (τ.fam k).name = some f → (τ.fam k).args.length = f.params
  types : ∀ k b f, v.w.env.families.lookup k = some (b,f) → unknown (θ.fam k).name = true → ∃ g', L.find (τ.fam (θ.fam k).name).name = some g' ∧
    Front L.fams g' (τ.fam (θ.fam k).name).args ∧ SameTypes (indicesFrom g' (τ.fam (θ.fam k).name).args) ((f.indices.map Binder.index).map (after τ θ).binder)

section
variable {D L : Sig} {g : Ctx} {hs : List Expr} {σ : Sub} {v : View} (G : Ground D g hs θ v) (F : Fit D L g hs θ v τ σ)
include G F

theorem Ground.closed : (after τ θ).Closed := by
  have st := F.given.fills.steady
  refine ⟨fun k s => shutAct st (G.steady.glob k) s,fun k a m s => ?_,fun k => ?_,fun k => ?_,fun k k' e => ?_⟩
  · cases u : unknown (θ.fam k).name with
    | true => rw [afterUnknown u] at m; exact st.args _ a m s
    | false =>
      rw [afterKnown u] at m
      obtain ⟨x,m',rfl⟩ := List.mem_map.mp m
      exact shutAct st (G.steady.args k x m') s
  · cases u : unknown (θ.fam k).name with
    | true => rw [afterUnknown u]; exact st.types _
    | false => rw [afterKnown u]; exact ⟨by simpa using (G.steady.types k).1,(G.steady.types k).2⟩
  · cases u : unknown (θ.fam k).name with
    | true => rw [afterUnknown u]; exact st.even _
    | false => rw [afterKnown u]; simpa using G.steady.even k
  · cases u : unknown (θ.fam k).name with
    | true =>
      cases u' : unknown (θ.fam k').name with
      | true => rw [afterUnknown u,afterUnknown u'] at *; exact F.alike _ _ u u' e
      | false =>
        obtain ⟨f,a,b⟩ := G.sized k' u'
        rw [afterUnknown u,afterKnown u'] at *
        rw [F.apart _ f u (e ▸ a),← b,List.length_map]
    | false =>
      obtain ⟨f,a,b⟩ := G.sized k u
      cases u' : unknown (θ.fam k').name with
      | true =>
        rw [afterKnown u,afterUnknown u'] at *
        rw [F.apart _ f u' (e ▸ a),← b,List.length_map]
      | false =>
        obtain ⟨f',a',b'⟩ := G.sized k' u'
        rw [afterKnown u,afterKnown u'] at *
        have e : (θ.fam k).name = (θ.fam k').name := e
        rw [e] at a; cases a.symm.trans a'
        rw [List.length_map,List.length_map,b,b']

/-- **A part that was read once is right for everything that can fill its holes.** -/
theorem Ground.right (d : Declared L) (full : L.holes = []) : Right (after τ θ) L v v.w.env.families := by
  have cl := G.closed F
  have fl := F.given.fills
  have act := actAfter fl G.bare
  have binders : ∀ bs : Ctx, bs.map (after τ θ).binder = (bs.map θ.binder).map τ.binder := fun bs => by
    rw [List.map_map]; exact List.map_congr_left fun b _ => binderAfter fl G.bare b
  refine ⟨⟨cl,fun k i t h => by rw [G.bodies] at h; cases h⟩,fun k t h => ?_,fun k b f h => ?_,fun i m b f h => ?_,fun k e f m h => ?_⟩
  · unfold Agree; rw [act,act]; exact (by rw [SigMap.act]; exact G.defs k t h : Level (θ.act (.global k)) (θ.act t)).act fl.steady
  · rcases G.tables k b f h with ⟨u,hid⟩ | ⟨u,g',a,size,b,c,e⟩
    · obtain ⟨g',a,b,c⟩ := F.types k b f h u
      exact ⟨g',by rw [afterUnknown u]; exact a,by rw [afterUnknown u]; exact b,fun n => (n hid).elim,fun n => (n hid).elim,by rw [afterUnknown u]; exact c⟩
    · have sd := G.table _ _ a
      have len : ((after τ θ).fam k).args.length = g'.params := by rw [afterKnown u]; simpa using size
      refine ⟨g',by rw [afterKnown u]; exact F.given.find _ _ a,First.front ⟨len,?_,cl.args k⟩,fun _ => len,fun _ => ?_,?_⟩

      · have := b.given F.given d full
        rw [fl.binders fun b m => stillIndices sd b (by rw [List.map_take] at m; exact List.mem_of_mem_take m)] at this
        rw [afterKnown u]; exact this
      · have : rowsAt (after τ θ) k g' = (rowsAt θ k g').map fun p => (p.1.map τ.binder,p.2.map τ.act) := by
          unfold rowsAt
          rw [List.map_map,afterKnown u]
          refine List.map_congr_left fun r m => ?_
          have := rowsFilled fl sd u (θ.fam k).args m
          exact Prod.ext this.1 this.2
        have that : rowsOf (after τ θ) k f = (rowsOf θ k f).map fun p => (p.1.map τ.binder,p.2.map τ.act) := by
          unfold rowsOf
          rw [List.map_map]
          refine List.map_congr_left fun r _ => ?_
          simp only [Function.comp_apply]
          rw [binders,actsAfter fl G.bare]
        rw [this,that]
        refine ⟨by simpa using c.1,fun j x y a b => ?_⟩
        rw [List.getElem?_map] at a b
        obtain ⟨x,a',rfl⟩ := Option.map_eq_some_iff.mp a
        obtain ⟨y,b',rfl⟩ := Option.map_eq_some_iff.mp b
        have := c.2 j x y a' b'
        exact ⟨Levels.act fl.steady this.1,Level.each fl.steady this.2⟩
      · rw [indicesSame len,afterKnown u,binders]
        show SameTypes (indicesAt g' ((θ.fam k).args.map τ.act)) _
        rw [indicesFilled fl sd]; exact e.act fl.steady
  · have := (G.insts i m b f h).given F.given d full
    rw [actsAfter fl G.bare]
    rw [List.map_map] at this
    have e : (τ.binder ∘ fun a => θ.binder (.index a)) = fun a => (after τ θ).binder (.index a) := funext fun a => (binderAfter fl G.bare _).symm
    rw [e] at this; exact this
  · rw [act]; exact (G.fns k e f m h).given F.given d full

theorem Ground.here (d : Declared L) (full : L.holes = []) {M : Marks} (mk : Marked M (after τ θ) v v.w.env.families) (none_ : v.vars = []) :
    Here L M Plain (after τ θ) v (startOf v.w) := by
  refine ⟨⟨G.known,fun _ h => h,fun n h => (h.1 n rfl).elim,fun n h => (h.2.1 n rfl).elim,fun x m => ?_,fun _ h => (by cases h),fun x m e _ => (G.typed x m e).1,fun _ h => (by rw [none_] at h; cases h),
      ⟨fun n h => (h.2.2 n rfl).elim,fun x i n e => ((G.names x i).2.2 n e).elim,fun _ i => by cases i⟩,fun _ i => by cases i⟩,
    ⟨G.right F d full,fun _ h => (by cases h),fun x m e _ => ?_,fun _ h => (by rw [none_] at h; cases h),fun _ i => by cases i⟩,mk⟩
  · have := G.names x m
    exact ⟨fun n e => (this.1 n e).elim,fun n e => (this.2.1 n e).elim⟩
  · rw [actAfter F.given.fills G.bare]; exact (G.typed x m e).2.given F.given d full
end

/-! ### What the kernel's linking gives -/

/-- **`linkAll` gives such values.** When no hole is left, what the entries of
the part stand for in the result is what they stood for in the part, with
closed members of the types of the holes in their place. So `same` and what
`Fit` says of unknown types is all that is left to compare. -/
theorem linkedValues {D : OneContext.Fams} {is : List OneContext.Item} (l : OneContext.Linked D is) (w : OneContext.Whole l.out.items) :
    ∃ σ, _root_.Param.Maps D.sig σ (OneContext.scope is).ctx [] ∧ ∀ i, l.out.scope.sub (l.ren.to i) = UK3.run σ ((OneContext.scope is).sub i) := by
  obtain ⟨T,f,e⟩ := l.ext
  cases f with
  | @mk σ h m =>
    have z : h = [] := by
      have := e.ctx
      rw [l.out.eq,OneContext.wholeCtx w] at this
      exact this.symm
    subst z
    exact ⟨σ,m.typed,fun i => congrFun e.sub i⟩

/-- An entry of a part, in the linked program: what `after τ θ` says of its name
is what the kernel has for it. -/
theorem linkedEntry {D : OneContext.Fams} {is : List OneContext.Item} {P : Sig} {l : OneContext.Linked D is} {hs σ k i}
    (G : Given P D.sig (OneContext.scope is).ctx hs τ σ) (e : l.out.scope.sub (l.ren.to i) = UK3.run σ ((OneContext.scope is).sub i))
    (s : still ((OneContext.scope is).sub i) = true) (w : OneContext.within (OneContext.scope is).ctx.length ((OneContext.scope is).sub i) = true)
    (h : θ.glob k = UK2.subst hs ((OneContext.scope is).sub i)) : Ev (l.out.scope.sub (l.ren.to i)) ((after τ θ).glob k) := by
  rw [e]; show Ev _ (τ.act (θ.glob k)); rw [h]; exact G.term s w

/-! ### Several parts -/

/-- How a module reads a declaration. -/
def viewOf (all : List Module) (w : World) (m : Module) (tps : List (String × TRef)) (law : Bool) : View :=
  {w, all, mods := visible all m, tps, law}
/-- The ways in which the modules read. -/
def Views (all : List Module) (w : World) (m : String) (v : View) : Prop := ∃ mod ∈ all, mod.name = m ∧ ∃ tps law, v = viewOf all w mod tps law

/-- A part, as it was read: the modules that it saw, its world, and what its names are in the linked program. -/
structure Piece where
  mods : List Module
  world : World
  map : SigMap
def Joined (ps : List Piece) : Views₀ := fun θ c m v => ∃ p ∈ ps, θ = p.map ∧ c = startOf p.world ∧ Views p.mods p.world m v

/-- The part read the body `b` of `g` of the module `m`, as the function `f`. What fills the holes does not occur here. -/
def Read (mods : List Module) (w : World) (f : FnInfo) (m : String) (g : FnDecl) (b : Syn) : Prop :=
  ∃ p name own whole r, Views mods w m own ∧ w.defs.lookup f.key = some whole ∧
    enter p name own b (g.params.map nameOf) f.ty whole [] own (startOf w) = .ok r ∧ noFn b = true

/-- **Parts that were read apart make one program.** For a name `x` that a part
uses, some part read the body that the source runs (`Read`), and both parts have
the same kernel term and the same type for it. -/
theorem Program.join {s : Sig} {M : Marks} {all : List Module} {ps : List Piece}
    (here : ∀ p ∈ ps, ∀ m v, Views p.mods p.world m v → Here s M Plain p.map v (startOf p.world))
    (names : ∀ p ∈ ps, ∀ m v x f, Views p.mods p.world m v → Names v x f → (x == "refl") = false ∧ isUpper x = false)
    (told : ∀ p ∈ ps, ∀ m v x f m' d b, Views p.mods p.world m v → Names v x f → Meaning.body all m x = some (m',d) → d.body = some b →
      (∃ pos, b = .name pos "refl" [] ∧ "refl" ∉ d.params.map nameOf ∧ Ends s M d.params.length (p.map.act f.ty)) ∨
      ∃ q ∈ ps, ∃ f', (∃ k e, (k,e) ∈ q.world.fns ∧ e.state = .done f') ∧ Read q.mods q.world f' m' d b ∧
        Ev (p.map.glob f.key) (q.map.glob f'.key) ∧ Ev (p.map.act f.ty) (q.map.act f'.ty)) :
    Program s M all (Joined ps) where
  here := fun ⟨p,h,a,b,vw⟩ => by
    subst a b
    have H := here p h _ _ vw
    obtain ⟨mod,_,_,tps,law,e⟩ := vw
    exact ⟨rfl,by rw [e]; rfl,H⟩
  names := fun ⟨p,h,_,_,vw⟩ nm => names p h _ _ _ _ vw nm
  told := fun {_ _ _ _ _ f _ _ _} ⟨p,h,a,b,vw⟩ nm hb db => by
    subst a b
    rcases told p h _ _ _ _ _ _ _ vw nm hb db with l | ⟨q,hq,f',⟨k,e,mem,st⟩,⟨pos,name,own,whole,r,vo,df,en,no⟩,eg,et⟩
    · exact .inl l
    have H := here q hq _ _ vo
    have w : own.w = q.world := by obtain ⟨mod,_,_,tps,law,e⟩ := vo; rw [e]; rfl
    have mem : (k,e) ∈ own.w.fns := w ▸ mem
    have df : own.w.defs.lookup f'.key = some whole := w ▸ df
    refine .inr ⟨q.map,startOf q.world,own,f'.ty,whole,⟨q,hq,rfl,rfl,vo⟩,⟨(H.made.known.fns _ _ _ mem st).2,fun θ h => by cases h; exact (H.good.right.fns _ _ _ mem st).ty⟩,
      et,(H.made.known.defs _ _ df).2,?_,pos,name,own,r,H,en,fun _ _ _ _ _ _ => Calm.rests no _ _⟩
    exact (by rw [SigMap.act,SigMap.act]; exact eg : Ev (p.map.act (.global f.key)) (q.map.act (.global f'.key))).trans (H.good.right.defs _ _ df)
#print axioms Ground.here
#print axioms linkedValues
#print axioms linkedEntry
#print axioms Program.join
end Surface.Reread
