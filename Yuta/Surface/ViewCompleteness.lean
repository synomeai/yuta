import Yuta.Surface.Completeness

/-! From the type of the normal form to successful surface decoding.
Only live fields need a readable type. Erased parameters may occur on
one side alone and indices may mention previously erased arguments. -/
namespace Surface
open Yuta.Term Yuta.Observation

mutual
inductive FitsView (w : World) : Expr → View → Prop where
  | both {l r : YutaUsage.Grant} {a b x y} : l.live = true → r.live = true →
      FitsView w a x → FitsView w b y → FitsView w (.sigma l r a b) (.pair [x,y])
  | left {l r : YutaUsage.Grant} {a b x} : l.live = true → r.live = false →
      FitsView w a x → FitsView w (.sigma l r a b) (.pair [x])
  | right {l r : YutaUsage.Grant} {a b y} : l.live = false → r.live = true →
      FitsView w b y → FitsView w (.sigma l r a b) (.pair [y])
  | erased {l r : YutaUsage.Grant} {a b} : l.live = false → r.live = false →
      FitsView w (.sigma l r a b) (.pair [])
  | node {k need flag f j row xs is} :
      w.env.kernel.needs.get? k = some need →
      w.env.families.lookup k = some (flag,f) → f.rows[j]? = some row →
      FitsFields w k row.fields xs → FitsView w (.fam k is) (.node need.name j xs)
inductive FitsFields (w : World) : String → List Field → List View → Prop where
  | nil {k} : FitsFields w k [] []
  | skip {k} {f : Field} {fs xs} : (f.binding k).mode.live = false →
      FitsFields w k fs xs → FitsFields w k (f::fs) xs
  | keep {k} {f : Field} {fs x xs} : (f.binding k).mode.live = true →
      FitsView w (f.binding k).ty x → FitsFields w k fs xs → FitsFields w k (f::fs) (x::xs)
end

private def loop (w : World) (k : String) (fs : List Field) (xs : List View) (acc : Array Expr) :
    Option (List (Expr → Option Expr) × Array Expr) :=
  forIn fs (xs.map fun x t => w.readView t x, acc) fun (field : Field) s =>
    let b := field.binding k
    if b.mode.live then
      match s.1 with
      | read::tail => do return .yield (tail,s.2.push (← read b.ty))
      | _ => none
    else some (.yield (s.1,s.2.push (.global "_")))

theorem FitsView.read {w : World} {ty v} (ok : FitsView w ty v) :
    ∃ result, w.readView ty v = some result := by
  induction ok using FitsView.rec
    (motive_2 := fun k fs xs _ => ∀ acc, ∃ out, loop w k fs xs acc = some ([],out)) with
  | both l r _ _ ix iy =>
    obtain ⟨_,hx⟩ := ix
    obtain ⟨_,hy⟩ := iy
    simp [World.readView,l,r,hx,hy]
  | left l r _ ix | right l r _ ix =>
    obtain ⟨_,hx⟩ := ix
    simp [World.readView,l,r,hx]
  | erased l r => simp [World.readView,l,r]
  | node need fam row _ ih =>
    obtain ⟨out,h⟩ := ih #[]
    unfold loop at h
    simp at need h
    simp [World.readView,need,fam,row]
    simp only [guard, ↓reduceIte, pure, Option.bind_some]
    refine ⟨_,Option.bind_eq_some_iff.mpr ⟨([],out),?_,rfl⟩⟩
    rw [← h]
    congr 1

  | nil acc => exact ⟨acc,rfl⟩
  | skip h _ ih acc =>
    obtain ⟨out,e⟩ := ih (acc.push (.global "_"))
    exact ⟨out,by simpa [loop,List.forIn_cons,h] using e⟩
  | keep h _ _ ix ih acc =>
    obtain ⟨x,hx⟩ := ix
    obtain ⟨out,e⟩ := ih (acc.push x)
    exact ⟨out,by simpa [loop,List.forIn_cons,h,hx] using e⟩

theorem World.runWith_of_shape {α : Type} {w world : World} {key : String}
    {inputs : List α} {read : α → Err Syn} {scope call ty view}
    (args : w.Inputs key inputs read world scope call ty)
    (ok : world.env.kernel.Displayable call ty view)
    (shape : FitsView world ty view) :
    ∃ text, w.runWith key inputs read = .ok text := by
  exact (w.runWith_succeeds_iff ..).mpr
    ⟨world,scope,call,ty,view,args,ok,Option.isSome_iff_exists.mpr shape.read⟩

theorem World.run_of_shape {w world : World} {key : String}
    {inputs : List String} {scope call ty view}
    (args : w.Inputs key inputs parseTerm world scope call ty)
    (ok : world.env.kernel.Displayable call ty view)
    (shape : FitsView world ty view) :
    ∃ text, w.run key inputs = .ok text :=
  World.runWith_of_shape args ok shape

#print axioms FitsView.read
#print axioms World.run_of_shape

open _root_.Yuta.Metatheory _root_.Yuta.Typing
abbrev ViewRelation := Expr → Expr → Prop
inductive Aligned (R : ViewRelation) (k : String) : List Field → List Binder → Prop where
  | nil : Aligned R k [] []
  | drop {b : Binder} {fs bs} : b.mode.live = false → Aligned R k fs bs → Aligned R k fs (b::bs)
  | skip {f : Field} {fs bs} : (f.binding k).mode.live = false → Aligned R k fs bs → Aligned R k (f::fs) bs
  | keep {f : Field} {b : Binder} {fs bs} : (f.binding k).mode.live = true →
      b.mode.live = true → (∀ seen, R (f.binding k).ty (Yuta.Term.subst seen b.ty)) →
      Aligned R k fs bs → Aligned R k (f::fs) (b::bs)

/-- A sufficient simulation between surface and kernel types, independent
of evaluation. Its field obligations range over arbitrary substitutions. -/
structure Schema (w : World) (R : ViewRelation) : Prop where
  pair : ∀ {s t l r a b}, R s t → Join (.sigma l r a b) t →
    ∃ x y, s = .sigma l r x y ∧ (l.live = true → R x a) ∧
      (r.live = true → ∀ z, R y (Yuta.Term.subst [z] b))
  node : ∀ {s t g is} {f : _root_.Yuta.Typing.Decl} {j : Nat} {row : Yuta.Term.Row}, R s t → Join (.fam g is) t →
    w.env.kernel.fams.sig.find g = some f → f.shape.rows[j]? = some row →
    ∃ k args, ∃ need : Needs, ∃ flag, ∃ decl : Yuta.Term.Family, ∃ fields : Yuta.Term.Row, s = .fam k args ∧ w.env.kernel.needs.get? k = some need ∧
      need.name = g ∧ w.env.families.lookup k = some (flag,decl) ∧ decl.rows[j]? = some fields ∧
      Aligned R k fields.fields (row.fields.map (Field.binding g))

def ReadableAt (w : World) (R : ViewRelation) (n : Nat) :=
  ∀ {a b x v}, R a b → Types w.env.kernel.fams.sig w.env.kernel.module.scope.ctx x b →
    payload w.env.kernel.families n x = .ok v → FitsView w a v

def keptFields (bs : List Binder) (xs : List Expr) :=
  retained ((bs.zip xs).map fun (b,x) => (b.mode,x))

theorem Aligned.fits {w : World} {R : ViewRelation} {n k fs bs} (ih : ReadableAt w R n)
    (align : Aligned R k fs bs) {seen xs vs}
    (typed : Insts w.env.kernel.fams.sig w.env.kernel.module.scope.ctx seen bs xs)
    (hit : (keptFields bs xs).mapM (payload w.env.kernel.families n) = .ok vs) :
    FitsFields w k fs vs := by
  induction align generalizing seen xs vs with
  | nil =>
    cases typed
    change Except.ok (ε := String) [] = .ok vs at hit
    cases hit
    exact .nil
  | skip h _ rec => exact .skip h (rec typed hit)
  | drop h _ rec =>
    cases typed with
    | cons a rest =>
      simp only [keptFields,List.zip_cons_cons,List.map_cons,retained,List.flatMap_cons,
        Yuta.Observation.visible,h,Bool.false_eq_true,↓reduceIte,List.nil_append] at hit
      exact rec rest hit
  | keep h m rel _ rec =>
    cases typed with
    | cons a rest =>
      simp only [keptFields,List.zip_cons_cons,List.map_cons,retained,List.flatMap_cons,
        Yuta.Observation.visible,m,↓reduceIte,List.cons_append,List.nil_append,List.mapM_cons] at hit
      obtain ⟨v,hv,h'⟩ := bindOK.mp hit
      obtain ⟨vs',tail,e⟩ := bindOK.mp h'
      cases e
      exact .keep h (ih (rel _) a hv) (rec rest tail)

theorem Schema.readable {w : World} {R : ViewRelation} (shape : Schema w R) (n : Nat) :
    ReadableAt w R n := by
  induction n with
  | zero => intro _ _ _ _ _ _ h; contradiction
  | succ n ih =>
    intro s t x v rel typed hit
    cases x <;> try contradiction
    case intro g j xs =>
      obtain ⟨f,row,found,tag,args,p⟩ := typed.form
      obtain ⟨k,is,need,flag,decl,fields,rfl,needs,rfl,fam,row',aligned⟩ := shape.node rel p found tag
      have h := Machine.findFamily found
      unfold Kernel.families at hit
      rw [payload,h] at hit
      simp only [Bind.bind, Except.bind, tag] at hit
      split at hit <;> try contradiction
      obtain ⟨vs,hvs,e⟩ := bindOK.mp hit
      cases e
      refine .node needs fam row' (aligned.fits ih args ?_)
      simpa [Kernel.families,keptFields,List.zip_map_left,List.map_map,Function.comp_def] using hvs
    case pack ann x y =>
      cases ann <;> try contradiction
      case sigma l r a b =>
        obtain ⟨l',r',A,B,z,args,p⟩ := typed.form
        obtain ⟨rfl,rfl,_,_⟩ := z.sigma
        obtain ⟨a',b',rfl,left,right⟩ := shape.pair rel (z.symm.trans p)
        cases args with
        | cons tx rest =>
          cases rest with
          | cons ty _ =>
            rw [runEmpty,id_eq] at tx
            rw [payload] at hit
            cases hl : l.live <;> cases hr : r.live <;>
              simp only [Yuta.Observation.visible,hl,hr,Bool.false_eq_true,↓reduceIte,List.nil_append,List.cons_append,List.mapM_cons,List.mapM_nil,bindOK,pureOK] at hit
            · obtain ⟨_,rfl,rfl⟩ := hit
              exact .erased hl hr
            · obtain ⟨_,⟨_,hy,_,rfl,rfl⟩,rfl⟩ := hit
              exact .right hl hr (ih (right hr x) ty hy)
            · obtain ⟨_,⟨_,hx,_,rfl,rfl⟩,rfl⟩ := hit
              exact .left hl hr (ih (left hl) tx hx)
            · obtain ⟨_,⟨_,hx,_,⟨_,hy,_,rfl,rfl⟩,rfl⟩,rfl⟩ := hit
              exact .both hl hr (ih (left hl) tx hx) (ih (right hr x) ty hy)

theorem Schema.fits {w : World} {R : ViewRelation} (shape : Schema w R) {ty t v}
    (link : R ty (w.env.kernel.module.scope.at_ (w.env.kernel.entry ty)))
    (ok : w.env.kernel.Displayable t ty v) : FitsView w ty v := by
  have hit := (w.env.kernel.runView_iff t ty (fun _ => "") v).mpr ok
  obtain ⟨_,_,_,_,shown,typed,_⟩ := w.env.kernel.runView_safe hit
  exact shape.readable limit link typed shown

theorem World.runWith_of_schema {α : Type} {w world : World} {key : String}
    {inputs : List α} {read : α → Err Syn} {scope call ty view} {R : ViewRelation}
    (args : w.Inputs key inputs read world scope call ty)
    (ok : world.env.kernel.Displayable call ty view)
    (shape : Schema world R)
    (link : R ty (world.env.kernel.module.scope.at_ (world.env.kernel.entry ty))) :
    ∃ text, w.runWith key inputs read = .ok text :=
  World.runWith_of_shape args ok (shape.fits link ok)

#print axioms Schema.readable
#print axioms Schema.fits
#print axioms World.runWith_of_schema

theorem World.run_of_schema {w world : World} {key : String}
    {inputs : List String} {scope call ty view} {R : ViewRelation}
    (args : w.Inputs key inputs parseTerm world scope call ty)
    (ok : world.env.kernel.Displayable call ty view)
    (shape : Schema world R)
    (link : R ty (world.env.kernel.module.scope.at_ (world.env.kernel.entry ty))) :
    ∃ text, w.run key inputs = .ok text :=
  World.runWith_of_schema args ok shape link

theorem CheckedWorld.runParsed_of_schema {prepare : Builder} {all : List Spec}
    (c : CheckedWorld prepare all) {world : World} {key : String}
    {inputs : List Syn} {scope call ty view} {R : ViewRelation}
    (args : c.world.Inputs key inputs .ok world scope call ty)
    (ok : world.env.kernel.Displayable call ty view)
    (shape : Schema world R)
    (link : R ty (world.env.kernel.module.scope.at_ (world.env.kernel.entry ty))) :
    ∃ text, c.runParsed key inputs = .ok text :=
  World.runWith_of_schema args ok shape link

#print axioms World.run_of_schema
#print axioms CheckedWorld.runParsed_of_schema

/-! The decoder sees only the outer constructors of live types. A set of
surface family names can be recursive. Its table obligations are checked
once per name, independently of any call, environment substitution or index. -/
namespace ResultType

inductive Visible (keys : String → Prop) : Expr → Prop where
  | pair {l r : YutaUsage.Grant} {x y} :
      (l.live = true → Visible keys x) → (r.live = true → Visible keys y) →
      Visible keys (.sigma l r x y)
  | node {k xs} : keys k → Visible keys (.fam k xs)

variable {keys : String → Prop} {w : World}

/-- Ignore all indices and all erased types. -/
inductive Same (w : World) (keys : String → Prop) : Expr → Expr → Prop where
  | pair {l r : YutaUsage.Grant} {x y a b} :
      (l.live = true → Same w keys x a) → (r.live = true → Same w keys y b) →
      Same w keys (.sigma l r x y) (.sigma l r a b)
  | node {k xs ys need} : keys k → w.env.kernel.needs.get? k = some need →
      Same w keys (.fam k xs) (.fam need.name ys)

theorem Same.map {s t} (h : Same w keys s t) (f : Nat → Nat → Expr) (d : Nat) :
    Same w keys s (mapVars f d t) := by
  induction h generalizing d with
  | pair _ _ left right =>
    rw [mapVars]
    exact .pair (fun a => left a _) (fun b => right b _)
  | node key need => rw [mapVars]; exact .node key need

/-- Translation and placement preserve every visible head, at any depth. -/
theorem Visible.placeAt {s} (h : Visible keys s)
    (known : ∀ k, keys k → ∃ need, w.env.kernel.needs.get? k = some need)
    (n : Nat) (σ : Sub) :
    Same w keys s (Yuta.Admission.place σ (w.env.kernel.writeAt n s)) := by
  induction h generalizing σ n with
  | pair _ _ left right =>
    unfold Kernel.writeAt
    rw [write,Yuta.Admission.place]
    exact .pair (fun a => left a _ _) (fun b => right b _ _)
  | @node k xs key =>
    obtain ⟨need,found⟩ := known k key
    unfold Kernel.writeAt
    rw [write]
    simp only [found,Option.map_some,Yuta.Admission.place]
    have name : (need.bind w.env.kernel.look n).name = need.name := by
      unfold Needs.bind
      split <;> rfl
    rw [name]
    exact .node key found

/-- The surface and kernel declaration tables need agree only on the
chosen family names. A pair-only result needs no table facts. -/
def Rows (w : World) (keys : String → Prop) : Prop :=
  ∀ k, keys k → ∃ need : Needs, w.env.kernel.needs.get? k = some need ∧
    ∀ {f : _root_.Yuta.Typing.Decl} {j : Nat} {row : Yuta.Term.Row},
      w.env.kernel.fams.sig.find need.name = some f → f.shape.rows[j]? = some row →
      ∃ flag, ∃ decl : Yuta.Term.Family, ∃ fields : Yuta.Term.Row,
        w.env.families.lookup k = some (flag,decl) ∧ decl.rows[j]? = some fields ∧
        Aligned (Same w keys) k fields.fields (row.fields.map (Field.binding need.name))

private theorem disjoint {l r a b g xs} :
    ¬ Join (.sigma l r a b) (.fam g xs) := by
  rintro ⟨_,p,q⟩
  obtain ⟨_,_,rfl,_⟩ := p.sigma
  obtain ⟨_,e,_⟩ := q.famIndices
  contradiction

private def Related (w : World) (keys : String → Prop) : ViewRelation :=
  fun s t => ∃ u, Same w keys s u ∧ Join u t

private theorem widen {k fs bs} (align : Aligned (Same w keys) k fs bs) :
    Aligned (Related w keys) k fs bs := by
  induction align with
  | nil => exact .nil
  | skip h _ ih => exact .skip h ih
  | drop h _ ih => exact .drop h ih
  | keep h m rel _ ih => exact .keep h m (fun seen => ⟨_,rel seen,.refl _⟩) ih

private theorem simulation (rows : Rows w keys) : Schema w (Related w keys) where
  pair := by
    rintro s t l r a b ⟨u,h,p⟩ q
    have j := q.trans p.symm
    cases h with
    | node => exact (disjoint j).elim
    | pair left right =>
      obtain ⟨rfl,rfl,hx,hy⟩ := j.sigma
      exact ⟨_,_,rfl,fun m => ⟨_,left m,hx.symm⟩,
        fun m z => ⟨_,(right m).map _ 0,hy.symm.plugBoth [z]⟩⟩
  node := by
    rintro s t g is f j row ⟨u,h,p⟩ q found tag
    have eq := p.trans q.symm
    cases h with
    | pair => exact (disjoint eq).elim
    | @node k xs ys need key known =>
      obtain ⟨_,l,r⟩ := eq
      obtain ⟨_,rfl,_⟩ := l.famIndices
      obtain ⟨_,e,_⟩ := r.famIndices
      cases e
      obtain ⟨need',known',table⟩ := rows k key
      cases Option.some.inj (known.symm.trans known')
      obtain ⟨flag,decl,fields,fam,row',align⟩ := table found tag
      refine ⟨k,xs,need,flag,decl,fields,rfl,known,rfl,fam,row',?_⟩
      exact widen align

theorem Visible.fits {ty t v} (visible : Visible keys ty) (rows : Rows w keys)
    (ok : w.env.kernel.Displayable t ty v) : FitsView w ty v := by
  have h := visible.placeAt (w := w) (fun k key =>
    let ⟨need,found,_⟩ := rows k key
    ⟨need,found⟩) 0 w.env.kernel.module.scope.sub
  exact (simulation rows).fits ⟨_,h,.refl _⟩ ok

end ResultType

theorem World.runWith_of_visible {α : Type} {w world : World} {key : String}
    {inputs : List α} {read : α → Err Syn} {scope call ty view} {keys : String → Prop}
    (args : w.Inputs key inputs read world scope call ty)
    (ok : world.env.kernel.Displayable call ty view)
    (visible : ResultType.Visible keys ty) (rows : ResultType.Rows world keys) :
    ∃ text, w.runWith key inputs read = .ok text :=
  World.runWith_of_shape args ok (visible.fits rows ok)

/-- For arbitrarily nested pairs no family table or translation witness is needed. -/
theorem World.run_of_pairs {w world : World} {key : String} {inputs : List String}
    {scope call ty view} (args : w.Inputs key inputs parseTerm world scope call ty)
    (ok : world.env.kernel.Displayable call ty view)
    (visible : ResultType.Visible (fun _ => False) ty) :
    ∃ text, w.run key inputs = .ok text :=
  World.runWith_of_visible args ok visible (fun _ h => h.elim)

#print axioms ResultType.Visible.fits
#print axioms World.run_of_pairs

/-! A checked annotation can compute to a pair without being syntactically
a pair. This rules out deriving a decoder simulation from CheckedTerm alone. -/
namespace ComputedResult
def pairTy := Expr.sigma .index .index (.univ 1) (.univ 1)
def result := Expr.pack pairTy (.univ 0) (.univ 0)
def aliasTy := Expr.app (.lam .many .index (.univ 1) pairTy) (.univ 0)
def w : World := {}
open Yuta.Admission
theorem checked (D : Fams) : CheckedTerm D {} result aliasTy := by
  have ty : Types D.sig [] pairTy (.univ 2) := .sigma .univ .univ
  have use (S : Yuta.Admission.Scope) : Admit D S false pairTy zero :=
    .useSigma (by nofun) (by nofun) .useUniv .useUniv
  refine ⟨⟨2,ty⟩,⟨_,.useRedex (by nofun) (.univ (l := 1)) .univ (by nofun)
    .useUniv .useUniv (use _) (by nofun)⟩,_,?_,.usePack (.refl pairTy) (use _) .useUniv .useUniv (by nofun) (by nofun),?_⟩
  · refine .pack ty (.refl pairTy) (.cons ?_ (.cons ?_ .nil))
    all_goals simp only [Yuta.Term.subst,mapVars,Yuta.Admission.place]; exact .univ
  · exact Yuta.Typing.Budget.nil

theorem mismatch : w.env.kernel.Displayable result aliasTy (.pair []) ∧
    w.readView aliasTy (.pair []) = none := by
  refine ⟨?_,by simp [World.readView,aliasTy]⟩
  unfold Kernel.Displayable
  simp only [result,pairTy,aliasTy,Kernel.entry,Kernel.writeAt,write]
  refine ⟨?_,checked _,result,?_,?_,?_,?_⟩
  · simp [fixedAt,mapVars]
  · simp only [Yuta.Admission.Scope.at_,Yuta.Admission.place]
    exact .refl
  · simp [result,pairTy,Compute.settled]
  · cases h : limit with
    | zero => exact absurd h (by decide)
    | succ n => unfold result pairTy; rw [payload]; rfl
  · intro h
    exact Bool.noConfusion (show true = false from h)

/-- The same checked value and observation decode at the direct annotation.
Only the annotation changes. The two placed types agree definitionally. -/
theorem direct : w.env.kernel.Displayable result pairTy (.pair []) ∧
    ∃ out, w.readView pairTy (.pair []) = some out := by
  have ok : w.env.kernel.Displayable result pairTy (.pair []) := by
    refine ⟨?_,?_,mismatch.1.2.2⟩
    · simp [fixedAt,result,pairTy,mapVars]
    · simp only [result,pairTy,Kernel.entry,Kernel.writeAt,write]
      obtain ⟨sort,_,body⟩ := checked w.env.kernel.fams
      exact ⟨sort,⟨_,.useSigma (by nofun) (by nofun) .useUniv .useUniv⟩,body⟩
  have visible : ResultType.Visible (fun _ => False) pairTy :=
    .pair (by nofun) (by nofun)
  exact ⟨ok,(visible.fits (fun _ h => h.elim) ok).read⟩

theorem noSchema :
    ¬ ∃ R : ViewRelation, Schema w R ∧
      R aliasTy (w.env.kernel.module.scope.at_ (w.env.kernel.entry aliasTy)) := by
  rintro ⟨R,shape,link⟩
  obtain ⟨_,hit⟩ := (shape.fits link mismatch.1).read
  rw [mismatch.2] at hit
  contradiction

#print axioms direct
#print axioms noSchema
end ComputedResult
end Surface
