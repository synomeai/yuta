import research.UK3.Weave
import research.M1.Declarations

/-! One dependent column of declarations. A family may mention older constants,
and conversion may compute with the definitions that a view shows. These are
the rules, without a checker. The main result unfolds a closed column to an
environment of the present kernel: `Column.flat`. -/
namespace Decl
open UK2 UK3 Expr

/-- Equality in a view: `θ` puts the visible definitions in place. -/
def Same (θ : SigMap) (a b : Expr) : Prop := Join (θ.act a) (θ.act b)

mutual
inductive Types (d : Env) (θ : SigMap) : Ctx → Expr → Expr → Prop where
  | var : g[i]? = some b → Types d θ g (.var i) (lift (i+1) b.ty)
  | global : e ∈ d.globals → e.name = key → Types d θ g (.global key) e.binding.ty
  | univ : Types d θ g (.univ l) (.univ (l+1))
  | pi : Types d θ g a (.univ l) → Types d θ (⟨b,a⟩::g) e (.univ r) →
      Types d θ g (.pi k b a e) (.univ (max l r))
  | sigma : Types d θ g a (.univ l) → Types d θ (⟨b,a⟩::g) e (.univ r) →
      Types d θ g (.sigma b c a e) (.univ (max l r))
  | lam : Types d θ g a (.univ l) → Types d θ (⟨b,a⟩::g) e u →
      Types d θ g (.lam k b a e) (.pi k b a u)
  | app : Types d θ g f ty → Same θ ty (.pi k b a e) →
      Insts d θ g [] [⟨b,a⟩] [x] → Types d θ g (.app f x) (UK2.subst [x] e)
  | pack : Types d θ g s (.univ l) → Same θ s (.sigma b c a e) →
      Insts d θ g [] [⟨b,a⟩,⟨c,e⟩] [x,y] → Types d θ g (.pack s x y) s
  | split : Types d θ g x ty → Same θ ty (.sigma b c a u) →
      Types d θ (.index ty::g) m (.univ l) →
      Types d θ (⟨c,u⟩::⟨b,a⟩::g) e (exposePair ty m) →
      Types d θ g (.split x m e) (UK2.subst [x] m)
  | fam : family d key = .ok f → Insts d θ g [] (f.indices.map Binder.index) xs →
      Types d θ g (.fam key xs) (.univ 0)
  | intro : family d key = .ok f → f.rows[j]? = some row →
      Insts d θ g [] (row.fields.map (Field.binding key)) xs →
      Types d θ g (.intro key j xs) (.fam key (row.result.map (UK2.subst xs.reverse)))
  | elim : family d key = .ok f → routes.length = f.rows.length → bs.length = f.rows.length →
      Types d θ g m (motiveTy key f l) → Types d θ g x ty → Same θ ty (.fam key ix) →
      Arms d θ g key m (f.rows.zipIdx.zip (routes.zip bs)) →
      Types d θ g (.elim key routes m bs x) (apps m (ix ++ [x]))
  | conv : Types d θ g t a → Same θ a b → Types d θ g t b
inductive Insts (d : Env) (θ : SigMap) : Ctx → List Expr → Ctx → List Expr → Prop where
  | nil : Insts d θ g seen [] []
  | cons : Types d θ g x (UK2.subst seen b.ty) → Insts d θ g (x::seen) bs xs →
      Insts d θ g seen (b::bs) (x::xs)
inductive Arms (d : Env) (θ : SigMap) : Ctx → String → Expr → Cases → Prop where
  | empty : Arms d θ g key m []
  | branch : branchScope key row bits m = .ok s → Types d θ g arm (s.expected key j row m) →
      Arms d θ g key m rest → Arms d θ g key m (((row,j),bits,arm)::rest)
end

/-! Views -/

def body (a : Entry) : Option Expr := match a.source with | .definition t => some t | _ => none

/-- The body of the declaration that `k` names. -/
def bodyOf : List Entry → String → Option Expr
  | [],_ => none
  | a::es,k => if a.name = k then body a else bodyOf es k

/-- A view unfolds some of the definitions, and what it unfolds, it unfolds
to the end. -/
structure View (es : List Entry) (θ : SigMap) : Prop where
  fam : θ.fam = id
  closed : θ.Closed
  glob : ∀ k, θ.glob k = .global k ∨ ∃ t, bodyOf es k = some t ∧ θ.glob k = θ.act t

def Within (es : List Entry) (t : Expr) : Prop := ∀ k, Delta.Fresh es k → mentions (· == k) t = false

/-- Names are fresh, and types and bodies mention older names. -/
inductive Ordered : List Entry → Prop where
  | nil : Ordered []
  | cons : Ordered es → Delta.Fresh es a.name → Within es a.binding.ty →
      (∀ t, body a = some t → Within es t) → Ordered (a::es)

theorem actCongr {θ η : SigMap} (fam : θ.fam = η.fam) {t : Expr}
    (h : ∀ k, mentions (· == k) t = true → θ.glob k = η.glob k) : θ.act t = η.act t := by
  induction t using Expr.rec
    (motive_2 := fun xs => (∀ k, (xs.map (mentions (· == k))).any id = true → θ.glob k = η.glob k) →
      xs.map θ.act = xs.map η.act) with
  | global k => rw [SigMap.act,SigMap.act]; exact h k (by simp [mentions])
  | nil => rfl
  | cons x xs l r =>
    rename_i h
    rw [List.map_cons,List.map_cons,l fun k e => h k (by simp [e]),r fun k e => h k (by simpa using .inr (by simpa using e))]
  | _ => simp_all [SigMap.act,mentions]

theorem Within.mono {es a t} (h : Within es t) : Within (a::es) t :=
  fun k f => h k fun e m => f e (List.mem_cons_of_mem _ m)

theorem Ordered.bodyWithin {es} (o : Ordered es) {k t} (h : bodyOf es k = some t) : Within es t := by
  induction o with
  | nil => simp [bodyOf] at h
  | cons _ _ _ b ih =>
    rw [bodyOf] at h
    split at h
    · exact (b _ h).mono
    · exact (ih h).mono

/-- `σ` unfolds whatever `θ` unfolds. -/
def Covers (es : List Entry) (θ σ : SigMap) : Prop :=
  ∀ k t, bodyOf es k = some t → θ.glob k ≠ .global k → σ.glob k = σ.act t

theorem actGlobal (θ : SigMap) (k) : θ.act (.global k) = θ.glob k := by rw [SigMap.act]

/-- Unfolding a part first makes no difference. -/
theorem View.refine {es θ σ} (o : Ordered es) (v : View es θ) (fam : σ.fam = id) (c : Covers es θ σ) (t : Expr) :
    σ.act (θ.act t) = σ.act t := by
  have all : ∀ k, σ.act (θ.glob k) = σ.glob k := by
    suffices ∀ es', Ordered es' → (∀ k, ¬Delta.Fresh es' k → bodyOf es' k = bodyOf es k) →
        ∀ t, Within es' t → σ.act (θ.act t) = σ.act t by
      intro k
      rcases v.glob k with h | ⟨t,b,h⟩
      · rw [h,actGlobal]
      · rw [h,this es o (fun _ _ => rfl) t (o.bodyWithin b)]
        by_cases g : θ.glob k = .global k
        · rw [← this es o (fun _ _ => rfl) t (o.bodyWithin b),← h,g,actGlobal]
        · exact (c k t b g).symm
    intro es' o'
    induction o' with
    | nil =>
      intro _ t w
      rw [← SigMap.actComp]
      exact actCongr (by simp [SigMap.comp,fam,v.fam]) fun k e => by simp [w k (by simp [Delta.Fresh])] at e
    | @cons es' a o' fresh _ hb ih =>
      intro same t w
      have older : ∀ k, ¬Delta.Fresh es' k → bodyOf es' k = bodyOf es k := by
        intro k old
        have ne : a.name ≠ k := by rintro rfl; exact old fresh
        rw [← same k fun f => old fun e m => f e (List.mem_cons_of_mem _ m),bodyOf]
        simp [ne]
      rw [← SigMap.actComp]
      refine actCongr (by simp [SigMap.comp,fam,v.fam]) fun k e => ?_
      change σ.act (θ.glob k) = σ.glob k
      by_cases g : θ.glob k = .global k
      · rw [g,actGlobal]
      by_cases eq : a.name = k
      · subst eq
        obtain ⟨t,b,h⟩ := (v.glob a.name).resolve_left g
        have here : body a = some t := by
          have := same a.name (fun f => f a (List.mem_cons_self ..) rfl)
          rw [b] at this
          simpa [bodyOf] using this
        rw [h,ih older t (hb t here)]
        exact (c _ t b g).symm
      · by_cases new : Delta.Fresh es' k
        · have := w k (fun b m => by
            rcases List.mem_cons.mp m with rfl | m
            · exact eq
            · exact new b m)
          simp [this] at e
        · have := ih older (.global k) fun j f => by
            simp only [mentions,beq_eq_false_iff_ne]
            rintro rfl; exact new f
          simpa [actGlobal] using this
  rw [← SigMap.actComp]
  exact actCongr (by simp [SigMap.comp,fam,v.fam]) fun k _ => all k

/-- Every definition unfolded. -/
def full : List Entry → SigMap
  | [] => {}
  | a::es => match body a with
    | some t => ⟨id,fun k => if k = a.name then (full es).act t else (full es).glob k⟩
    | none => full es

theorem fullFam : ∀ es, (full es).fam = id
  | [] => rfl
  | a::es => by rw [full]; split; rfl; exact fullFam es

theorem fullFresh {es k} (f : Delta.Fresh es k) : (full es).glob k = .global k := by
  induction es with
  | nil => rfl
  | cons a es ih =>
    have old := ih fun e m => f e (List.mem_cons_of_mem _ m)
    rw [full]
    split
    · simp only; rw [ite_eq_right (Ne.symm (f a (List.mem_cons_self ..)))]; exact old
    · exact old

theorem fullKeeps {a es t} (fresh : Delta.Fresh es a.name) (w : Within es t) :
    (full (a::es)).act t = (full es).act t := by
  refine actCongr (by rw [fullFam,fullFam]) fun k e => ?_
  have ne : k ≠ a.name := by rintro rfl; rw [w _ fresh] at e; contradiction
  rw [full]
  split
  · simp [ne]
  · rfl

theorem fullBody {es} (o : Ordered es) {k t} (h : bodyOf es k = some t) : (full es).glob k = (full es).act t := by
  induction o with
  | nil => simp [bodyOf] at h
  | @cons es a o fresh _ hb ih =>
    rw [bodyOf] at h
    split at h
    · rename_i eq; subst eq
      rw [fullKeeps fresh (hb t h),full,h]
      simp
    · rename_i ne
      rw [fullKeeps fresh (o.bodyWithin h),← ih h,full]
      split
      · simp [Ne.symm ne]
      · rfl

theorem fullCovers {es} (o : Ordered es) (θ) : Covers es θ (full es) := fun _ _ h _ => fullBody o h

theorem fullView {es} (o : Ordered es) (cl : (full es).Closed) : View es (full es) := by
  refine ⟨fullFam es,cl,fun k => ?_⟩
  cases h : bodyOf es k with
  | some t => exact .inr ⟨t,rfl,fullBody o h⟩
  | none =>
    left
    clear cl
    induction es with
    | nil => rfl
    | cons a es ih =>
      cases o with
      | cons o fresh _ _ =>
        rw [bodyOf] at h
        split at h
        · rename_i eq; subst eq
          rw [full,h]; exact fullFresh fresh
        · rename_i ne
          have := ih o h
          rw [full]; split
          · simp [Ne.symm ne,this]
          · exact this

/-! What a typed term mentions -/

theorem armsOf {rs : List (Row × Nat)} {p : Routes} {bs : List Expr}
    (h : rs.length = bs.length) (k : p.length = bs.length) :
    (rs.zip (p.zip bs)).map (fun x => x.2.2) = bs := by
  induction rs generalizing p bs with
  | nil => cases bs <;> simp_all
  | cons x xs ih => cases p <;> cases bs <;> simp_all

theorem Types.within {d θ g t a} (j : Types d θ g t a) : Within d.globals t := by
  intro k fresh
  induction j using Types.rec
    (motive_2 := fun _ _ _ xs _ => (xs.map (mentions (· == k))).any id = false)
    (motive_3 := fun _ _ _ cs _ => ((cs.map fun x => x.2.2).map (mentions (· == k))).any id = false) with
  | global mem eq => subst eq; simpa [mentions] using fresh _ mem
  | elim _ routes arms _ _ _ _ m x bs =>
    rw [armsOf (by simpa using arms.symm) (routes.trans arms.symm)] at bs
    simp only [mentions,m,x,bs,Bool.or_false]
  | branch _ _ _ a b => simp only [List.map_cons,List.any_cons,id_eq,a,b,Bool.or_false]
  | _ => simp_all [mentions]

/-! More declarations and more definitions keep every derivation -/

structure Grows (d e : Env) : Prop where
  fam : ∀ k f, family d k = .ok f → family e k = .ok f
  glob : ∀ a ∈ d.globals, ∃ b ∈ e.globals, b.name = a.name ∧ b.binding = a.binding

theorem Same.move {θ σ a b} (cl : σ.Closed) (r : ∀ t, σ.act (θ.act t) = σ.act t) (h : Same θ a b) : Same σ a b := by
  have := SigMap.join cl h
  rwa [r,r] at this

/-- A derivation stays one when holes are filled, declarations are added, or
more bodies are shown. The term, its type and its context do not change. -/
theorem Types.grow {d e θ σ g t a} (w : Grows d e) (cl : σ.Closed) (r : ∀ t, σ.act (θ.act t) = σ.act t)
    (j : Types d θ g t a) : Types e σ g t a := by
  induction j using Types.rec
    (motive_2 := fun g s bs xs _ => Insts e σ g s bs xs)
    (motive_3 := fun g k m cs _ => Arms e σ g k m cs) with
  | var h => exact .var h
  | global mem eq =>
    obtain ⟨b,m,n,ty⟩ := w.glob _ mem
    rw [← ty]
    exact .global m (n.trans eq)
  | univ => exact .univ
  | pi _ _ a b => exact .pi a b
  | sigma _ _ a b => exact .sigma a b
  | lam _ _ a b => exact .lam a b
  | app _ v _ a b => exact .app a (v.move cl r) b
  | pack _ v _ a b => exact .pack a (v.move cl r) b
  | split _ v _ _ a b c => exact .split a (v.move cl r) b c
  | fam h _ a => exact .fam (w.fam _ _ h) a
  | intro h l _ a => exact .intro (w.fam _ _ h) l a
  | elim h l r' _ _ v _ a b c => exact .elim (w.fam _ _ h) l r' a b (v.move cl r) c
  | conv _ v a => exact .conv a (v.move cl r)
  | nil => exact .nil
  | cons _ _ a b => exact .cons a b
  | empty => exact .empty
  | branch h _ _ a b => exact .branch h a b

/-! Unfolding everything gives a derivation of the present kernel -/

/-- A closed term keeps its type in every context. -/
theorem closedAny {e : Env} (sig : Signature e) {t a} (j : Judges e [] t a) (g : Ctx) : Judges e g t a := by
  have w : Maps e Expr.var [] g := by intro i b v; simp at v
  simpa only [idRun,id_eq] using substitution sig j w

theorem Types.flat {d e θ ρ g t a} (w : Morphism d e (fun _ => false) ρ) (sig : Signature e)
    (r : ∀ t, ρ.act (θ.act t) = ρ.act t) (j : Types d θ g t a) :
    Judges e (g.map ρ.binder) (ρ.act t) (ρ.act a) := by
  have cl := w.closed
  have eqs : ∀ {a b}, Same θ a b → Join (ρ.act a) (ρ.act b) := fun h => h.move cl r
  induction j using Types.rec
    (motive_2 := fun g seen bs xs _ => Inst e (g.map ρ.binder) (seen.map ρ.act) (bs.map ρ.binder) (xs.map ρ.act))
    (motive_3 := fun g key m cs _ => Methods e (g.map ρ.binder) (ρ.fam key) (ρ.act m) (ρ.cases cs)) with
  | @var g i b h =>
    simp only [SigMap.act,SigMap.actLift cl]
    exact .var (b := ρ.binder b) (by simp [h])
  | @global a key g mem eq =>
    subst key
    rw [SigMap.act]
    exact closedAny sig (w.globals a mem) _
  | univ => simp only [SigMap.act]; exact .univ
  | pi _ _ l r => simp only [SigMap.act] at l r ⊢; exact .pi l r
  | sigma _ _ l r => simp only [SigMap.act] at l r ⊢; exact .sigma l r
  | lam _ _ l r => simp only [SigMap.act] at l ⊢; exact .lam l r
  | app _ v _ l r =>
    have k := eqs v
    rw [SigMap.act] at k
    rw [SigMap.act,SigMap.actSub cl]
    exact .app l (.joined k) r
  | pack _ v _ l r =>
    have k := eqs v
    simp only [SigMap.act] at k l ⊢
    exact .pack l (.joined k) r
  | split _ v _ _ x m b =>
    have k := eqs v
    simp only [SigMap.act] at k m
    rw [SigMap.actExpose cl] at b
    rw [SigMap.act,SigMap.actSub cl]
    exact .split x (.joined k) m b
  | @fam key f g xs found _ r =>
    obtain ⟨f',found',ix,_⟩ := w.families _ _ found
    simp only [SigMap.act]
    refine .fam found' ?_
    rw [ix]
    simpa [List.map_map,Function.comp_def,SigMap.binder,Binder.index] using r
  | @intro key f j row g xs found tag _ r =>
    obtain ⟨f',found',tag'⟩ := w.row found tag
    have h : (row.fields.map (Field.binding key)).map ρ.binder =
        (ρ.row row).fields.map (Field.binding (ρ.fam key)) := by
      simp [SigMap.row,List.map_map,Function.comp_def,SigMap.fieldBinding]
    rw [h] at r
    have out := Judges.intro found' tag' r
    simpa [SigMap.act,SigMap.row,List.map_map,Function.comp_def,SigMap.actSub cl,List.map_reverse] using out
  | @elim key f routes bs g m lv x ty ix found routes' arms _ _ v _ hm hx hs =>
    obtain ⟨f',found',ix',rows⟩ := w.families _ _ found
    simp only [Bool.false_eq_true,ite_false] at rows
    have k := eqs v
    rw [SigMap.act] at k
    rw [SigMap.onMotive ix'] at hm
    rw [SigMap.casesZip,← rows] at hs
    rw [SigMap.act,SigMap.actApps,List.map_append,List.map_cons,List.map_nil]
    exact .elim found' (by simpa [rows] using routes') (by simpa [rows] using arms) hm hx (.joined k) hs
  | conv _ eq ih => exact ih.cast (eqs eq)
  | nil => exact .nil
  | cons _ _ head tail =>
    rw [SigMap.actSub cl] at head
    exact .cons head tail
  | empty => exact .empty
  | branch scope _ _ head tail =>
    rw [SigMap.onExpected cl] at head
    exact .branch (SigMap.onScope cl scope) head tail

#print axioms View.refine
#print axioms Types.grow
#print axioms Types.flat
end Decl
