import Yuta.Kernel.OneContext.Data
import Yuta.Kernel.OneContext.Names

/-! Tables of families. What is accepted over a table is accepted over a larger
one, so two tables that agree on the names they share have a union, and nothing
is checked again. -/
namespace OneContext
open UK2 UK3 Expr Param
open YutaUsage (Mode Fits Calls)

abbrev CheckedTerm (D : Fams) (S : Scope) (t a : Expr) :=
  TypeOf D.sig S.ctx (S.at_ a) ∧ (∃ u, Admit D S false a u) ∧ ∃ u, TermOK D S t a u

deriving instance ReflBEq, LawfulBEq for Binder
deriving instance ReflBEq, LawfulBEq for Field
deriving instance ReflBEq, LawfulBEq for Row
deriving instance ReflBEq, LawfulBEq for Family
deriving instance ReflBEq, LawfulBEq for Param.Decl

/-- `L` has every family of `D`, with the same marks. -/
structure Larger (D L : Fams) : Prop where
  find : ∀ k f, D.sig.find k = some f → L.sig.find k = some f
  hole : ∀ k c, D.sig.hole? k = some c → L.sig.hole? k = some c
  need : ∀ k f, D.sig.find k = some f → L.need k = D.need k

theorem Larger.refl (D : Fams) : Larger D D := ⟨fun _ _ h => h,fun _ _ h => h,fun _ _ _ => rfl⟩
theorem Larger.trans {D L F : Fams} (a : Larger D L) (b : Larger L F) : Larger D F :=
  ⟨fun k f h => b.find k f (a.find k f h),fun k c h => b.hole k c (a.hole k c h),fun k f h => (b.need k f (a.find k f h)).trans (a.need k f h)⟩

section
variable {D L : Fams} (w : Larger D L) (K : Param.Known D.sig) (T : Tidy L.sig)
include w

theorem copyGrow {free a} (h : Copyable D.sig free a) : Copyable L.sig free a := by
  refine h.more (fun k s e => ?_) fun _ a => a
  cases f : D.sig.find k with
  | none => simp [f] at e
  | some g => rw [w.find k g f]; rwa [f] at e
theorem asksGrow {g b} (h : Asks D.sig g b) : Asks L.sig g b := fun m => copyGrow w (h m)
theorem givesGrow {g m x} (h : Gives D.sig g m x) : Gives L.sig g m x := fun e => copyGrow w (h e)
theorem filledGrow {g k f xs} (found : D.sig.find k = some f) (h : Filled D.sig g (D.need k) xs) : Filled L.sig g (L.need k) xs := by
  rw [w.need k f found]; exact fun i m x e => copyGrow w (h i m x e)

include K T
theorem typesGrow {g t a} (j : Types D.sig g t a) : Types L.sig g t a := by
  have := (K.sends (θ := {}) ⟨rfl,fun _ _ _ => rfl⟩ w.find w.hole).typed T j
  simpa only [SigMap.actUnit,SigMap.binderUnit,List.map_id,id_eq] using this
theorem typeGrow {g a} (h : TypeOf D.sig g a) : TypeOf L.sig g a := ⟨_,typesGrow w K T h.choose_spec⟩

theorem Admit.grow {S live t u} (a : Admit D S live t u) : Admit L S live t u := by
  induction a using Admit.rec
    (motive_2 := fun S live ms xs u _ => Hands L S live ms xs u)
    (motive_3 := fun S live n key cs ps _ => Branches L S live n key cs ps) with
  | var l => exact .var l
  | univ => exact .univ
  | pi q _ _ x y => exact .pi (asksGrow w q) x y
  | sigma q r _ _ x y => exact .sigma (asksGrow w q) (asksGrow w r) x y
  | lam q _ _ c x y => exact .lam (asksGrow w q) x y c
  | redex q ty j g _ _ _ c x y z => exact .redex (asksGrow w q) (typeGrow w K T ty) (typesGrow w K T j) (givesGrow w g) x y z c
  | app no f _ _ g x y => exact .app no (typesGrow w K T f) x y (givesGrow w g)
  | pack v _ _ _ g g' x y z => exact .pack v x y z (givesGrow w g) (givesGrow w g')
  | split f ty _ _ _ c x y z => exact .split (typesGrow w K T f) (typeGrow w K T ty) x y z c
  | fam f _ q x => exact .fam (w.find _ _ f) x (filledGrow w f q)
  | intro f r _ q x => exact .intro (w.find _ _ f) r x (filledGrow w f q)
  | elim f lp lb _ _ _ x y z => exact .elim (w.find _ _ f) lp lb x y z
  | nil => exact .nil
  | cons _ g _ x y => exact .cons x (givesGrow w g) y
  | empty => exact .empty
  | branch s _ _ x y => exact .branch s x y

theorem ItemOK.grow {S i} (a : ItemOK D S i) : ItemOK L S i :=
  ⟨typeGrow w K T a.type,a.shown.imp fun _ s => s.grow w K T,fun t e =>
    let ⟨j,g,v,s,c⟩ := a.body t e
    ⟨typesGrow w K T j,givesGrow w g,v,s.grow w K T,c⟩⟩

theorem Built.grow {is} (h : Built D is) : Built L is := by
  induction h with
  | nil => exact .nil
  | cons _ i ih => exact .cons ih (i.grow w K T)

theorem TermOK.grow {S t a u} (h : TermOK D S t a u) : TermOK L S t a u := ⟨typesGrow w K T h.typed,h.admit.grow w K T,h.budget⟩

theorem CheckedTerm.grow {S t a} (h : CheckedTerm D S t a) : CheckedTerm L S t a :=
  ⟨typeGrow w K T h.1,h.2.1.imp fun _ s => s.grow w K T,h.2.2.imp fun _ j => j.grow w K T⟩

theorem TypeW.grow {g a} (h : TypeW D g a) : TypeW L g a := ⟨typeGrow w K T h.1,h.2.imp fun _ s => s.grow w K T⟩
theorem SmallW.grow {g a} (h : SmallW D g a) : SmallW L g a := ⟨typesGrow w K T h.1,h.2.imp fun _ s => s.grow w K T⟩
theorem ParamsW.grow {need i g as} (h : ParamsW D need i g as) : ParamsW L need i g as := by
  induction as generalizing i g with
  | nil => trivial
  | cons a as ih => exact ⟨h.1.grow w K T,ih h.2⟩
theorem IndexW.grow {g as} (h : IndexW D g as) : IndexW L g as := by
  induction as generalizing g with
  | nil => trivial
  | cons a as ih => exact ⟨h.1.grow w K T,ih h.2⟩
theorem RowW.grow {f res i g fs} (h : RowW D f res i g fs) : RowW L f res i g fs := by
  induction fs generalizing i g with
  | nil => exact ⟨h.1,h.2.grow w K T⟩
  | cons a fs ih => exact ⟨h.1,h.2.1.grow w K T,⟨asksGrow w h.2.2.1.1,fun s c => copyGrow w (h.2.2.1.2 s c)⟩,ih h.2.2.2⟩
end

theorem findData {d : Sig} {f : Decl} {k} : (d.data f).find k = if f.name = k then some f else d.find k := by
  by_cases h : f.name = k <;> simp [Sig.find,Table.find,Sig.data,h]

/-- Both tables get the same family. -/
theorem Larger.data {D L : Fams} (w : Larger D L) {f g : Decl} (n : g.name = f.name) (need) :
    Larger ⟨D.sig.data g,fun k => if k = f.name then need else D.need k⟩ ⟨L.sig.data g,fun k => if k = f.name then need else L.need k⟩ := by
  refine ⟨fun k h e => ?_,w.hole,fun k h e => ?_⟩
  · simp only [findData] at e ⊢
    split at e
    · rename_i z; rw [ite_eq_left z]; exact e
    · rename_i z; rw [ite_eq_right z]; exact w.find k h e
  · simp only [findData] at e
    by_cases z : k = f.name
    · simp only [z,ite_true]
    · rw [ite_eq_right (fun y => z (y.symm.trans n))] at e
      simp only [ite_eq_right z]; exact w.need k h e

/-- The larger table gets a new family. -/
theorem Larger.more {D L : Fams} (w : Larger D L) {f : Decl} (need) (fresh : L.sig.find f.name = none) : Larger D (L.push f need) := by
  have no : ∀ k g, D.sig.find k = some g → k ≠ f.name := by rintro _ g e rfl; rw [w.find _ _ e] at fresh; cases fresh
  refine ⟨fun k g e => ?_,w.hole,fun k g e => ?_⟩
  · simp only [Fams.push,findData]
    rw [ite_eq_right (fun z => no k g e z.symm)]; exact w.find k g e
  · simp only [Fams.push,ite_eq_right (no k g e)]; exact w.need k g e

/-- A family may be added to a larger table, without a check, if its name is free there. -/
theorem DataOK.grow {D L : Fams} {f need} (w : Larger D L) (K : Declared D.sig) (J : Declared L.sig) (h : DataOK D f need) (fresh : Fresh L.sig f.name) :
    DataOK L f need := by
  obtain ⟨h,rows⟩ := h
  have head : HeadW L f need := ⟨fresh,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1.grow w K.known J.tidy,h.2.2.2.2.2.2.grow w K.known J.tidy⟩
  exact ⟨head,fun r m => (rows r m).grow (D := D.opened f need) (L := L.opened f need) (w.data (g := (declStill f).header) rfl need)
    (h.header K).known (head.header J).tidy⟩

/-! ## The union of two tables -/

/-- How a table was made. -/
inductive Log : Fams → Type where
  | nil : Log {sig := {}}
  | push (old : Log D) (f : Decl) (need : List Nat) (ok : DataOK D f need) : Log (D.push f need)

theorem Log.tabled {D} : Log D → Tabled D
  | .nil => .nil
  | .push h _ _ ok => .push h.tabled ok

theorem Tabled.none : {D : Fams} → Tabled D → D.sig.holes = [] := fun h => h.table.2.closed

structure Union (D L : Fams) where
  fams : Fams
  log : Log fams
  left : Larger D fams
  right : Larger L fams

/-- The families of `D` that `L` does not have are added to it. Those that both
have must be the same. Nothing is checked again. -/
def union {L : Fams} (l : Log L) : {D : Fams} → Log D → Option (Union D L)
  | _,.nil => some ⟨L,l,⟨fun k f h => (by simp [Sig.find,Table.find] at h),fun k c h => (by simp [Sig.hole?] at h),fun k f h => (by simp [Sig.find,Table.find] at h)⟩,.refl L⟩
  | _,.push (D := D) old f need ok => match union l old with
    | none => none
    | some u =>
      if n : f.name ≠ self then match e : u.fams.sig.find f.name with
        | none =>
          have fresh : Fresh u.fams.sig f.name := ⟨n,e,by simp [Sig.hole?,u.log.tabled.none]⟩
          some ⟨u.fams.push f need,.push u.log f need (ok.grow u.left old.tabled.table.1 u.log.tabled.table.1 fresh),
            u.left.data (g := declStill f) rfl need,u.right.trans ((Larger.refl _).more need e)⟩
        | some g =>
          if h : (g == declStill f && u.fams.need f.name == need) = true then
            have h : g = declStill f ∧ u.fams.need f.name = need := by simpa using h
            some ⟨u.fams,u.log,⟨fun k x a => (by
                simp only [Fams.push,findData] at a
                split at a
                · rename_i z; have z : f.name = k := z; rw [← z,← a,e,h.1]
                · exact u.left.find k x a),u.left.hole,fun k x a => (by
                simp only [Fams.push,findData] at a ⊢
                by_cases z : k = f.name
                · rw [ite_eq_left z,z]; exact h.2
                · rw [ite_eq_right (fun y : (declStill f).name = k => z y.symm)] at a
                  rw [ite_eq_right z]; exact u.left.need k x a)⟩,u.right⟩
          else none
      else none

/-! ## Linking -/

variable {D : Fams} {S : Scope}

theorem Moved.then {r q g h k} (ok : Ready D.sig) (a : Moved D r g h) (b : Moved D q h k) : Moved D (run q ∘ r) g k := by
  have t : Param.Maps D.sig (run q ∘ r) g k := by
    intro i z e
    have := substitution ok.tidy (a.typed i z e) b.typed
    rwa [runRun] at this
  refine ⟨t,b.formed,fun i m => ?_,fun i l => ?_⟩
  · exact (a.images i m).sub b.images
  · exact (a.shown i l).sub ok (mapsHas a.typed i l) b

theorem Extends.follow (ok : Ready D.sig) {r S' S''} (x : Extends D r S S') (f : Follows D S' S'') : Extends D r S S'' := by
  obtain ⟨T,⟨m⟩,w⟩ := x
  rename_i p h
  cases f with
  | @mk q k n =>
    have n' : Moved D q (S.map p h).ctx k := by rw [← w.ctx]; exact n
    refine ⟨_,.mk (m.then ok n'),w.names,rfl,?_⟩
    have := w.sub
    funext i
    have e := congrFun this i
    simp only [Function.comp,Scope.map] at e ⊢
    rw [e,runRun]

/-- Names from a cached judgment through two successive scope changes. -/
def Ren.then (r q : Ren) : Ren where
  to := q.to ∘ r.to
  back i := (q.back i).bind r.back
  hit i := by simp [q.hit,r.hit]
  only i j h := by
    obtain ⟨k,e,f⟩ := Option.bind_eq_some_iff.mp h
    rw [Function.comp_apply,r.only i k f,q.only k j e]

theorem Ren.pull_then (r q : Ren) (u : Uses) :
    (r.then q).pull u = q.pull (r.pull u) := by
  funext i
  simp only [Ren.pull,Ren.then]
  cases q.back i <;> rfl

theorem Extends.trans (ok : Ready D.sig) {r q S' S''}
    (x : Extends D r S S') (y : Extends D q S' S'') : Extends D (r.then q) S S'' := by
  obtain ⟨_,f,b⟩ := y
  obtain ⟨_,g,a⟩ := x.follow ok f
  refine ⟨_,g,fun i => (b.names _).trans (a.names i),b.ctx.trans a.ctx,?_⟩
  exact (congrArg (· ∘ r.to) b.sub).trans a.sub

/-- A checked module over a larger table. -/
def Module.larger {L : Fams} (m : Module D) (w : Larger D L) (K : Param.Known D.sig) (T : Tidy L.sig) : Module L where
  items := m.items
  scope := m.scope
  eq := m.eq
  built := m.built.grow w K T
  known := {
    cells := m.known.cells
    depth := m.known.depth
    length := m.known.length
    formed := by
      have := m.known.formed
      generalize m.scope.ctx = g at this
      induction this with
      | nil => exact .nil
      | cons _ j ih => exact .cons ih (typesGrow w K T j)
    typed := fun i c e => have ⟨a,b,t,u⟩ := m.known.typed i c e; ⟨a,b,typesGrow w K T t,typeGrow w K T u⟩}

/-- `is` as it stands in a module: its names have become names of `out`. -/
structure Linked (D : Fams) (is : List Item) where
  ren : Ren
  out : Module D
  ext : Extends D ren (scope is) out.scope

/-- The scope with one more entry that is known to be accepted, computed once. -/
structure Grown (D : Fams) (S : Scope) (i : Item) where
  scope : Scope
  eq : scope = S.add i
  known : Known D scope

def Known.add (ok : Ready D.sig) (n : Known D S) (i : Item) (h : ItemOK D S i) : Grown D S i :=
  match e : i.body with
  | none =>
    let A := n.place i.ty
    have a : A = S.at_ i.ty := n.placeIs _
    ⟨S.bind ⟨i.mode,A⟩,by simp only [Scope.add,e,a],n.bind ok ⟨i.mode,A⟩ (a ▸ h.type)⟩
  | some t =>
    let A : Thunk Expr := .mk fun _ => n.place i.ty
    let x : Thunk Expr := .mk fun _ => n.place t
    have a : A.get = S.at_ i.ty := n.placeIs _
    have p : x.get = S.at_ t := n.placeIs _
    ⟨⟨i.mode::S.names,S.ctx,OneContext.putLazy S.sub x⟩,by simp only [Scope.add,e,putLazyIs,p]; rfl,
      n.putLazy (x := x) (a := A) (a ▸ p ▸ (h.body t e).1) (a ▸ h.type)⟩

def Module.grow (ok : Ready D.sig) (m : Module D) (i : Item) (h : ItemOK D m.scope i) : Module D :=
  let g := m.known.add ok i h
  ⟨i::m.items,g.scope,by rw [g.eq,m.eq]; rfl,.cons m.built (m.eq ▸ h),g.known⟩
theorem Module.growScope (ok : Ready D.sig) (m : Module D) (i : Item) (h : ItemOK D m.scope i) : (m.grow ok i h).scope = m.scope.add i :=
  (m.known.add ok i h).eq

/-- The next entry needs no check. -/
def Linked.add (ok : Ready D.sig) {is} (l : Linked D is) (i : Item) (a : ItemOK D (scope is) i) : Linked D (i::is) :=
  ⟨l.ren.up,l.out.grow ok (i.rename l.ren) (l.ext.item ok a),by rw [Module.growScope]; exact l.ext.add ok a⟩

/-- Both a linked name and an edited body discharge the same assumption. -/
def Linked.supply (T : Table D) {is} (l : Linked D is) (i : Item)
    (a : ItemOK D (scope is) i) (hole : i.body = none) (body : Expr)
    (b : ItemOK D l.out.scope ⟨i.mode,run l.ren.sub i.ty,some body⟩) : Linked D (i::is) :=
  ⟨l.ren.up,l.out.grow T.ready _ b,by
    have x := l.ext.add T.ready a
    have e : i.rename l.ren = ⟨i.mode,run l.ren.sub i.ty,none⟩ := by simp [Item.rename,hole]
    rw [e] at x
    rw [Module.growScope]
    refine x.follow T.ready ?_
    rw [l.out.eq] at b ⊢
    exact fillHole T l.out.built b⟩

/-- The next entry is a hole, and the name `j` fills it. Only the types are compared. -/
def Linked.fill (T : Table D) {is} (l : Linked D is) (i : Item) (a : ItemOK D (scope is) i) (hole : i.body = none) (j : Nat) : Option (Linked D (i::is)) :=
  match e : l.out.known.cells[j]? with
  | none => none
  | some c =>
    have lt : j < l.out.scope.names.length := l.out.known.length ▸ (List.getElem?_eq_some_iff.mp e).choose
    have ⟨_,isC,cT,cU⟩ := l.out.known.typed j c e
    have h := l.ext.item T.ready a
    let S := l.out.scope
    let K := l.out.known
    let ty := run l.ren.sub i.ty
    match (against T.ready K.formed (a := S.at_ ty) h.type (isC ▸ .yes _ cT cU) : Decidable (Types D.sig S.ctx (S.sub j) (S.at_ ty))) with
    | .isFalse _ => none
    -- What fills the hole is put in its place only if this has to be known.
    | .isTrue t => match (if h : i.mode = .copied then givesR T.ready K.formed i.mode ⟨_,t⟩ else .isTrue fun a => absurd a h :
        Decidable (Gives D.sig S.ctx i.mode (S.sub j))) with
      | .isFalse _ => none
      | .isTrue g => match whenR (p := i.mode.consumes = true) fun _ => (Sparse.denOne j ▸ reusableR S.frame (.one j) : Decidable (Reusable S.frame (delta j))) with
        | .isFalse _ => none
        | .isTrue u =>
          have at_ : S.at_ (.var j) = S.sub j := by unfold Scope.at_; rw [place]
          have b : ItemOK D S ⟨i.mode,ty,some (.var j)⟩ := ⟨h.type,h.shown,fun x e => by
            cases e; rw [at_]; exact ⟨t,g,_,.var lt,u⟩⟩
          some (l.supply T i a hole (.var j) b)

/-- Resume at a certified boundary. The suffix is newest first, just like
the module. Only connections to new fillers require a comparison. -/
@[specialize] def Linked.resumeWith {α : Type} (T : Table D)
    (plug : ∀ {xs}, Linked D xs → (i : Item) → ItemOK D (scope xs) i →
      i.body = none → α → Option (Linked D (i::xs)))
    {base : List Item} (start : Linked D base) :
    (late : List Item) → Built D (late ++ base) → List (Option α) → Option (Linked D (late ++ base))
  | [],_,_ => some start
  | i::is,h,fills =>
    have ⟨h,a⟩ : Built D (is ++ base) ∧ ItemOK D (scope (is ++ base)) i := by
      cases h; constructor <;> assumption
    match start.resumeWith T plug is h fills.tail with
    | none => none
    | some l => match hole : i.body, fills.head? with
      | none,some (some j) => plug l i a hole j
      | _,_ => some (l.add T.ready i a)

def Linked.resume (T : Table D) {base : List Item} (start : Linked D base) :=
  start.resumeWith (α := Nat) T fun l i a hole j => l.fill T i a hole (l.out.items.length-1-j)

/-- Linking from scratch starts with the empty source prefix. -/
def linkAll (T : Table D) (out : Module D) (is : List Item) (h : Built D is)
    (fills : List (Option Nat)) : Option (Linked D is) :=
  let start : Linked D [] := ⟨.over out.items.length,out,by rw [out.eq]; exact .empty T out.built⟩
  List.append_nil is ▸ start.resume T is (by simpa using h) fills

private theorem same_up : Ren.same.up = Ren.same := by
  have toEq : Ren.same.up.to = Ren.same.to := by funext i; cases i <;> rfl
  have backEq : Ren.same.up.back = Ren.same.back := by funext i; cases i <;> rfl
  have ext : ∀ a b : Ren, a.to = b.to → a.back = b.back → a = b := by
    rintro ⟨_,_,_,_⟩ ⟨_,_,_,_⟩ rfl rfl; rfl
  exact ext _ _ toEq backEq

private theorem rename_same (i : Item) : i.rename .same = i := by
  have e : run Ren.same.sub = id := idRun
  simp [Item.rename,e]

/-- With names fixed and no further fillers, the client is retained verbatim. -/
theorem Linked.resume_same (T : Table D) {base} (start : Linked D base)
    (same : start.ren = .same) (late : List Item) (h : Built D (late ++ base)) :
    ∃ l, start.resume T late h [] = some l ∧ l.ren = .same ∧
      l.out.items = late ++ start.out.items := by
  unfold Linked.resume
  induction late with
  | nil => exact ⟨start,rfl,same,rfl⟩
  | cons i is ih =>
    cases h with
    | cons prev a =>
      obtain ⟨l,e,r,items⟩ := ih prev
      refine ⟨l.add T.ready i a,?_,?_,?_⟩
      · rw [Linked.resumeWith]
        simp only [List.tail_nil,e]
        split <;> first | rfl | contradiction
      · change l.ren.up = _
        rw [r,same_up]
      · change i.rename l.ren :: l.out.items = _
        rw [r,rename_same,items]; rfl

/-- A client checked against a hole can be reused with any implementation
accepted at its interface. Only the replacement goes through the checker. -/
def Module.install (T : Table D) (base : Module D) (m : Mode) (a : Expr)
    (late : List Item) (client : Built D (late ++ ⟨m,a,none⟩::base.items)) (body : Expr) :
    Option (Linked D (late ++ ⟨m,a,none⟩::base.items)) :=
  let i : Item := ⟨m,a,some body⟩
  match step T.ready base.known i with
  | .no _ => none
  | .yes valid _ _ _ =>
    let start : Linked D (⟨m,a,none⟩::base.items) :=
      ⟨.same,base.grow T.ready i valid,by
        rw [Module.growScope,base.eq]
        exact ⟨_,fillHole T base.built (base.eq ▸ valid),fun _ => rfl,rfl,rfl⟩⟩
    start.resume T late client []

theorem Module.install_iff (T : Table D) (base : Module D) (m : Mode) (a : Expr)
    (late : List Item) (client : Built D (late ++ ⟨m,a,none⟩::base.items)) (body : Expr) :
    (∃ l, base.install T m a late client body = some l ∧ l.ren = .same ∧
      l.out.items = late ++ ⟨m,a,some body⟩::base.items) ↔ ItemOK D base.scope ⟨m,a,some body⟩ := by
  unfold install
  dsimp only
  cases step T.ready base.known ⟨m,a,some body⟩ with
  | no bad => simp [bad]
  | yes good => exact iff_of_true (Linked.resume_same T _ rfl late client) good

/-- Observe just a successful usage result. The sparse representation and
the closure used to compute it are private to a particular walk. -/
def Walk.bill {t} (live : Bool) : Walk D S t → Option Uses
  | .no _ => none
  | .yes g => (g.use live).run.map Sparse.den

theorem Walk.bill_iff {live t u} (w : Walk D S t) :
    w.bill live = some u ↔ Has D.sig S.ctx (S.at_ t) ∧ Admit D S live t u := by
  cases w with
  | no bad => exact iff_of_false (by simp [bill]) fun h => bad ⟨h.1,live,u,h.2⟩
  | yes g => exact ((g.use live).iff_run u).trans (and_iff_right g.has).symm

/-- A hit for one liveness demand can be reused at any extension. This
also covers a walk performed without memoization. No converse for misses. -/
theorem Extends.bill (ok : Ready D.sig) {r S' t live u} (x : Extends D r S S')
    {before : Walk D S t} (hit : before.bill live = some u)
    (after : Walk D S' (run r.sub t)) : after.bill live = some (r.pull u) := by
  obtain ⟨⟨A,j⟩,a⟩ := before.bill_iff.mp hit
  obtain ⟨σ,_,send⟩ := x.reuse ok
  obtain ⟨ty,b,_⟩ := send j a
  exact after.bill_iff.mpr ⟨⟨_,ty⟩,b⟩

/-- Even allowing the checker to pick any usage cannot evade a required
new linear name: the usage of the transported term is determined. -/
theorem Extends.accepted_iff (ok : Ready D.sig) {r S' t a u} (x : Extends D r S S')
    (n : Known D S') (j : TermOK D S t a u) :
    (∃ v, TermOK D S' (run r.sub t) (run r.sub a) v) ↔
    ∀ i m, r.back i = none → S'.names[i]? = some m → Fits m 0 := by
  rw [← x.term_iff ok j]
  refine ⟨?_,fun h => ⟨_,h⟩⟩
  rintro ⟨v,h⟩
  obtain ⟨_,_,send⟩ := x.reuse ok
  obtain ⟨ty,b,_⟩ := send j.typed j.admit
  have eq := fun {u} => (sharedWalk ok n (run r.sub t)).bill_iff (live := true) (u := u)
  have same : v = r.pull u := Option.some.inj
    (((eq (u := v)).mpr ⟨⟨_,h.typed⟩,h.admit⟩).symm.trans ((eq (u := r.pull u)).mpr ⟨⟨_,ty⟩,b⟩))
  exact same ▸ h

-- Check only new modes. Traverse the list once, without repeated indexing.
private def freeAt (r : Ren) (k : Nat) : List Mode → Bool
  | [] => true
  | m::ms => ((r.back k).isSome || decide (Fits m 0)) && freeAt r (k+1) ms

private theorem freeAt_iff (r : Ren) (k : Nat) (ms : List Mode) :
    freeAt r k ms = true ↔ ∀ i m, r.back (k+i) = none → ms[i]? = some m → Fits m 0 := by
  induction ms generalizing k with
  | nil => simp [freeAt]
  | cons m ms ih =>
    rw [freeAt,Bool.and_eq_true,ih]
    constructor
    · rintro ⟨head,tail⟩ (_|i) b no e
      · cases e; simpa [show r.back k = none from no] using head
      · exact tail i b (by rwa [Nat.add_right_comm]) e
    · intro h
      refine ⟨?_,fun i b no e => h (i+1) b (by rwa [← Nat.add_assoc,Nat.add_right_comm]) e⟩
      cases e : r.back k with
      | none => simp [h 0 m e rfl]
      | some => rfl

/-- Re-check an accepted request after a certified change of scope. Only
the modes of names outside the image of the renaming have to be tested. -/
def Extends.recheck (ok : Ready D.sig) {r S' t a} (x : Extends D r S S')
    (n : Known D S') (old : CheckedTerm D S t a) :
    Decidable (CheckedTerm D S' (run r.sub t) (run r.sub a)) :=
  @decidable_of_iff _
    (freeAt r 0 S'.names = true)
    (by
      obtain ⟨⟨l,ty⟩,⟨_,paid⟩,⟨_,term⟩⟩ := old
      obtain ⟨_,_,send⟩ := x.reuse ok
      obtain ⟨ty',paid',_⟩ := send ty paid
      rw [runUniv] at ty'
      have accept := x.accepted_iff ok n term
      rw [freeAt_iff]
      simp only [Nat.zero_add]
      exact ⟨fun h => ⟨⟨l,ty'⟩,⟨_,paid'⟩,accept.mpr h⟩,fun h => accept.mp h.2.2⟩)
    inferInstance

theorem Extends.recheck_eq (ok : Ready D.sig) {r S' t a} (x : Extends D r S S')
    (n : Known D S') (old : CheckedTerm D S t a) :
    x.recheck ok n old = termR ok n (run r.sub t) (run r.sub a) :=
  Subsingleton.elim ..

/-- A term over the entries `is` needs no check either. -/
theorem Linked.term (ok : Ready D.sig) {is t a u} (l : Linked D is) (j : TermOK D (scope is) t a u)
    (free : ∀ i m, l.ren.back i = none → l.out.scope.names[i]? = some m → Fits m 0) :
    TermOK D (OneContext.scope l.out.items) (run l.ren.sub t) (run l.ren.sub a) (l.ren.pull u) := l.out.eq ▸ l.ext.term ok j free

/-- A completed link supplies a closed typed substitution for the entire part. -/
theorem Linked.values {is} (l : Linked D is) (w : Whole l.out.items) :
    ∃ σ, Maps D.sig σ (scope is).ctx [] ∧ ∀ i, l.out.scope.sub (l.ren.to i) = UK3.run σ ((scope is).sub i) := by
  obtain ⟨T,f,e⟩ := l.ext
  cases f with
  | @mk σ h m =>
    have z : h = [] := by
      have := e.ctx
      rw [l.out.eq,wholeCtx w] at this
      exact this.symm
    subst z
    exact ⟨σ,m.typed,fun i => congrFun e.sub i⟩

/-- Even a law without a usage budget rules out a completed link. -/
theorem Linked.conflict (T : Table D) (K : Declared D.sig) {is}
    (l : Linked D is) (w : Whole l.out.items)
    {key g xs t} (found : D.sig.find key = some g) (empty : g.shape.rows = [])
    (j : Types D.sig (scope is).ctx t (.fam key xs)) : False := by
  obtain ⟨_,maps,_⟩ := l.values w
  exact noClosedMap K T.closed maps found empty j

#print axioms Linked.values
#print axioms Linked.conflict
#print axioms Built.grow
#print axioms DataOK.grow
#print axioms union
#print axioms linkAll
#print axioms Linked.term
end OneContext
