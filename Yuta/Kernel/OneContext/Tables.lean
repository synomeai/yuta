import Yuta.Kernel.OneContext.Data
import Yuta.Kernel.OneContext.Names

/-! Tables of families. What is accepted over a table is accepted over a larger
one, so two tables that agree on the names they share have a union, and nothing
is checked again. -/
namespace OneContext
open UK2 UK3 Expr Param
open YutaUsage (Mode Fits Calls)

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

theorem copiesGrow {d e : Sig} (w : ∀ k f, d.find k = some f → e.find k = some f) (t : Expr) : ∀ {free}, copies d free t = true → copies e free t = true := by
  induction t using Expr.rec (motive_2 := fun xs => ∀ x ∈ xs, ∀ {free}, copies d free x = true → copies e free x = true) with
  | nil => rename_i m _ _; cases m
  | cons x xs a b =>
    rename_i y m _ h
    rcases List.mem_cons.mp m with rfl | m
    · exact a h
    · exact b y m h
  | univ => intro _ _; rw [copies]
  | var => intro _ h; rw [copies] at h ⊢; exact h
  | pi k => intro _ h; cases k <;> simp_all [copies]
  | app f x a _ => intro _ h; rw [copies] at h ⊢; exact a h
  | lam k b a t _ y => intro _ h; rw [copies] at h ⊢; exact y h
  | sigma b c a t x y =>
    intro _ h
    rw [copies] at h ⊢
    simp only [Bool.and_eq_true,Bool.or_eq_true] at h ⊢
    exact ⟨h.1.imp id x,h.2.imp id y⟩
  | fam k xs ih =>
    intro free h
    rw [copies] at h ⊢
    cases f : d.find k with
    | none => simp [f] at h
    | some g =>
      rw [w k g f]; rw [f] at h
      simp only [Option.bind_some] at h ⊢
      cases s : g.share with
      | none => simp [s] at h
      | some ps =>
        simp only [s,List.all_eq_true] at h ⊢
        intro i m
        have := h i m
        split at this
        · rename_i l; rw [dite_eq_left l]; exact ih _ (List.getElem_mem l) this
        · contradiction
  | _ => intro _ h; rw [copies] at h <;> first | contradiction | (intros; contradiction)

section
variable {D L : Fams} (w : Larger D L) (K : Param.Known D.sig) (T : Tidy L.sig)
include w

theorem copyGrow {free a} (h : Copyable D.sig free a) : Copyable L.sig free a := by
  obtain ⟨n,p,s,c⟩ := h; exact ⟨n,p,s,copiesGrow w.find _ c⟩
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
  · have l : i < g.length := by
      unfold marks at m; split at m
      · rename_i e; exact (List.getElem?_eq_some_iff.mp e).choose
      · cases m
    exact (a.images i m).sub b.images (snAt ok b.formed (mapsHas a.typed i l) b.typed)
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
    | .isTrue t => match givesR T.ready K.formed i.mode ⟨_,t⟩ with
      | .isFalse _ => none
      | .isTrue g => match whenR (p := i.mode.consumes = true) fun _ => (Sparse.denOne j ▸ reusableR S.frame (.one j) : Decidable (Reusable S.frame (delta j))) with
        | .isFalse _ => none
        | .isTrue u =>
          have at_ : S.at_ (.var j) = S.sub j := by unfold Scope.at_; rw [place]
          have b : ItemOK D S ⟨i.mode,ty,some (.var j)⟩ := ⟨h.type,h.shown,fun x e => by
            cases e; rw [at_]; exact ⟨t,g,_,.var lt,u⟩⟩
          some ⟨l.ren.up,l.out.grow T.ready _ b,by
            have x := l.ext.add T.ready a
            have e : i.rename l.ren = ⟨i.mode,ty,none⟩ := by simp [Item.rename,hole,ty]
            rw [e] at x
            rw [Module.growScope]
            refine x.follow T.ready ?_
            have key : ∀ S, S = OneContext.scope l.out.items → ItemOK D S ⟨i.mode,ty,some (.var j)⟩ →
                Follows D (S.add ⟨i.mode,ty,none⟩) (S.add ⟨i.mode,ty,some (.var j)⟩) := by
              rintro _ rfl b; exact fillHole T l.out.built b
            exact key _ l.out.eq b⟩

/-- Put the entries `is` into `out`. A hole of `is` may be filled by an entry of
`out`, counted from the oldest. -/
def linkAll (T : Table D) (out : Module D) : (is : List Item) → Built D is → List (Option Nat) → Option (Linked D is)
  | [],_,_ => some ⟨.over out.items.length,out,by rw [out.eq]; exact .empty T out.built⟩
  | i::is,h,fills =>
    have ⟨h,a⟩ : Built D is ∧ ItemOK D (scope is) i := by cases h; constructor <;> assumption
    match linkAll T out is h fills.tail with
    | none => none
    | some l => match hole : i.body, fills.head? with
      | none,some (some j) => l.fill T i a hole (l.out.items.length-1-j)
      | _,_ => some (l.add T.ready i a)

/-- A term over the entries `is` needs no check either. -/
theorem Linked.term (ok : Ready D.sig) {is t a u} (l : Linked D is) (j : TermOK D (scope is) t a u)
    (free : ∀ i m, l.ren.back i = none → l.out.scope.names[i]? = some m → Fits m 0) :
    TermOK D (OneContext.scope l.out.items) (run l.ren.sub t) (run l.ren.sub a) (l.ren.pull u) := l.out.eq ▸ l.ext.term ok j free

#print axioms Built.grow
#print axioms DataOK.grow
#print axioms union
#print axioms linkAll
#print axioms Linked.term
end OneContext
