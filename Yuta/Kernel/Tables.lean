import Yuta.Kernel.DataRenaming
import Yuta.Kernel.CodeTransport

/-! Tables of families. What is accepted over a table is accepted over a larger
one, so two tables that agree on the names they share have a union, and nothing
is checked again. -/
namespace Yuta.Admission
open Yuta.Term Yuta.Metatheory Expr Yuta.Typing
open YutaUsage (Grant Fits Calls)

deriving instance ReflBEq, LawfulBEq for Binder
deriving instance ReflBEq, LawfulBEq for Field
deriving instance ReflBEq, LawfulBEq for Row
deriving instance ReflBEq, LawfulBEq for Family
deriving instance ReflBEq, LawfulBEq for Yuta.Typing.Decl

/-- `L` has every family of `D`, with the same marks. -/
structure Larger (D L : Fams) : Prop where
  find : ∀ k f, D.sig.find k = some f → L.sig.find k = some f
  hole : ∀ k c, D.sig.hole? k = some c → L.sig.hole? k = some c
  need : ∀ k f, D.sig.find k = some f → L.need k = D.need k

theorem Larger.refl (D : Fams) : Larger D D := ⟨fun _ _ h => h,fun _ _ h => h,fun _ _ _ => rfl⟩
theorem Larger.trans {D L F : Fams} (a : Larger D L) (b : Larger L F) : Larger D F :=
  ⟨fun k f h => b.find k f (a.find k f h),fun k c h => b.hole k c (a.hole k c h),fun k f h => (b.need k f (a.find k f h)).trans (a.need k f h)⟩

section
variable {D L : Fams} (w : Larger D L)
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

/-- A larger table preserves all six judgments. The only observations of
the table are lookups and the copy requirements of the families found.
In particular, weakening does not require normalization or a fresh proof
of well-formedness for either table. -/
theorem Larger.transport {c} (p : Derivation Selected c) :
    match c with
    | .tyAt c d g t a => D.sig = d → Derivation Selected (.tyAt c L.sig g t a)
    | .args d g seen bs xs => D.sig = d → Insts L.sig g seen bs xs
    | .arms d g n ps k xs m cs => D.sig = d → Arms L.sig g n ps k xs m cs
    | .stable .. => True
    | .use F s l t u => .placed D = F → Admit L s l t u
    | .pass F s l ms xs u => .placed D = F → Hands L s l ms xs u
    | .bills F s l n k cs ps => .placed D = F → Branches L s l n k cs ps := by
  induction p with
  | var e => rintro rfl; exact .var e
  | global e => rintro rfl; exact .global (w.hole _ _ e)
  | univ => rintro rfl; exact .univ
  | pi _ _ a e => rintro rfl; exact .pi (a rfl) (e rfl)
  | sigma _ _ a e => rintro rfl; exact .sigma (a rfl) (e rfl)
  | lam _ _ a e => rintro rfl; exact .lam (a rfl) (e rfl)
  | app _ j _ f x => rintro rfl; exact .app (f rfl) j (x rfl)
  | pack _ j _ a xs => rintro rfl; exact .pack (a rfl) j (xs rfl)
  | split _ j _ _ x m t => rintro rfl; exact .split (x rfl) j (m rfl) (t rfl)
  | fam f _ xs => rintro rfl; exact .fam (w.find _ _ f) (xs rfl)
  | intro f r _ xs => rintro rfl; exact .intro (w.find _ _ f) r (xs rfl)
  | elim f l b _ j n i _ _ x m arms => rintro rfl; exact .elim (w.find _ _ f) l b (x rfl) j n i (m rfl) (arms rfl)
  | conv _ j h => rintro rfl; exact .conv (h rfl) j
  | nil => rintro rfl; exact .nil
  | cons _ _ x xs => rintro rfl; exact .cons (x rfl) (xs rfl)
  | empty => rintro rfl; exact .empty
  | branch e i _ _ x xs => rintro rfl; exact .branch e i (x rfl) (xs rfl)
  | stable => trivial
  | useGlobal => intro h; cases h
  | useVar e => rintro rfl; exact .useVar e
  | useUniv => rintro rfl; exact .useUniv
  | usePi q _ _ a e => rintro rfl; exact .usePi (asksGrow w q) (a rfl) (e rfl)
  | useSigma q r _ _ a e => rintro rfl; exact .useSigma (asksGrow w q) (asksGrow w r) (a rfl) (e rfl)
  | useLam q _ _ f a e => rintro rfl; exact .useLam (asksGrow w q) (a rfl) (e rfl) f
  | useRedex q _ _ g _ _ _ f ty j a x e => intro h; cases h; exact .useRedex (asksGrow w q) (ty rfl) (j rfl) (givesGrow w g) (a rfl) (x rfl) (e rfl) f
  | useApp no _ _ _ g j f x => rintro rfl; exact .useApp no (j rfl) (f rfl) (x rfl) (givesGrow w g)
  | usePack j _ _ _ g h a x y => rintro rfl; exact .usePack j (a rfl) (x rfl) (y rfl) (givesGrow w g) (givesGrow w h)
  | useSplit _ _ _ _ _ f j ty x m e => rintro rfl; exact .useSplit (j rfl) (ty rfl) (x rfl) (m rfl) (e rfl) f
  | useFam f _ q xs => rintro rfl; exact .useFam (w.find _ _ f) (xs rfl) (filledGrow w f q)
  | useIntro f r _ q xs => rintro rfl; exact .useIntro (w.find _ _ f) r (xs rfl) (filledGrow w f q)
  | useElim f lp lb _ _ _ m x bs => rintro rfl; exact .useElim (w.find _ _ f) lp lb (m rfl) (x rfl) (bs rfl)
  | useNil => rintro rfl; exact .useNil
  | useCons _ g _ x xs => rintro rfl; exact .useCons (x rfl) (givesGrow w g) (xs rfl)
  | useEmpty => rintro rfl; exact .useEmpty
  | useBranch s _ _ x xs => rintro rfl; exact .useBranch s (x rfl) (xs rfl)

theorem typesGrow {g t a} (j : Types D.sig g t a) : Types L.sig g t a := w.transport j rfl
theorem typeGrow {g a} (h : TypeOf D.sig g a) : TypeOf L.sig g a := ⟨_,typesGrow w h.choose_spec⟩
open Surface.Machine in
/-- Extending the family table preserves the emitted instructions, including
the row and field layout of every constructor. -/
theorem _root_.Surface.Machine.Emits.grow {s l t c}
    (h : Emits D.sig s l t c) : Emits L.sig s l t c := by
  induction h using Generates.rec
    (motive_2 := fun s l k fs xs cs _ => EmitFields L.sig s l k fs xs cs) with
  | slot => exact .slot
  | univ => exact .univ
  | pi => exact .pi
  | sigma => exact .sigma
  | fam => exact .fam
  | lam _ x => exact .lam x
  | redex _ _ x y => exact .redex x y
  | app no j _ _ x y => exact .app no (typesGrow w j) x y
  | pack j _ _ x y => exact .pack j x y
  | unpack j _ _ x y => exact .unpack (typesGrow w j) x y
  | node f r _ xs => exact .node (w.find _ _ f) r xs
  | elim e _ _ bs x => exact .elim e bs x
  | nil => exact .nil
  | empty => exact .empty
  | cons _ _ x y => exact .cons x y

theorem Admit.grow {S live t u} (a : Admit D S live t u) : Admit L S live t u := w.transport a rfl

theorem ItemOK.grow {S i} (a : ItemOK D S i) : ItemOK L S i :=
  ⟨typeGrow w a.type,a.shown.imp fun _ s => s.grow w,fun t e =>
    let ⟨j,g,v,s,c⟩ := a.body t e
    ⟨typesGrow w j,givesGrow w g,v,s.grow w,c⟩⟩

theorem Built.grow {is} (h : Built D is) : Built L is :=
  h.map fun i => i.grow w

theorem TermOK.grow {S t a u} (h : TermOK D S t a u) : TermOK L S t a u := ⟨typesGrow w h.typed,h.admit.grow w,h.budget⟩

theorem CheckedTerm.grow {S t a} (h : CheckedTerm D S t a) : CheckedTerm L S t a :=
  ⟨typeGrow w h.1,h.2.1.imp fun _ s => s.grow w,h.2.2.imp fun _ j => j.grow w⟩

theorem TypeW.grow {g a} (h : TypeW D g a) : TypeW L g a := ⟨typeGrow w h.1,h.2.imp fun _ s => s.grow w⟩
theorem SmallW.grow {g a} (h : SmallW D g a) : SmallW L g a := ⟨typesGrow w h.1,h.2.imp fun _ s => s.grow w⟩
theorem ParamsW.grow {need i g as} (h : ParamsW D need i g as) : ParamsW L need i g as := by
  induction as generalizing i g with
  | nil => trivial
  | cons a as ih => exact ⟨h.1.grow w,ih h.2⟩
theorem IndexW.grow {g as} (h : IndexW D g as) : IndexW L g as := by
  induction as generalizing g with
  | nil => trivial
  | cons a as ih => exact ⟨h.1.grow w,ih h.2⟩
theorem RowW.grow {f res i g fs} (h : RowW D f res i g fs) : RowW L f res i g fs := by
  induction fs generalizing i g with
  | nil => exact ⟨h.1,h.2.grow w⟩
  | cons a fs ih => exact ⟨h.1,h.2.1.grow w,⟨asksGrow w h.2.2.1.1,fun s c => copyGrow w (h.2.2.1.2 s c)⟩,ih h.2.2.2⟩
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
theorem DataOK.grow {D L : Fams} {f need} (w : Larger D L) (h : DataOK D f need) (fresh : Fresh L.sig f.name) :
    DataOK L f need := by
  obtain ⟨h,rows⟩ := h
  have head : HeadW L f need := ⟨fresh,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1.grow w,h.2.2.2.2.2.2.grow w⟩
  exact ⟨head,fun r m => (rows r m).grow (D := D.opened f need) (L := L.opened f need) (w.data (g := (declStill f).header) rfl need)⟩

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
          some ⟨u.fams.push f need,.push u.log f need (ok.grow u.left fresh),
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
  have t : Yuta.Typing.Maps D.sig (run q ∘ r) g k := by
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

theorem Stored.larger {L : Fams} {is cs} (a : Stored D is cs)
    (w : Larger D L) : Stored L is cs := by
  induction a with
  | nil => exact .nil
  | cons _ cert ih =>
    refine .cons ih fun t e => ?_
    obtain ⟨ad,gen,roots⟩ := cert t e
    exact ⟨ad.grow w,gen.grow w,roots⟩

/-- A checked module over a larger table. -/
def Module.larger {L : Fams} (m : Module D) (w : Larger D L) : Module L where
  items := m.items
  scope := m.scope
  eq := m.eq
  built := m.built.grow w
  entries := m.entries
  stored := m.stored.larger w
  known := {
    cells := m.known.cells
    depth := m.known.depth
    length := m.known.length
    formed := by
      have := m.known.formed
      generalize m.scope.ctx = g at this
      induction this with
      | nil => exact .nil
      | cons _ j ih => exact .cons ih (typesGrow w j)
    typed := fun i c e => have ⟨a,b,t,u⟩ := m.known.typed i c e; ⟨a,b,typesGrow w t,typeGrow w u⟩}

/-- `is` as it stands in a module: its names have become names of `out`. -/
structure Linked (D : Fams) (is : List Item) where
  ren : Ren
  out : Module D
  ext : Extends D ren (scope is) out.scope

/-- A second link may fill holes left by the first. The final module
already contains the saved entries, so composing links needs no walk. -/
def Linked.compose (ok : Ready D.sig) {is} (l : Linked D is)
    (next : Linked D l.out.items) : Linked D is :=
  ⟨l.ren.then next.ren,next.out,l.ext.trans ok (by rw [l.out.eq]; exact next.ext)⟩

theorem Linked.compose_usage (ok : Ready D.sig) {is} (l : Linked D is)
    (next : Linked D l.out.items) (u : Uses) :
    (l.compose ok next).ren.pull u = next.ren.pull (l.ren.pull u) :=
  Ren.pull_then _ _ _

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
    ⟨⟨i.mode::S.names,S.ctx,Yuta.Admission.putLazy S.sub x⟩,by simp only [Scope.add,e,putLazyIs,p]; rfl,
      n.putLazy (x := x) (a := A) (a ▸ p ▸ (h.body t e).1) (a ▸ h.type)⟩

def Module.grow (ok : Ready D.sig) (m : Module D) (i : Item) (h : ItemOK D m.scope i)
    (c : Saved D m.scope i) : Module D :=
  m.extend i h (m.known.add ok i h) c

theorem Module.growScope (ok : Ready D.sig) (m : Module D) (i : Item) (h : ItemOK D m.scope i)
    {c : Saved D m.scope i} : (m.grow ok i h c).scope = m.scope.add i :=
  (m.known.add ok i h).eq

/-- The next entry needs no check. -/
def Linked.add (ok : Ready D.sig) {is} (l : Linked D is) (i : Item) (a : ItemOK D (scope is) i)
    (source : Saved D (scope is) i) : Linked D (i::is) :=
  ⟨l.ren.up,l.out.grow ok (i.rename l.ren) (l.ext.item ok a) (Saved.rename ok l.ext a source),by
    rw [Module.growScope]; exact l.ext.add ok a⟩

/-- Both a linked name and an edited body discharge the same assumption. -/
def Linked.supply (T : Table D) {is} (l : Linked D is) (i : Item)
    (a : ItemOK D (scope is) i) (hole : i.body = none) (body : Expr)
    (b : ItemOK D l.out.scope ⟨i.mode,run l.ren.sub i.ty,some body⟩)
    (g : Grown D l.out.scope ⟨i.mode,run l.ren.sub i.ty,some body⟩)
    (c : Saved D l.out.scope ⟨i.mode,run l.ren.sub i.ty,some body⟩) : Linked D (i::is) :=
  ⟨l.ren.up,l.out.extend _ b g c,by
    have x := l.ext.add T.ready a
    have e : i.rename l.ren = ⟨i.mode,run l.ren.sub i.ty,none⟩ := by simp [Item.rename,hole]
    rw [e] at x
    simp only [Module.extend,g.eq]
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
    | .isTrue t => match whenR (p := i.mode = .copied) fun _ =>
        copyR (d := D.sig) (free := marks S.ctx) (Yuta.Typing.rawSN T.ready K.formed t) with
      | .isFalse _ => none
      | .isTrue g => match whenR (p := i.mode.consumes = true) fun _ => (Sparse.denOne j ▸ reusableR S.frame (.one j) : Decidable (Reusable S.frame (delta j))) with
        | .isFalse _ => none
        | .isTrue u =>
          have at_ : S.at_ (.var j) = S.sub j := by unfold Scope.at_; rw [place]
          have b : ItemOK D S ⟨i.mode,ty,some (.var j)⟩ := ⟨h.type,h.shown,fun x e => by
            cases e; rw [at_]; exact ⟨t,g,_,.useVar lt,u⟩⟩
          -- The lookup already supplies the variable rule and its exact bill.
          some (l.supply T i a hole (.var j) b (l.out.known.add T.ready _ b)
            (saveBody rfl (.pure (Surface.Machine.Direct.slot _ _ j)) (.one j)
              (by rw [Sparse.denOne]; exact .useVar lt)))

/-- An implementation occupies the original assumption's slot. -/
theorem Linked.fillShape {T : Table D} {is} {l : Linked D is} {i a hole j out}
    (e : l.fill T i a hole j = some out) :
    out.ren = l.ren.up ∧ ∃ y, out.out.items = y :: l.out.items ∧
      y.body = some (.var j) ∧ out.out.entries.tail = l.out.entries := by
  unfold fill at e
  split at e
  · contradiction
  · dsimp only at e
    split at e <;> try contradiction
    split at e <;> try contradiction
    split at e <;> try contradiction
    cases e
    exact ⟨rfl,_,rfl,rfl,rfl⟩

/-- At a whole-module link every preceding client name keeps its slot,
including each hole filled with a reference. Reuse both trees verbatim. -/
def Linked.retain (ok : Ready D.sig) {is} (l : Linked D is)
    (fixed : l.ren.Fixes (scope is).names.length)
    (i : Item) (a : ItemOK D (scope is) i) (c : Saved D (scope is) i) : Linked D (i::is) :=
  have eq := a.fixed fixed
  have valid : ItemOK D l.out.scope i := eq ▸ l.ext.item ok a
  ⟨l.ren.up,l.out.grow ok i valid ⟨c.val,c.property.fixed ok l.ext a fixed⟩,by
    rw [Module.growScope]
    simpa only [scope,eq] using l.ext.add ok a⟩

/-- Traverse a newest-first list from its checked boundary. Both the
prepared input and the result are indexed by the suffix already processed.
Only an explicit filler for an assumption reaches the plug operation. -/
@[specialize] def linkSuffix {α : Type} {P L : List Item → Type}
    (start : L []) (tail : ∀ {i is}, P (i::is) → P is)
    (keep : ∀ {is}, L is → (i : Item) → P (i::is) → L (i::is))
    (plug : ∀ {is}, L is → (i : Item) → P (i::is) → i.body = none → α → Option (L (i::is))) :
    (is : List Item) → P is → List (Option α) → Option (L is)
  | [],_,_ => some start
  | i::is,h,fills =>
    match linkSuffix start tail keep plug is (tail h) fills.tail with
    | none => none
    | some l => match hole : i.body, fills.head? with
      | none,some (some j) => plug l i h hole j
      | _,_ => some (keep l i h)

private theorem fixedUp {r : Ren} {is : List Item}
    (fixed : r.Fixes (scope is).names.length) (i : Item) :
    r.up.Fixes (scope (i::is)).names.length := by
  rw [scope,Scope.add]; cases i.body <;> exact fixed.up

abbrev linkEntries (T : Table D) (out : Module D) :=
  linkSuffix (α := Nat) (P := Prepared D)
    (L := fun is => {l : Linked D is // l.ren.Fixes (scope is).names.length})
    ⟨⟨.over out.items.length,out,by rw [out.eq]; exact .empty T out.built⟩,
      fun _ lt => absurd lt (Nat.not_lt_zero _)⟩
    Prepared.tail
    (fun l i h => ⟨l.val.retain T.ready l.property i h.item h.head,fixedUp l.property i⟩)
    (fun l i h hole j =>
      match e : l.val.fill T i h.item hole (l.val.out.items.length-1-j) with
      | none => none
      | some next => some ⟨next,by rw [(Linked.fillShape e).1]; exact fixedUp l.property i⟩)

def linkAll (T : Table D) (out : Module D) (is : List Item) (h : Prepared D is)
    (fills : List (Option Nat)) : Option (Linked D is) :=
  (linkEntries T out is h fills).map Subtype.val

def linkStored (T : Table D) (out client : Module D) :=
  linkAll T out client.items client.prepared

/-- Every definition in the client keeps its original declaration and
the entire saved entry, including its executable plan. Only assumptions
can acquire a new body. -/
theorem linkAll_reuses {T : Table D} {out : Module D} {is h fills l}
    (hit : linkAll T out is h fills = some l) :
    ∀ (k : Nat) (i : Item), is[k]? = some i → i.body ≠ none →
      l.out.items[k]? = some i ∧ l.out.entries[k]? = h.entries[k]? := by
  induction is generalizing fills with
  | nil => simp
  | cons item is ih =>
    rw [linkAll,linkEntries,linkSuffix,← linkEntries] at hit
    cases e : linkEntries T out is h.tail fills.tail with
    | none => rw [e] at hit; contradiction
    | some pair =>
      obtain ⟨p,fixed⟩ := pair
      rw [e] at hit
      have prev := ih (h := h.tail) (fills := fills.tail) (l := p) (by rw [linkAll,e]; rfl)
      simp only [Prepared.tail,List.getElem?_tail] at prev
      dsimp only at hit
      split at hit
      · rename_i j hole _
        split at hit
        · contradiction
        · rename_i next ok
          cases hit
          obtain ⟨_,y,items,_,entries⟩ := Linked.fillShape ok
          rintro (_|k) i found body
          · cases found; contradiction
          · have old := prev k i found body
            rw [items,List.getElem?_cons_succ,← List.getElem?_tail,entries]
            exact old
      · cases hit
        rintro (_|k) i found body
        · cases found
          refine ⟨rfl,?_⟩
          change some h.head.val = h.entries[0]?
          obtain ⟨_,_,stored⟩ := h
          cases stored; rfl
        · exact prev k i found body

#print axioms linkAll_reuses

/-- Resume at a certified boundary. The suffix is newest first, just like
the module. Only connections to new fillers require a comparison. -/
abbrev Linked.resumeWith {α : Type} (T : Table D)
    (plug : ∀ {xs}, Linked D xs → (i : Item) → ItemOK D (scope xs) i →
      i.body = none → α → Option (Linked D (i::xs)))
    {base : List Item} (start : Linked D base) :=
  linkSuffix (α := α) (P := fun is => Prepared D (is ++ base))
    (L := fun is => Linked D (is ++ base)) start
    (fun h => Prepared.tail h)
    (fun l i h => l.add T.ready i (Prepared.item h) (Prepared.head h))
    (fun l i h => plug l i (Prepared.item h))

def Linked.resume (T : Table D) {base : List Item} (start : Linked D base) :=
  start.resumeWith (α := Nat) T fun l i a hole j => l.fill T i a hole (l.out.items.length-1-j)

private theorem rename_same (i : Item) : i.rename .same = i := by
  have e : run Ren.same.sub = id := idRun
  simp [Item.rename,e]

/-- With names fixed and no further fillers, the client is retained verbatim. -/
theorem Linked.resume_same (T : Table D) {base} (start : Linked D base)
    (same : start.ren = .same) (late : List Item) (h : Prepared D (late ++ base)) :
    ∃ l, start.resume T late h [] = some l ∧ l.ren = .same ∧
      l.out.items = late ++ start.out.items := by
  unfold Linked.resume
  induction late with
  | nil => exact ⟨start,rfl,same,rfl⟩
  | cons i is ih =>
      obtain ⟨l,e,r,items⟩ := ih h.tail
      refine ⟨l.add T.ready i h.item h.head,?_,?_,?_⟩
      · unfold Linked.resumeWith at e ⊢
        rw [linkSuffix]
        simp only [List.tail_nil,e]
        split <;> first | rfl | contradiction
      · change l.ren.up = _
        rw [r,Ren.up_same]
      · change i.rename l.ren :: l.out.items = _
        rw [r,rename_same,items]; rfl

/-- A client checked against a hole can be reused with any implementation
accepted at its interface. Only the replacement goes through the checker. -/
def Module.install (T : Table D) (base : Module D) (m : Grant) (a : Expr)
    (late : List Item) (client : Prepared D (late ++ ⟨m,a,none⟩::base.items)) (body : Expr) :
    Option (Linked D (late ++ ⟨m,a,none⟩::base.items)) :=
  let i : Item := ⟨m,a,some body⟩
  match step T.ready base.known i with
  | .no _ => none
  | .yes valid dst eq k saved =>
    let start : Linked D (⟨m,a,none⟩::base.items) :=
      ⟨.same,base.extend i valid ⟨dst,eq,k⟩ (saved rfl),by
        simp only [Module.extend,eq,base.eq]
        exact ⟨_,fillHole T base.built (base.eq ▸ valid),fun _ => rfl,rfl,rfl⟩⟩
    start.resume T late client []

theorem Module.install_iff (T : Table D) (base : Module D) (m : Grant) (a : Expr)
    (late : List Item) (client : Prepared D (late ++ ⟨m,a,none⟩::base.items)) (body : Expr) :
    (∃ l, base.install T m a late client body = some l ∧ l.ren = .same ∧
      l.out.items = late ++ ⟨m,a,some body⟩::base.items) ↔ ItemOK D base.scope ⟨m,a,some body⟩ := by
  unfold install
  dsimp only
  cases step T.ready base.known ⟨m,a,some body⟩ with
  | no bad => simp [bad]
  | yes good => exact iff_of_true (Linked.resume_same T _ rfl late client) good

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
  obtain ⟨_,b,_⟩ := send j.typed j.admit
  have same := (sharedWalk ok n _).usage_unique ⟨_,h.typed⟩ h.admit b
  exact same ▸ h

-- Check only new modes. Traverse the list once, without repeated indexing.
private def freeAt (r : Ren) (k : Nat) : List Grant → Bool
  | [] => true
  | m::ms => ((r.back k).isSome || decide (Fits m 0)) && freeAt r (k+1) ms

private theorem freeAt_iff (r : Ren) (k : Nat) (ms : List Grant) :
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

/-- Forward transport requires no cache of known destination declarations. -/
theorem Extends.checked (ok : Ready D.sig) {r S' t a} (x : Extends D r S S')
    (old : CheckedTerm D S t a)
    (free : ∀ i m, r.back i = none → S'.names[i]? = some m → Fits m 0) :
    CheckedTerm D S' (run r.sub t) (run r.sub a) := by
  obtain ⟨⟨l,ty⟩,⟨_,paid⟩,⟨_,term⟩⟩ := old
  obtain ⟨_,_,send⟩ := x.reuse ok
  obtain ⟨ty',paid',_⟩ := send ty paid
  rw [runUniv] at ty'
  exact ⟨⟨l,ty'⟩,⟨_,paid'⟩,_,x.term ok term free⟩

theorem Extends.checked_iff (ok : Ready D.sig) {r S' t a} (x : Extends D r S S')
    (n : Known D S') (old : CheckedTerm D S t a) :
    CheckedTerm D S' (run r.sub t) (run r.sub a) ↔
    ∀ i m, r.back i = none → S'.names[i]? = some m → Fits m 0 := by
  refine ⟨?_,x.checked ok old⟩
  obtain ⟨_,term⟩ := old.2.2
  exact fun h => (x.accepted_iff ok n term).mp h.2.2

/-- Re-check an accepted request after a certified change of scope. Only
the modes of names outside the image of the renaming have to be tested. -/
def Extends.recheck (ok : Ready D.sig) {r S' t a} (x : Extends D r S S')
    (n : Known D S') (old : CheckedTerm D S t a) :
    Decidable (CheckedTerm D S' (run r.sub t) (run r.sub a)) :=
  @decidable_of_iff _
    (freeAt r 0 S'.names = true)
    (by rw [freeAt_iff,x.checked_iff ok n old]; simp only [Nat.zero_add])
    inferInstance

theorem Extends.recheck_eq (ok : Ready D.sig) {r S' t a} (x : Extends D r S S')
    (n : Known D S') (old : CheckedTerm D S t a) :
    x.recheck ok n old = termR ok n (run r.sub t) (run r.sub a) :=
  Subsingleton.elim ..

/-- A term over the entries `is` needs no check either. -/
theorem Linked.term (ok : Ready D.sig) {is t a u} (l : Linked D is) (j : TermOK D (scope is) t a u)
    (free : ∀ i m, l.ren.back i = none → l.out.scope.names[i]? = some m → Fits m 0) :
    TermOK D (Yuta.Admission.scope l.out.items) (run l.ren.sub t) (run l.ren.sub a) (l.ren.pull u) := l.out.eq ▸ l.ext.term ok j free

/-- A completed link supplies a closed typed substitution for the entire part. -/
theorem Linked.values {is} (l : Linked D is) (w : Whole l.out.items) :
    ∃ σ, Maps D.sig σ (scope is).ctx [] ∧ ∀ i, l.out.scope.sub (l.ren.to i) = Yuta.Metatheory.run σ ((scope is).sub i) := by
  obtain ⟨σ,maps,place,_⟩ := l.ext.substitution
  rw [l.out.eq,wholeCtx w] at maps
  refine ⟨σ,maps,fun i => ?_⟩
  simpa only [runVar,Ren.sub,Scope.at_,Yuta.Admission.place] using place (.var i)

/-- Even a law without a usage budget rules out a completed link. -/
theorem Linked.conflict (T : Table D) (K : Declared D.sig) {is}
    (l : Linked D is) (w : Whole l.out.items)
    {key g xs t} (found : D.sig.find key = some g) (empty : g.shape.rows = [])
    (j : Types D.sig (scope is).ctx t (.fam key xs)) : False := by
  obtain ⟨_,maps,_⟩ := l.values w
  exact noClosedMap K T.closed maps found empty j

#print axioms Extends.trans
#print axioms Ren.pull_then
#print axioms Extends.bill
#print axioms Extends.accepted_iff
#print axioms Module.install_iff
#print axioms Extends.recheck_eq
#print axioms Linked.compose_usage
#print axioms Linked.values
#print axioms Linked.conflict
#print axioms Built.grow
#print axioms DataOK.grow
#print axioms union
#print axioms linkAll
#print axioms linkStored
#print axioms Linked.term
end Yuta.Admission
