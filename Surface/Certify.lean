import Surface.Calm
import Surface.Halts
import Surface.Translation

/-! **Deciding the premises for a program that was built.** `certify` looks at
the kernel, the tables that both readers use and the sources, reads every
function again, and returns a proof of `Program`. So `Program.right` holds for
each program for which it returns something, with nothing assumed. It covers
finished programs whose functions have no `fn(...)`, and says nothing about the
others. -/
namespace Surface.Reread
open UK2 UK2.Expr UK3
open _root_.Param (Sig Declared Decl)
open OneContext.Moves (Even El Ty Vals Shut Ev First indicesAt fieldsAt resultAt)
open OneContext.Many (erase eraseJoin)
open Meaning (evalAt)

structure Shown (P : Prop) : Type where
  proof : P
local macro "Sure" p:term:max : term => `(Option (Shown $p))
def sure (P : Prop) [d : Decidable P] : Sure P := match d with | .isTrue h => some ⟨h⟩ | .isFalse _ => none
def same? {α} [BEq α] [LawfulBEq α] (x y : α) : Sure (x = y) := if h : (x == y) = true then some ⟨eq_of_beq h⟩ else none
def every {α : Type} {P : α → Prop} : (l : List α) → (∀ a ∈ l, Sure (P a)) → Sure (∀ a ∈ l, P a)
  | [],_ => some ⟨fun _ h => by cases h⟩
  | a::l,f => do
    let ⟨h⟩ ← f a (.head _)
    let ⟨k⟩ ← every l fun b m => f b (.tail _ m)
    some ⟨fun b m => by cases m with | head => exact h | tail _ m => exact k b m⟩

/-! ### Names of declarations -/

def plainB (k : String) : Bool := k.toList.head? != some '$'
theorem plainOf {k} (h : plainB k = true) : Plain k := by
  constructor <;> intro n e <;> subst e <;> simp [plainB,freshName,partName,String.toList_append] at h
mutual
def inB : Nat → Expr → Bool
  | _,.univ _ => true
  | n,.var i => i < n
  | _,.global k => plainB k
  | n,.pi _ _ a t | n,.lam _ _ a t | n,.sigma _ _ a t => inB n a && inB (n+1) t
  | n,.app f x => inB n f && inB n x
  | n,.pack s x y => inB n s && (inB n x && inB n y)
  | n,.split x m t => inB n x && (inB (n+1) m && inB (n+2) t)
  | n,.fam _ xs | n,.intro _ _ xs => insB n xs
  | n,.elim _ _ m bs x => inB n m && (insB n bs && inB n x)
def insB : Nat → List Expr → Bool
  | _,[] => true
  | n,x::xs => inB n x && insB n xs
end
theorem inOf (t : Expr) : ∀ {n}, inB n t = true → In Plain n t := by
  induction t using Expr.rec (motive_2 := fun xs => ∀ {n}, insB n xs = true → Ins Plain n xs) with
  | nil => trivial
  | univ => intros; trivial
  | var i => intro n h; simpa [inB,In] using h
  | global => intro n h; exact plainOf (by simpa [inB] using h)
  | cons _ _ a b => rename_i n h; simp only [insB,Bool.and_eq_true] at h; exact ⟨a h.1,b h.2⟩
  | pi _ _ _ _ a b | lam _ _ _ _ a b | sigma _ _ _ _ a b | app _ _ a b => intro n h; simp only [inB,Bool.and_eq_true] at h; exact ⟨a h.1,b h.2⟩
  | pack _ _ _ a b c | split _ _ _ a b c | elim _ _ _ _ _ a b c => intro n h; simp only [inB,Bool.and_eq_true] at h; exact ⟨a h.1,b h.2.1,c h.2.2⟩
  | fam _ _ a | intro _ _ _ a => intro n h; simp only [inB] at h; exact a h
theorem insOf {n xs} (h : insB n xs = true) : Ins Plain n xs := inOf (.fam "" xs) (by simpa [inB] using h)
def teleB : Nat → Ctx → Bool
  | _,[] => true
  | n,b::bs => inB n b.ty && teleB (n+1) bs
theorem teleOf : ∀ {bs n}, teleB n bs = true → Tele Plain n bs
  | [],_,_ => trivial
  | _::_,_,h => by simp only [teleB,Bool.and_eq_true] at h; exact ⟨inOf _ h.1,teleOf h.2⟩

/-! ### The tables -/

def known? (v : View) (b : v.bodies = fun _ => none) (fs : Fams) (e : fs = v.w.env.families) : Sure (Known v fs) := do
  let ⟨defs⟩ ← every (P := fun p : String × Expr => plainB p.1 = true ∧ inB 0 p.2 = true) v.w.defs fun _ _ => sure _
  let ⟨tables⟩ ← every (P := fun p : String × Bool × Family => teleB 0 (p.2.2.indices.map Binder.index) = true ∧
    ∀ r ∈ p.2.2.rows, teleB 0 (r.fields.map (Field.binding p.1)) = true ∧ insB r.fields.length r.result = true) fs fun _ _ => sure _
  let ⟨sorted⟩ ← sure (v.w.sorted = true)
  let ⟨hidden⟩ ← every (P := fun i : Inst => i.opaque_ = false) v.w.insts fun _ _ => sure _
  let ⟨once⟩ ← every (P := fun p : String × Bool × Family => fs.lookup p.1 = some p.2) fs fun _ _ => same? _ _
  let ⟨equal⟩ ← every (P := fun p : String × Bool × Family => isEq p.1 = true → (∀ i ∈ v.w.insts, i.family ≠ p.1) ∧
      ∃ types, types ≠ [] ∧ p.2.2 = equalityShape types (types.getLast?.getD default)) fs fun p _ =>
    if h : isEq p.1 = true then do
      let types := p.2.2.indices.dropLast
      let ⟨a⟩ ← sure (∀ i ∈ v.w.insts, i.family ≠ p.1)
      let ⟨b⟩ ← sure (types.isEmpty = false)
      let ⟨c⟩ ← same? p.2.2 (equalityShape types (types.getLast?.getD default))
      some ⟨fun _ => ⟨a,types,(by simpa using b),c⟩⟩
    else some ⟨fun k => _root_.absurd k h⟩
  let ⟨insts⟩ ← every (P := fun i : Inst => insB 0 i.sort = true ∧ ∀ b f, fs.lookup i.family = some (b,f) → i.sort.length ≤ f.indices.length) v.w.insts fun i _ => do
    let ⟨a⟩ ← sure (insB 0 i.sort = true)
    match q : fs.lookup i.family with
    | none => some ⟨a,fun _ _ h => by rw [q] at h; cases h⟩
    | some (_,f) => do
      let ⟨l⟩ ← sure (i.sort.length ≤ f.indices.length)
      some ⟨a,fun _ _ h => by rw [q] at h; cases h; exact l⟩
  let ⟨fns⟩ ← every (P := fun p : String × FnEntry => ∀ f, p.2.state = .done f → plainB f.key = true ∧ inB 0 f.ty = true) v.w.fns fun p _ =>
    match q : p.2.state with
    | .done f => do let ⟨h⟩ ← sure (plainB f.key = true ∧ inB 0 f.ty = true); some ⟨fun _ e => by cases e; exact h⟩
    | .pending | .busy => some ⟨fun _ e => by cases e⟩
  some ⟨{
    bodies := fun k i t h => by rw [b] at h; cases h
    defs := fun k t h => have ⟨a,b⟩ := defs _ (lookupMem h); ⟨plainOf a,inOf _ b⟩
    tables := fun k b f h => have ⟨a,r⟩ := tables _ (lookupMem h); ⟨teleOf a,fun x m => ⟨teleOf (r x m).1,insOf (r x m).2⟩⟩
    sorted := e ▸ sortedView sorted
    hidden := fun i m h => by rw [hidden i m] at h; cases h
    once := once
    equal := fun k b f h q => equal _ (lookupMem h) q
    insts := fun i m b f h => ⟨insOf (insts i m).1,(insts i m).2 b f h⟩
    fns := fun k e f m h => have ⟨a,b⟩ := fns _ m f h; ⟨plainOf a,inOf _ b⟩}⟩

/-! ### The kernel's terms -/

/-- What the names of the reader are in the kernel: a family of the table, and
an entry with every body in its place. -/
def mapOf (d : Kernel) : SigMap where
  fam := fun k => match d.needs.get? k with | some f => f | none => {name := "?" ++ k}
  glob := fun k => match d.level.get? k with
    | some l => if d.module.items.length-1-l < d.module.known.cells.length then d.module.scope.sub (d.module.items.length-1-l) else .global k
    | none => .global k

variable {d : Kernel}
theorem cellTyped (w : OneContext.Whole d.module.items) {i c} (e : d.module.known.cells[i]? = some c) :
    d.module.scope.sub i = (c.at_ d.module.known.depth).1 ∧ _root_.Param.Types d.fams.sig [] (d.module.scope.sub i) (c.at_ d.module.known.depth).2 := by
  obtain ⟨_,a,t,_⟩ := d.module.known.typed i c e
  have z : d.module.scope.ctx = [] := by rw [d.module.eq]; exact OneContext.wholeCtx w
  rw [z,← a] at t
  exact ⟨a,t⟩
theorem mapGlob (w : OneContext.Whole d.module.items) (k s) : UK3.run s ((mapOf d).glob k) = (mapOf d).glob k := by
  simp only [mapOf]
  split
  · split
    · rename_i h
      obtain ⟨_,t⟩ := cellTyped w (List.getElem?_eq_getElem h)
      exact _root_.Param.typedFixed t s (by simp)
    · exact runGlobal ..
  · exact runGlobal ..

/-- What a family has to satisfy to be written with its first arguments. -/
def tidyNeeds (f : Needs) : Bool :=
  f.args.all (fixedAt 0) && f.types.zipIdx.all (fun (a,i) => fixedAt i a) && f.types.length == f.args.length && f.name.toList.head? != some '?'
def mapClosed? (d : Kernel) (w : OneContext.Whole d.module.items) : Sure ((mapOf d).Closed) := do
  let ⟨all⟩ ← every (P := fun p : String × Needs => tidyNeeds p.2 = true) d.needs.toList fun _ _ => sure _
  let ⟨alike⟩ ← every (P := fun p : String × Needs => ∀ q ∈ d.needs.toList, p.2.name = q.2.name → p.2.args.length = q.2.args.length) d.needs.toList fun _ _ => sure _
  some ⟨by
    have at_ : ∀ k, (∃ f, (k,f) ∈ d.needs.toList ∧ (mapOf d).fam k = f) ∨ (mapOf d).fam k = {name := "?" ++ k} := by
      intro k
      simp only [mapOf]
      split
      · rename_i f h; exact .inl ⟨f,Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr h,rfl⟩
      · exact .inr rfl
    have tidy : ∀ {k f}, (k,f) ∈ d.needs.toList → (∀ a ∈ f.args, fixedAt 0 a = true) ∧ (∀ i a, f.types[i]? = some a → fixedAt i a = true) ∧ f.types.length = f.args.length ∧ f.name.toList.head? ≠ some '?' := by
      intro k f m
      have := all _ m
      simp only [tidyNeeds,Bool.and_eq_true,List.all_eq_true,beq_iff_eq,bne_iff_ne] at this
      exact ⟨this.1.1.1,fun i a h => this.1.1.2 (a,i) (List.mem_zipIdx_iff_getElem?.mpr h),this.1.2,this.2⟩
    have mark : ∀ k : String, ("?" ++ k).toList.head? = some '?' := fun k => by simp [String.toList_append]
    refine ⟨mapGlob w,fun k => ?_,fun k => ?_,fun k => ?_,fun k k' e => ?_⟩
    · rcases at_ k with ⟨f,m,e⟩ | e <;> rw [e]
      · exact fun a i => fixedRun ((tidy m).1 a i)
      · exact fun _ h => by cases h
    · rcases at_ k with ⟨f,m,e⟩ | e <;> rw [e]
      · exact ⟨Nat.le_of_eq (tidy m).2.2.1,(tidy m).2.1⟩
      · exact ⟨Nat.le_refl _,fun _ _ h => by simp at h⟩
    · rcases at_ k with ⟨f,m,e⟩ | e <;> rw [e]
      · exact (tidy m).2.2.1
    · rcases at_ k with ⟨f,m,h⟩ | h <;> rcases at_ k' with ⟨f',m',h'⟩ | h' <;> rw [h,h'] at e ⊢
      · exact alike _ m _ m' e
      · exact ((tidy m).2.2.2 (by rw [e]; exact mark _)).elim
      · exact ((tidy m').2.2.2 (by rw [← e]; exact mark _)).elim⟩

/-- Equal once computed, up to the annotations. -/
def even? (a b : Expr) : Sure (Ev a b) :=
  if h : (a == b) = true then some ⟨by rw [eq_of_beq h]; exact .refl _⟩ else
  match p : computeAt limit a,q : computeAt limit b with
  | .ok x,.ok y => if h : (erase x == erase y) = true then some ⟨(Even.of (eraseJoin (Compute.correct p).1.join)).trans (by
      have := Even.of (eraseJoin (Compute.correct q).1.join)
      rw [← eq_of_beq h] at this; exact this.symm)⟩ else none
  | _,_ => none

/-- The entry `k`, at a type that is equal to its own. -/
def member? (d : Kernel) (w : OneContext.Whole d.module.items) (k : String) (a : Expr) : Sure (El d.fams.sig.fams ((mapOf d).glob k) a) :=
  match e : d.level.get? k with
  | none => none
  | some l =>
    match c : d.module.known.cells[d.module.items.length-1-l]? with
    | none => none
    | some x => do
      let ⟨v⟩ ← even? (x.at_ d.module.known.depth).2 a
      some ⟨by
        have lt := (List.getElem?_eq_some_iff.mp c).1
        have : (mapOf d).glob k = d.module.scope.sub (d.module.items.length-1-l) := by simp only [mapOf,e]; rw [ite_eq_left lt]
        rw [this]
        exact (El.of (d.log.tabled.table.1) d.log.tabled.table.2.closed (cellTyped w c).2).conv v⟩

/-- A closed term without a `(λ x. e) t`, checked by the kernel. -/
def typed? (d : Kernel) (t a : Expr) : Sure (El d.fams.sig.fams t a) :=
  have T := d.log.tabled.table
  match OneContext.termR T.2.ready (OneContext.Known.empty (D := d.fams)) t a with
  | .isFalse _ => none
  | .isTrue h => do
    let ⟨x⟩ ← same? (({} : OneContext.Scope).at_ t) t
    let ⟨y⟩ ← same? (({} : OneContext.Scope).at_ a) a
    some ⟨by
      obtain ⟨_,h⟩ := h.2.2
      have := h.typed
      rw [x,y] at this
      exact El.of T.1 T.2.closed this⟩
def vals? (d : Kernel) : (seen : List Expr) → (bs : Ctx) → (xs : List Expr) → Sure (Vals d.fams.sig.fams seen bs xs)
  | _,[],[] => some ⟨trivial⟩
  | seen,b::bs,x::xs => do
    let ⟨h⟩ ← typed? d x (UK2.subst seen b.ty)
    let ⟨k⟩ ← vals? d (x::seen) bs xs
    some ⟨⟨h,k⟩⟩
  | _,_::_,[] | _,[],_::_ => none

def right? (d : Kernel) (w : OneContext.Whole d.module.items) (v : View) (b : v.bodies = fun _ => none) (fs : Fams) : Sure (Right (mapOf d) d.fams.sig v fs) := do
  let θ := mapOf d
  let ⟨defs⟩ ← every (P := fun p : String × Expr => Ev (θ.glob p.1) (θ.act p.2)) v.w.defs fun _ _ => even? _ _
  let ⟨closed⟩ ← mapClosed? d w
  let ⟨tables⟩ ← every (P := fun p : String × Bool × Family => ∃ g, Stands θ d.fams.sig v p.1 p.2.2 g) fs fun p _ =>
    match e : d.fams.sig.find (θ.fam p.1).name with
    | none => none
    | some g => do
      let ⟨x⟩ ← same? (θ.fam p.1).args.length g.params
      let ⟨u⟩ ← vals? d [] ((g.shape.indices.take g.params).map Binder.index) (θ.fam p.1).args
      let ⟨y⟩ ← same? (rowsAt θ p.1 g) (rowsOf θ p.1 p.2.2)
      let ⟨z⟩ ← same? (indicesAt g (θ.fam p.1).args) ((p.2.2.indices.map Binder.index).map θ.binder)
      some ⟨⟨g,e,⟨x,u,closed.args _⟩,fun _ => y,z⟩⟩
  let ⟨insts⟩ ← every (P := fun i : Inst => ∀ b f, fs.lookup i.family = some (b,f) →
      Vals d.fams.sig.fams [] ((f.indices.take i.sort.length).map fun a => θ.binder (.index a)) (i.sort.map θ.act)) v.w.insts fun i _ =>
    match fs.lookup i.family with
    | none => some ⟨fun _ _ h => by cases h⟩
    | some (_,f) => do
      let ⟨h⟩ ← vals? d [] ((f.indices.take i.sort.length).map fun a => θ.binder (.index a)) (i.sort.map θ.act)
      some ⟨fun _ _ e => by cases e; exact h⟩
  let ⟨fns⟩ ← every (P := fun p : String × FnEntry => ∀ f, p.2.state = .done f → El d.fams.sig.fams (θ.glob f.key) (θ.act f.ty)) v.w.fns fun p _ =>
    match p.2.state with
    | .done f => do let ⟨h⟩ ← member? d w f.key (θ.act f.ty); some ⟨fun _ e => by cases e; exact h⟩
    | .pending | .busy => some ⟨fun _ e => by cases e⟩
  some ⟨{
    names := ⟨closed,fun k i t h => by rw [b] at h; cases h⟩
    defs := fun k t h => by unfold Agree; rw [SigMap.act]; exact defs _ (lookupMem h)
    tables := fun k b f h => tables _ (lookupMem h)
    insts := insts
    fns := fun k e f m h => fns _ m f h}⟩

/-! ### Where a comparison starts -/

/-- A constructor is told by its family and its number, as the tables say. -/
def marksOf (θ : SigMap) (w : World) : Marks where
  ctor := fun k j x => ∃ i ∈ w.insts, (θ.fam i.family).name = k ∧ (x,j) ∈ i.ctors
  eq := fun k => ∃ p ∈ w.env.families, isEq p.1 = true ∧ (θ.fam p.1).name = k

def marked? (θ : SigMap) (v : View) (fs : Fams) (e : fs = v.w.env.families) : Sure (Marked (marksOf θ v.w) θ v fs) := do
  let ⟨same⟩ ← every (P := fun i : Inst => ∀ h ∈ v.w.insts, (θ.fam h.family).name = (θ.fam i.family).name → ∀ p ∈ i.ctors, ∀ q ∈ h.ctors, q.2 = p.2 → q.1 = p.1) v.w.insts fun _ _ => sure _
  let ⟨once⟩ ← every (P := fun i : Inst => ∀ p ∈ i.ctors, ∀ q ∈ i.ctors, p.1 = q.1 → p.2 = q.2) v.w.insts fun _ _ => sure _
  let ⟨data⟩ ← every (P := fun i : Inst => ∀ p ∈ v.w.env.families, isEq p.1 = true → (θ.fam p.1).name ≠ (θ.fam i.family).name) v.w.insts fun _ _ => sure _
  let ⟨known⟩ ← every (P := fun i : Inst => (fs.lookup i.family).isSome = true) v.w.insts fun _ _ => sure _
  some ⟨{
    names := fun i m _ _ h => ⟨i,m,rfl,h⟩
    same := fun i m _ _ _ a ⟨h,n,f,b⟩ => same i m h n f _ a _ b rfl
    once := fun i m _ _ _ a b => once i m _ a _ b rfl
    eq := fun k p q h => ⟨(k,p),e ▸ lookupMem h,q,rfl⟩
    data := fun i m ⟨p,n,q,h⟩ => data i m p n q h
    known := fun i m => Option.isSome_iff_exists.mp (known i m)}⟩

/-- Nothing is known yet, and there are no unknown values. -/
def startOf (w : World) : Case := {env := w.env.toEnv}
/-- How a module reads a declaration. -/
def viewOf (all : List Module) (w : World) (m : Module) (tps : List (String × TRef)) (law : Bool) : View :=
  {w, all, mods := visible all m, tps, law}
/-- The ways in which the modules read. -/
def Views (all : List Module) (w : World) (m : String) (v : View) : Prop := ∃ mod ∈ all, mod.name = m ∧ ∃ tps law, v = viewOf all w mod tps law

/-- What does not depend on the module that reads. -/
structure Base (d : Kernel) (w : World) (v : View) : Prop where
  known : Known v w.env.families
  right : Right (mapOf d) d.fams.sig v w.env.families
  marked : Marked (marksOf (mapOf d) w) (mapOf d) v w.env.families
theorem Base.view {w : World} {all mod tps law all' mod' tps' law'} (B : Base d w (viewOf all w mod tps law)) : Base d w (viewOf all' w mod' tps' law') := by
  obtain ⟨⟨a,b,c,e,f,g,h,i,j⟩,⟨l,m,n,o,p⟩,⟨q,r,s,t,u,x⟩⟩ := B
  exact ⟨⟨a,b,c,e,f,g,h,i,j⟩,⟨l,m,fun k b f h => have ⟨g,S⟩ := n k b f h; ⟨g,S.found,S.first,S.rows,S.indices⟩,o,p⟩,⟨q,r,s,t,u,x⟩⟩

structure Globals (w : World) : Prop where
  plain : ∀ g ∈ w.env.globals, plainB g.name = true ∧ ¬ g.source = .external
def globals? (w : World) : Sure (Globals w) := do
  let ⟨h⟩ ← every (P := fun g : UK2.Entry => plainB g.name = true ∧ ¬ g.source = .external) w.env.globals fun g _ => do
    let ⟨a⟩ ← sure (plainB g.name = true)
    if e : (g.source matches .external) = true then none else some ⟨a,fun h => by rw [h] at e; exact e rfl⟩
  some ⟨⟨h⟩⟩

theorem Base.here {w : World} {v : View} (B : Base d w v) (G : Globals w) (none_ : v.vars = []) : Here d.fams.sig (marksOf (mapOf d) w) Plain (mapOf d) v (startOf w) := by
  refine ⟨⟨B.known,fun _ h => h,fun n h => (h.1 n rfl).elim,fun n h => (h.2 n rfl).elim,fun g m => ?_,fun _ h => (by cases h),fun g m e => ((G.plain g m).2 e).elim,fun _ h => by rw [none_] at h; cases h⟩,
    ⟨B.right,fun _ h => (by cases h),fun g m e => ((G.plain g m).2 e).elim,fun _ h => by rw [none_] at h; cases h⟩,B.marked⟩
  have := plainOf (G.plain g m).1
  exact ⟨fun n e => (this.1 n e).elim,fun n e => (this.2 n e).elim⟩

/-! ### Types of proofs -/

/-- After `n` arguments, the type is an equation, as it is written. -/
def proofB (eqs : List String) : Nat → Expr → Bool
  | 0,.fam k _ => eqs.contains k
  | n+1,.pi _ _ _ t => proofB eqs n t
  | _,_ => false
theorem proofSub {eqs} (f : Nat → Nat → Expr) : ∀ {n t c}, proofB eqs n t = true → proofB eqs n (UK2.mapVars f c t) = true
  | 0,.fam .. ,_,h => by simpa [proofB,UK2.mapVars] using h
  | n+1,.pi .. ,_,h => by simp only [proofB,UK2.mapVars] at h ⊢; exact proofSub f h
theorem endsOf {s : Sig} {M : Marks} {eqs} (e : ∀ k ∈ eqs, M.eq k) : ∀ {n t}, proofB eqs n t = true → Ends s M n t
  | 0,.fam k _,h => .eq (.refl _) (e k (by simpa [proofB] using h))
  | n+1,.pi k m a t,h => ⟨k,m,a,t,.refl _,fun u _ _ => endsOf e (proofSub _ h)⟩

/-! ### Every function -/

/-- The sources as the theorem reads them. The body of a law that no function
takes a value from was not compared. The proof of an equation is `refl` here,
and any other such law has no body. -/
def sources (all : List Module) (w : World) (θ : SigMap) (eqs : List String) : List Module := all.map fun m => {m with items := m.items.map fun
  | .fn d =>
    let base := m.name ++ "." ++ d.name
    let made := w.fns.filterMap fun (k,(e : FnEntry)) => if k == base || k.startsWith (base ++ "[") then (match e.state with | .done f => some f | _ => none) else none
    if !d.law || made.all fun f => (w.defs.lookup f.key).isSome then .fn d else
    if made.all fun f => proofB eqs d.params.length (θ.act f.ty) then .fn {d with body := d.body.map fun _ => .name d.pos "refl" []} else .fn {d with body := none}
  | i => i}

/-- What `Program` asks of a function `f` whose body is `b`. -/
def Told (d : Kernel) (all : List Module) (w : World) (f : FnInfo) (m' : String) (g : FnDecl) (b : Syn) : Prop :=
  (∃ p, b = .name p "refl" [] ∧ "refl" ∉ g.params.map nameOf ∧ Ends d.fams.sig (marksOf (mapOf d) w) g.params.length ((mapOf d).act f.ty)) ∨
  IsTy d.fams.sig (One (mapOf d)) Plain f.ty ∧ ∃ p name u own whole r, Views all w m' own ∧ Here d.fams.sig (marksOf (mapOf d) w) Plain (mapOf d) u (startOf w) ∧ In Plain 0 whole ∧
    Agree (mapOf d) (.global f.key) whole ∧ enter p name own b (g.params.map nameOf) f.ty whole [] u (startOf w) = .ok r ∧
    ∀ vars a t e y, everywhere 64 (sameBody p name b a t) {own with vars} e = .ok y → Rests d.fams.sig {own with vars} b a

def eqsOf (d : Kernel) (w : World) : List String := (w.env.families.filter fun p => isEq p.1).map fun p => ((mapOf d).fam p.1).name
theorem eqsMark {d : Kernel} {w} : ∀ k ∈ eqsOf d w, (marksOf (mapOf d) w).eq k := fun k h => by
  obtain ⟨p,h,e⟩ := List.mem_map.mp h
  obtain ⟨a,b⟩ := List.mem_filter.mp h
  exact ⟨p,a,b,e⟩

def told? (d : Kernel) (all : List Module) (w : World) (B : ∀ mod tps law, Base d w (viewOf all w mod tps law)) (G : Globals w)
    (key : String) (e : FnEntry) (mem : (key,e) ∈ w.fns) (f : FnInfo) (st : e.state = .done f) (m' : String) (g : FnDecl) (b : Syn) : Sure (Told d all w f m' g b) :=
  let compare : Sure (Told d all w f m' g b) :=
    if no : noFn b = true then
      match q : all.find? (·.name == m') with
      | none => none
      | some mod =>
        let own := viewOf all w mod e.tps g.law
        match l : w.defs.lookup f.key with
        | none => none
        | some whole => match r : enter g.pos g.name own b (g.params.map nameOf) f.ty whole [] own (startOf w) with
          | .error _ => none
          | .ok y => some ⟨.inr (by
              have B := B mod e.tps g.law
              refine ⟨⟨(B.known.fns _ _ _ mem st).2,fun θ h => by cases h; exact (B.right.fns _ _ _ mem st).ty⟩,g.pos,g.name,own,own,whole,y,
                ⟨mod,List.mem_of_find?_eq_some q,eq_of_beq (List.find?_some (p := fun n : Module => n.name == m') q),_,_,rfl⟩,B.here G rfl,(B.known.defs _ _ l).2,B.right.defs _ _ l,r,fun _ _ _ _ _ _ => Calm.rests no _ _⟩)⟩
    else none
  match z : b with
  | .name p x ts =>
    if h : (x = "refl" ∧ ts.isEmpty = true) ∧ "refl" ∉ g.params.map nameOf ∧ proofB (eqsOf d w) g.params.length ((mapOf d).act f.ty) = true then
      some ⟨.inl ⟨p,by rw [h.1.1,List.isEmpty_iff.mp h.1.2],h.2.1,endsOf eqsMark h.2.2⟩⟩
    else z ▸ compare
  | _ => z ▸ compare

theorem ownerMem {v : View} {x m d} (h : ownerOf v x = some (m,d)) : ∃ mod ∈ v.all, .fn d ∈ mod.items ∧ d.name = x := by
  unfold ownerOf at h
  obtain ⟨k,_,h⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨mod,q,h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · rename_i i; cases h
    have := List.find?_some i
    refine ⟨mod,List.mem_of_find?_eq_some q,List.mem_of_find?_eq_some i,?_⟩
    simp only [Bool.and_eq_true] at this
    exact eq_of_beq this.2
  · cases h
def fnNames (all : List Module) : List String := (all.flatMap fun m => m.items.filterMap fun | .fn d => some d.name | _ => none).eraseDups
theorem fnNamed {all : List Module} {mod d} (h : mod ∈ all) (i : .fn d ∈ mod.items) : d.name ∈ fnNames all :=
  List.mem_eraseDups.mpr (List.mem_flatMap.mpr ⟨mod,h,List.mem_filterMap.mpr ⟨_,i,rfl⟩⟩)

/-- Whether the name `x` can mean the function `key`. -/
def named (v : View) (x key : String) : Bool := match ownerOf v x with
  | some (m,d) => if d.tparams.isEmpty then key == baseOf v x m d else key.startsWith (baseOf v x m d ++ "[")
  | none => false

/-- **The premises of `Program.right`, decided.** There is no answer for a program
with a `fn(...)` in a body that the theorem reads. -/
def certify (all : List Module) (built : World) (srcs : World → List Module) : Sure (∃ (w : World) (d : Kernel), w = {built with defs := running built} ∧ d = built.env.kernel ∧
    Declared d.fams.sig ∧ d.fams.sig.holes = [] ∧ Program d.fams.sig (marksOf (mapOf d) w) (srcs w) (mapOf d) (startOf w) (Views all w)) := do
  let w := {built with defs := running built}
  let d := built.env.kernel
  let v := viewOf all w default [] false
  let ⟨whole⟩ ← sure (d.module.items.all (·.body.isSome) = true)
  have whole : OneContext.Whole d.module.items := List.all_eq_true.mp whole
  let ⟨a⟩ ← known? v rfl w.env.families rfl
  let ⟨b⟩ ← right? d whole v rfl w.env.families
  let ⟨c⟩ ← marked? (mapOf d) v w.env.families rfl
  let ⟨G⟩ ← globals? w
  have B : ∀ mod tps law, Base d w (viewOf all w mod tps law) := fun _ _ _ => Base.view (all := all) (mod := default) (tps := []) (law := false) ⟨a,b,c⟩
  let ⟨names⟩ ← every (P := fun x => (x == "refl") = false ∧ isUpper x = false) (fnNames all) fun _ _ => sure _
  let ⟨told⟩ ← every (P := fun mod => ∀ x ∈ fnNames all, ∀ p ∈ w.fns, ∀ f, p.2.state = .done f → named (viewOf all w mod [] false) x p.1 = true →
      ∀ m' g b, Meaning.body (srcs w) mod.name x = some (m',g) → g.body = some b → Told d all w f m' g b) all fun mod _ =>
    every _ fun x _ => every _ fun (key,e) mem => if n : named (viewOf all w mod [] false) x key = true then match st : e.state with
      | .pending | .busy => some ⟨fun _ h => by cases h⟩
      | .done f => match q : Meaning.body (srcs w) mod.name x with
        | none => some ⟨fun _ _ _ _ _ _ h => by cases h⟩
        | some (m',g) => match r : g.body with
          | none => some ⟨fun _ _ _ _ _ _ h k => by cases h; rw [r] at k; cases k⟩
          | some b => do
            let ⟨t⟩ ← told? d all w B G key e mem f st m' g b
            some ⟨fun _ h _ _ _ _ k l => by cases h; cases k; rw [r] at l; cases l; exact t⟩
      else some ⟨fun _ _ h => (n h).elim⟩
  some ⟨⟨w,d,rfl,rfl,d.log.tabled.table.1,d.log.tabled.table.2.closed,{
    still := rfl
    here := fun ⟨mod,_,_,tps,law,e⟩ => by subst e; exact ⟨rfl,(B mod tps law).here G rfl⟩
    names := fun ⟨mod,_,_,tps,law,e⟩ ⟨_,_,_,_,o,_⟩ => by
      subst e
      obtain ⟨n,h,i,rfl⟩ := ownerMem o
      exact names _ (fnNamed h i)
    told := fun ⟨mod,h,n,tps,law,e⟩ nm hb db => by
      subst e; subst n
      have nm' : Names (viewOf all w mod [] false) _ _ := nm
      obtain ⟨_,_,key,e,o,mem,st,k⟩ := nm'
      obtain ⟨n,h',i,r⟩ := ownerMem o
      refine told mod h _ (r ▸ fnNamed h' i) (key,e) mem _ st ?_ _ _ _ hb db
      unfold named
      rw [o]
      dsimp only
      split at k <;> rename_i z
      · rw [ite_eq_left z]; exact beq_iff_eq.mpr k
      · rw [ite_eq_right z]; exact k}⟩⟩

/-! ### One function of a program -/

/-- What `certify` says of the program. -/
abbrev Certified (all : List Module) (built : World) (srcs : World → List Module) (d : Kernel) (w : World) : Prop :=
  Program d.fams.sig (marksOf (mapOf d) w) (srcs w) (mapOf d) (startOf w) (Views all w)

/-- The function that `x` means in the module `m`. -/
def meant? (all : List Module) (w : World) (m x : String) : Option {f : FnInfo // ∃ v, Views all w m v ∧ Names v x f} :=
  match q : all.find? (·.name == m) with
  | none => none
  | some mod =>
    let v := viewOf all w mod [] false
    match o : ownerOf v x with
    | none => none
    | some (m',d) => match h : w.fns.find? fun p => p.1 == baseOf v x m' d with
      | none => none
      | some (key,e) => match st : e.state with
        | .done f => if t : d.tparams.isEmpty = true then
            some ⟨f,v,⟨mod,List.mem_of_find?_eq_some q,eq_of_beq (List.find?_some (p := fun n : Module => n.name == m) q),_,_,rfl⟩,
              m',d,key,e,o,List.mem_of_find?_eq_some h,st,by rw [ite_eq_left t]; exact eq_of_beq (List.find?_some (p := fun p : String × FnEntry => p.1 == baseOf v x m' d) h)⟩
          else none
        | _ => none

/-- The value that the source gives to `x`, with a proof that the kernel's term
of `x` stands for it, whatever a function in it is applied to. -/
def answer? (all : List Module) (built : World) (srcs : World → List Module) (n : Nat) (m x : String) :
    Option {a : Meaning.Val // ∃ (w : World) (f : FnInfo), w = {built with defs := running built} ∧
      ∀ K, At built.env.kernel.fams.sig (marksOf (mapOf built.env.kernel) w) (srcs w) K a ((mapOf built.env.kernel).glob f.key) ((mapOf built.env.kernel).act f.ty)} := do
  let w := {built with defs := running built}
  let ⟨h⟩ ← certify all built srcs
  let ⟨f,nm⟩ ← meant? all w m x
  match ev : evalAt (srcs w) n m [] (.name ⟨"",0,0⟩ x []) with
  | none => none
  | some a => some ⟨a,w,f,rfl,by
      obtain ⟨_,_,rfl,rfl,D,full,P⟩ := h
      obtain ⟨v,vw,nm⟩ := nm
      intro K
      have := P.right D full vw nm ev K
      rwa [SigMap.act] at this⟩

def isRefl : Syn → Bool | .name _ "refl" [] => true | _ => false
/-- For `x` without parameters: its kernel term is what was read of its body. -/
def compared? (all : List Module) (built : World) (srcs : World → List Module) (m x : String) :
    Sure (∃ (w : World) (f : FnInfo) (b : Syn) (own : View) (whole : Expr) (e : Case) (r : Expr) (θ' : SigMap), w = {built with defs := running built} ∧
      Agree (mapOf built.env.kernel) (.global f.key) whole ∧ (∃ d, check deep b f.ty own e = .ok (r,d)) ∧ Ext Plain (mapOf built.env.kernel) θ' ∧
      Meets built.env.kernel.fams.sig ((mapOf built.env.kernel).act f.ty) ((mapOf built.env.kernel).act whole) (θ'.act r)) := do
  let w := {built with defs := running built}
  let ⟨h⟩ ← certify all built srcs
  let ⟨f,nm⟩ ← meant? all w m x
  match hb : Meaning.body (srcs w) m x with
  | none => none
  | some (m',g) => match db : g.body with
    | none => none
    | some b =>
      if no : g.params.isEmpty = true ∧ isRefl b = false then some ⟨by
        obtain ⟨_,_,rfl,rfl,D,full,P⟩ := h
        obtain ⟨v,vw,nm⟩ := nm
        obtain ⟨own,whole,e,r,d,_,θ',_,ag,q,_,x,_,k⟩ := P.compared D full vw nm hb db (List.isEmpty_iff.mp no.1) fun p e => by rw [e] at no; cases no.2
        exact ⟨_,f,b,own,whole,e,r,θ',rfl,ag,⟨d,q⟩,x,k⟩⟩
      else none

/-! ### Functions that always have a value -/

/-- What `Program.total` says of `x`, a function with `n` parameters: at all
arguments there is a value, and it is the value of the kernel's term. -/
def Total (s : Sig) (M : Marks) (all : List Module) (θ : SigMap) (m x : String) (f : FnInfo) (n : Nat) : Prop :=
  ∀ {ws us}, Suits s M all ws us (θ.act f.ty) → ws.length = n → ∀ p, ∃ N h o, evalAt all N m [] (.name p x []) = some h ∧ Meaning.applyAt all N h ws = some o ∧
    ∀ K, ∃ T, At s M all K o (us.foldl .app (θ.act (.global f.key))) T

/-- `Total`, from its premises, and the kernel's term when it is an argument. -/
def ofPlan? {s M all θ c} {views : String → View → Prop} (plan : Structural.Plan) (D : Declared s) (full : s.holes = []) (P : Program s M all θ c views)
    (S : Structural.structured all plan = true) (m x : String) (f : FnInfo) (nm : ∃ v, views m v ∧ Names v x f) :
    Option {n : Nat // Total s M all θ m x f n ∧ (n = 0 → ∃ w, Shut (θ.act (.global f.key)) ∧ El s.fams (θ.act (.global f.key)) (θ.act f.ty) ∧
      ∀ K, At s M all K w (θ.act (.global f.key)) (θ.act f.ty))} :=
  match hb : Meaning.body all m x with
  | none => none
  | some (m',g) => match db : g.body, hp : plan m' g.name with
    | some _,some (_,_) => some ⟨g.params.length,
        nm.elim fun _ ⟨vw,nm⟩ => ⟨fun k len p => P.total D full S vw nm hb db hp k len p,fun e => P.argument D full S vw nm hb db hp (List.length_eq_zero_iff.mp e)⟩⟩
    | _,_ => none

/-- **The premises of `Program.total`, decided.** -/
def total? (all : List Module) (built : World) (srcs : World → List Module) (m x : String) :
    Option {r : FnInfo × Nat // ∃ (w : World) (d : Kernel), w = {built with defs := running built} ∧ d = built.env.kernel ∧
      Total d.fams.sig (marksOf (mapOf d) w) (srcs w) (mapOf d) m x r.1 r.2} := do
  let w := {built with defs := running built}
  let ⟨h⟩ ← certify all built srcs
  have h : Declared _ ∧ _ ∧ Certified all built srcs built.env.kernel w := by obtain ⟨_,_,rfl,rfl,h⟩ := h; exact h
  let plan := Structural.findPlan (srcs w)
  let ⟨S⟩ ← sure (Structural.structured (srcs w) plan = true)
  let ⟨f,nm⟩ ← meant? all w m x
  let ⟨n,t⟩ ← ofPlan? plan h.1 h.2.1 h.2.2 S m x f nm
  some ⟨(f,n),w,_,rfl,rfl,t.1⟩

/-- The functions `ys`, without parameters, as arguments for a function of type `A`. -/
def suits? {s M all} (arg : String → Option {u : Expr × Expr // ∃ w, Shut u.1 ∧ El s.fams u.1 u.2 ∧ ∀ K, At s M all K w u.1 u.2}) :
    (ys : List String) → (A : Expr) → Sure (∃ ws us, ws.length = ys.length ∧ Suits s M all ws us A)
  | [],_ => some ⟨[],[],rfl,.nil⟩
  | y::ys,.pi _ _ X C => do
    let ⟨(u,Y),a⟩ ← arg y
    let ⟨e⟩ ← even? X Y
    let ⟨r⟩ ← suits? arg ys (UK2.subst [u] C)
    some ⟨by
      obtain ⟨w,sh,j,J⟩ := a
      obtain ⟨ws,us,len,k⟩ := r
      exact ⟨w::ws,u::us,by simp [len],.cons (.refl _) sh (j.conv e.symm) (fun K => (J K).conv (.refl _) e) k⟩⟩
  | _,_ => none

/-- `x` at the values of `ys`: every premise is met here, `Suits` too. -/
def applied? (all : List Module) (built : World) (srcs : World → List Module) (m x : String) (ys : List String) :
    Sure (∃ (w : World) (f : FnInfo) (us : List Expr) (N : Nat) (h o : Meaning.Val) (ws : List Meaning.Val), w = {built with defs := running built} ∧ ws.length = ys.length ∧
      evalAt (srcs w) N m [] (.name ⟨"",0,0⟩ x []) = some h ∧ Meaning.applyAt (srcs w) N h ws = some o ∧
      ∀ K, ∃ T, At built.env.kernel.fams.sig (marksOf (mapOf built.env.kernel) w) (srcs w) K o (us.foldl .app ((mapOf built.env.kernel).act (.global f.key))) T) := do
  let w := {built with defs := running built}
  let ⟨h⟩ ← certify all built srcs
  have h : Declared _ ∧ _ ∧ Certified all built srcs built.env.kernel w := by obtain ⟨_,_,rfl,rfl,h⟩ := h; exact h
  let plan := Structural.findPlan (srcs w)
  let ⟨S⟩ ← sure (Structural.structured (srcs w) plan = true)
  let ⟨f,nm⟩ ← meant? all w m x
  let ⟨n,t⟩ ← ofPlan? plan h.1 h.2.1 h.2.2 S m x f nm
  let ⟨k⟩ ← suits? (fun y => do
    let ⟨g,nm⟩ ← meant? all w m y
    let ⟨n,t⟩ ← ofPlan? plan h.1 h.2.1 h.2.2 S m y g nm
    if e : n = 0 then some ⟨(_,_),t.2 e⟩ else none) ys ((mapOf built.env.kernel).act f.ty)
  let ⟨e⟩ ← sure (ys.length = n)
  some ⟨by
    obtain ⟨ws,us,len,k⟩ := k
    obtain ⟨N,h,o,a,b,c⟩ := t.1 k (len.trans e) ⟨"",0,0⟩
    exact ⟨w,f,us,N,h,o,ws,rfl,len,a,b,c⟩⟩
end Surface.Reread
