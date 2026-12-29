import Yuta.Surface.PlacedEntries
import Yuta.Surface.Runs
import Yuta.Surface.ReadIndex

/-! A successful certificate supplies the declaration and linking
premises of the program argument. The theorem about the meaning of a
body is separate. Candidate lookup is confined to the reader. -/
namespace Surface.Reread
attribute [local csimp] BodyComparison.comparison_eq
open UK2 UK2.Expr UK3
open _root_.Param (Sig Declared Decl Types TypeOf)
open OneContext.Moves (Even El Ty Vals Shut Ev First Front SameTypes indicesFrom indicesAt fieldsAt resultAt)
open OneContext.Many (erase eraseJoin Each)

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

/- Carry one subset proof instead of wrapping the callback at each tail. -/
namespace EachEntry
variable {α : Type} {P : α → Prop} {all : List α}

def go (test : ∀ a ∈ all, Sure (P a)) :
    (xs : List α) → xs ⊆ all → Sure (∀ a ∈ xs, P a)
  | [],_ => some ⟨fun _ h => by cases h⟩
  | a::xs,h => do
    let ⟨p⟩ ← test a (h (.head _))
    let ⟨q⟩ ← go test xs (fun _ i => h (.tail _ i))
    some ⟨fun b i => by cases i with | head => exact p | tail _ j => exact q b j⟩

def direct (xs : List α) (test : ∀ a ∈ xs, Sure (P a)) := go test xs (List.Subset.refl _)

@[csimp] theorem every_eq : @every = @direct := by
  have step {α : Type} {P : α → Prop} {all : List α} (test : ∀ a ∈ all, Sure (P a))
      (xs : List α) (h : xs ⊆ all) : every xs (fun a i => test a (h i)) = go test xs h := by
    induction xs with
    | nil => rfl
    | cons a xs ih =>
      rw [every,go,← ih (fun _ i => h (.tail _ i))]
  funext α P xs test
  exact step test xs (List.Subset.refl _)

end EachEntry

/-! ### Names of declarations -/

def plainB (k : String) : Bool := k.toList.head? != some '$'
theorem plainOf {k} (h : plainB k = true) : Plain k := by
  refine ⟨?_,?_⟩ <;> intro n e <;> subst e <;> simp [plainB,freshName,partName,String.toList_append] at h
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

namespace ScopeTest
open UK2.Shared

abbrev Store := UK2.Shared.Table (β := fun _ : Request => Bool) (fun p => inB p.1 p.2)

private theorem everyField (n xs) : (xs.map (inB n)).all id = insB n xs := by
  induction xs <;> simp [insB, *]

def visit : (fuel n : Nat) → (t : Expr) → StateM Store (Result (inB n t))
  | 0,n,t => pure ⟨inB n t,rfl⟩
  | fuel+1,n,t => cache (f := fun p : Request => inB p.1 p.2) t n (n,t) requestEq (do
    let sub := fun d x => Subtype.val <$> visit fuel d x
    let fields := fun xs : List Expr => (fun ys => List.all ys id) <$> xs.mapM (sub n)
    match t with
    | .pi _ _ a b | .lam _ _ a b | .sigma _ _ a b => return (← sub n a) && (← sub (n+1) b)
    | .app f x => return (← sub n f) && (← sub n x)
    | .pack s x y => return (← sub n s) && ((← sub n x) && (← sub n y))
    | .split x m b => return (← sub n x) && ((← sub (n+1) m) && (← sub (n+2) b))
    | .fam _ xs | .intro _ _ xs => fields xs
    | .elim _ _ m bs x => return (← sub n m) && ((← fields bs) && (← sub n x))
    | _ => return inB n t)
    (by
      change _ = inB n t
      cases t <;> simp only [valBind,valPure,valMap,valList,resultEq] <;> try rfl
      all_goals rw [inB]; simp only [everyField])

def check (n : Nat) (t : Expr) :=
  if large t then (value (visit UK2.limit n t)).val else inB n t

@[csimp] theorem check_eq : @inB = @check := by
  funext n t
  unfold check
  split
  · exact (value (visit UK2.limit n t)).property.symm
  · rfl
end ScopeTest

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

def known? (v : View) (b : ∀ k, v.bodies k = none) (fs : Fams) (e : fs = v.w.env.families) : Sure (Known v fs) := do
  let ⟨defs⟩ ← every (P := fun p : String × Expr => plainB p.1 = true ∧ inB 0 p.2 = true) v.w.defs fun _ _ => sure _
  let ⟨tables⟩ ← every (P := fun p : String × Bool × Family => teleB 0 (p.2.2.indices.map Binder.index) = true ∧
    ∀ r ∈ p.2.2.rows, teleB 0 (r.fields.map (Field.binding p.1)) = true ∧ insB r.fields.length r.result = true) fs fun _ _ => sure _
  let ⟨sorted⟩ ← sure (v.w.sorted = true)
  let ⟨hidden⟩ ← every (P := fun i : Inst => i.opaque_ = true → i.ctors = [] ∧ ∀ j ∈ v.w.insts, j.family = i.family → j.opaque_ = true) v.w.insts fun i _ =>
    if h : i.opaque_ = true then do let ⟨a⟩ ← sure (i.ctors = [] ∧ ∀ j ∈ v.w.insts, j.family = i.family → j.opaque_ = true); some ⟨fun _ => a⟩ else some ⟨fun k => (h k).elim⟩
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
    hidden := hidden
    once := once
    equal := fun k b f h q => equal _ (lookupMem h) q
    insts := fun i m b f h => ⟨insOf (insts i m).1,(insts i m).2 b f h⟩
    fns := fun k e f m h => have ⟨a,b⟩ := fns _ m f h; ⟨plainOf a,inOf _ b⟩}⟩

/-! ### Terms for the names -/

/-- An address refers to an actual substitution, not just to a name. -/
structure Address where
  sub : Sub
  idx : Nat

def Address.term (x : Address) := x.sub x.idx

/-- An address in a closed kernel cell needs no scope traversal. -/
structure Stored extends Address where
  fixed : Option (Shown (∀ σ, UK3.run σ toAddress.term = toAddress.term)) := none
  source : Option {q : Address × List Expr // toAddress.term = UK2.subst q.2 q.1.term} := none

def Stored.term (x : Stored) := x.toAddress.term

private def equalAtIndex (s r : Sub) (i : Nat) : Bool :=
  withPtrEq s r (fun _ => s i == r i) (fun e => by simp [e])

private def stored (d : Kernel) (s : {s : Sub // s = d.module.scope.sub}) (i : Nat) : Stored :=
  if z : d.module.scope.ctx = [] then
    match c : d.module.known.cells[i]? with
    | none => ⟨⟨s.val,i⟩,none,none⟩
    | some x => ⟨⟨s.val,i⟩,some ⟨by
        change ∀ σ, UK3.run σ (s.val i) = s.val i
        rw [s.property,(d.module.known.typed _ _ c).2.1]
        have j := (d.module.known.typed _ _ c).2.2.1
        rw [z] at j
        exact fun σ => _root_.Param.typedFixed j σ (by simp)⟩,none⟩
  else ⟨⟨s.val,i⟩,none,none⟩

private theorem fixedSub {D : Sig} {g t a} (j : Types D g t a)
    {hs : List Expr} (size : hs.length = g.length)
    (fix : ∀ u ∈ hs, OneContext.within 0 u = true) :
    ∀ σ, UK3.run σ (UK2.subst hs t) = UK2.subst hs t := by
  intro σ
  let r : Sub := fun i => if i < g.length then .var i else .univ 0
  have h := _root_.Param.typedFixed j r (by intro i hi; simp [r,hi])
  rw [← runPlug,← h,runRun (plug hs) r,runRun]
  have eq : UK3.run σ ∘ (UK3.run (plug hs) ∘ r) = UK3.run (plug hs) ∘ r := by
    funext i
    by_cases e : i < g.length
    · have l : i < hs.length := size.symm ▸ e
      simp only [Function.comp_apply,r,ite_eq_left e,runVar,plug,List.getElem?_eq_getElem l,Option.getD_some]
      exact (runWithin _ (s := σ) (r := Expr.var) (fix _ (List.getElem_mem l))
        (fun j h => (Nat.not_lt_zero j h).elim)).trans (runIdentity _)
    · simp [r,e]
  rw [eq]

private def openedEntry (d : Kernel) (hs : List Expr) (i : Nat) : Stored :=
  let s := d.module.scope.sub
  let source : Address := ⟨s,i⟩
  let image : Address := ⟨fun j => UK2.subst hs (s j),i⟩
  let fixed : Option (Shown (∀ σ, UK3.run σ image.term = image.term)) := do
    let ⟨size⟩ ← same? hs.length d.module.scope.ctx.length
    let ⟨scope⟩ ← sure (∀ u ∈ hs, OneContext.within 0 u = true)
    match c : d.module.known.cells[i]? with
    | none => none
    | some x =>
      have h := (d.module.known.typed _ _ c).2
      return ⟨by
        change ∀ σ, UK3.run σ (UK2.subst hs (d.module.scope.sub i)) = _
        have j := h.2.1
        rw [← h.1] at j
        exact fixedSub j size scope⟩
  ⟨image,fixed,some ⟨(source,hs),rfl⟩⟩

/-- What some names are in the kernel. -/
structure Terms where
  fams : Std.HashMap String Needs := {}
  globs : Std.HashMap String Stored := {}
def Terms.map (t : Terms) (other : String → String) : SigMap :=
  ⟨fun k => match t.fams.get? k with | some f => f | none => {name := other k},fun k => match t.globs.get? k with | some x => x.term | none => .global k⟩

theorem Terms.famAt (t : Terms) (o k) : (∃ f, (k,f) ∈ t.fams.toList ∧ (t.map o).fam k = f) ∨ (t.map o).fam k = {name := o k} := by
  simp only [Terms.map]
  split
  · rename_i f h; exact .inl ⟨f,Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr h,rfl⟩
  · exact .inr rfl
theorem Terms.globAt (t : Terms) (o k) : (∃ x, (k,x) ∈ t.globs.toList ∧ (t.map o).glob k = x.term) ∨ (t.map o).glob k = .global k := by
  simp only [Terms.map]
  split
  · rename_i f h; exact .inl ⟨f,Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr h,rfl⟩
  · exact .inr rfl

def Terms.steady? (t : Terms) (o) : Sure ((t.map o).Steady) := do
  let ⟨fams⟩ ← every (P := fun p : String × Needs => (∀ a ∈ p.2.args, fixedAt 0 a = true) ∧ (∀ q ∈ p.2.types.zipIdx, fixedAt q.2 q.1 = true) ∧ p.2.types.length = p.2.args.length) t.fams.toList fun _ _ => sure _
  -- Only the support is needed, not a freshly renamed copy of each body.
  let ⟨globs⟩ ← every (P := fun p : String × Stored => ∀ σ, UK3.run σ p.2.term = p.2.term)
    t.globs.toList fun p _ => do
      if let some proved := p.2.fixed then return proved
      let ⟨scope⟩ ← sure (OneContext.within 0 p.2.term = true)
      some ⟨fun σ => (runWithin p.2.term (s := σ) (r := Expr.var) scope
        (fun i h => (Nat.not_lt_zero i h).elim)).trans (runIdentity _)⟩
  some ⟨by
    refine ⟨fun k s => ?_,fun k => ?_,fun k => ?_,fun k => ?_⟩
    · rcases t.globAt o k with ⟨f,m,e⟩ | e <;> rw [e]
      · exact globs _ m s
      · exact runGlobal ..
    · rcases t.famAt o k with ⟨f,m,e⟩ | e <;> rw [e]
      · exact fun a i => fixedRun ((fams _ m).1 a i)
      · exact fun _ h => by cases h
    · rcases t.famAt o k with ⟨f,m,e⟩ | e <;> rw [e]
      · exact ⟨Nat.le_of_eq (fams _ m).2.2,fun i a h => (fams _ m).2.1 (a,i) (List.mem_zipIdx_iff_getElem?.mpr h)⟩
      · exact ⟨Nat.le_refl _,fun _ _ h => by simp at h⟩
    · rcases t.famAt o k with ⟨f,m,e⟩ | e <;> rw [e]
      · exact (fams _ m).2.2⟩

/-! ### Equal terms -/

-- The same cell often supplies both sides. The optimization is justified
-- by reflexivity, with structural comparison for separately allocated terms.
private def equalCell (a b : Expr) : Bool :=
  withPtrEq a b (fun _ => a == b) (fun e => by simp [e])

def level? (a b : Expr) : Sure (Level a b) :=
  if h : equalCell a b = true then
    some ⟨by rw [eq_of_beq (show (a == b) = true from h)]; exact .refl _⟩ else
  match p : computeAt limit a,q : computeAt limit b with
  | .ok x,.ok y => if h : (erase x == erase y) = true then some ⟨x,y,(Compute.correct p).1,(Compute.correct q).1,eq_of_beq h⟩ else none
  | _,_ => none
theorem idSteady : (({} : SigMap)).Steady := ⟨fun _ _ => runGlobal ..,fun _ _ h => (by cases h),fun _ => ⟨Nat.le_refl _,fun _ _ h => (by simp at h)⟩,fun _ => rfl⟩
def levels? : (xs ys : List Expr) → Sure (Each Level xs ys)
  | [],[] => some ⟨.nil⟩
  | x::xs,y::ys => do let ⟨a⟩ ← level? x y; let ⟨b⟩ ← levels? xs ys; some ⟨.cons a b⟩
  | _::_,[] | [],_::_ => none
def rows? : (xs ys : List (Ctx × List Expr)) → Sure (RowsBy Level xs ys)
  | [],[] => some ⟨rfl,fun _ _ _ h => by simp at h⟩
  | x::xs,y::ys => do
    let ⟨a⟩ ← levels? (x.1.map Binder.ty) (y.1.map Binder.ty)
    let ⟨b⟩ ← levels? x.2 y.2
    let ⟨c⟩ ← rows? xs ys
    some ⟨by simp [c.1],fun j u w h k => by
      cases j with
      | zero => cases h; cases k; exact ⟨a,b⟩
      | succ j => exact c.2 j u w h k⟩
  | _::_,[] | [],_::_ => none
/-- Equal once computed, up to the annotations. -/
def even? (a b : Expr) : Sure (Ev a b) := do
  let ⟨h⟩ ← level? a b
  some ⟨by have := h.act idSteady; rwa [SigMap.actId,SigMap.actId] at this⟩

def types? (bs cs : Ctx) : Sure (SameTypes bs cs) :=
  let rec go : (xs ys : List Expr) → Sure (Each Ev xs ys)
    | [],[] => some ⟨.nil⟩
    | x::xs,y::ys => do let ⟨a⟩ ← even? x y; let ⟨b⟩ ← go xs ys; some ⟨.cons a b⟩
    | _::_,[] | [],_::_ => none
  go _ _

/-! ### Types -/

/-- Entries and terms over them, typed among the entries without a body. -/
def typed? {D : OneContext.Fams} {S : OneContext.Scope} (ok : _root_.Param.Ready D.sig) (n : OneContext.Known D S) (t a : Expr) : Option {p : Expr × Expr // Types D.sig S.ctx p.1 p.2} :=
  match (OneContext.walk ok n a).sorted ok n.formed,OneContext.walk ok n t with
  | .yes A _ l j,.yes g => match _root_.Param.against ok n.formed (a := A.out) ⟨l,j⟩ g.ans with
    | .isTrue h => some ⟨(g.out,A.out),h⟩
    | .isFalse _ => none
  | _,_ => none

variable (d : Kernel)
/-- A name, and a type hole, as an entry. -/
def back (t : Expr) : Expr :=
  write (fun k n => d.look (if unknown k then (k.drop 1).toString else k) n) (fun k _ => if unknown k then none else some {name := k}) 0 t
abbrev OpenIn (hs : List Expr) (t a : Expr) : Prop := Open d.fams.sig d.module.scope.ctx hs t a

/-- What was typed among the holes is what `t` and `a` say. -/
def said? (hs : List Expr) (p : Expr × Expr) (h : Types d.fams.sig d.module.scope.ctx p.1 p.2) (t a : Expr) : Sure (OpenIn d hs t a) := do
  let n := d.module.scope.ctx.length
  let ⟨x⟩ ← sure (still p.1 = true ∧ OneContext.within n p.1 = true)
  let ⟨y⟩ ← sure (still p.2 = true ∧ OneContext.within n p.2 = true)
  let ⟨u⟩ ← level? (UK2.subst hs p.1) t
  let ⟨v⟩ ← level? (UK2.subst hs p.2) a
  some ⟨p.1,p.2,h,x,y,u,v⟩
/-- `t'` and `a'` are how the kernel writes `t` and `a` over its entries. -/
def open? (hs : List Expr) (t a t' a' : Expr) : Sure (OpenIn d hs t a) := do
  let ⟨p,h⟩ ← typed? d.log.tabled.table.2.ready d.module.known t' a'
  said? d hs p h t a
/-- The entry `k`. -/
private def cellAt? (sub : {s : Sub // s = d.module.scope.sub}) (k : String) : Option {p : Address × Expr // Types d.fams.sig d.module.scope.ctx p.1.term p.2 ∧ TypeOf d.fams.sig d.module.scope.ctx p.2} := do
  let l ← d.level.get? k
  match c : d.module.known.cells[d.module.items.length-1-l]? with
  | none => none
  | some x => some ⟨(⟨sub.val,d.module.items.length-1-l⟩, x.type.get.at_ (d.module.known.depth-x.depth)),by
      have p := (d.module.known.typed _ _ c).2
      simp only [Address.term,sub.property,p.1]
      exact p.2⟩

private def cellUsing? (sub : {s : Sub // s = d.module.scope.sub}) (k : String) := do
  let ⟨p,h⟩ ← cellAt? d sub k
  return (⟨(p.1.term,p.2),h⟩ : {q : Expr × Expr // Types d.fams.sig d.module.scope.ctx q.1 q.2 ∧ TypeOf d.fams.sig d.module.scope.ctx q.2})

def cell? (k : String) := cellUsing? d ⟨d.module.scope.sub,rfl⟩ k
/-- The log already has the derivation of this cell, and a closed
body carries its scope proof. Substitution for no holes is the identity. -/
private def atCell? (hs : List Expr) (x : OneContext.Cell)
    (h : let p := x.at_ d.module.known.depth
         Types d.fams.sig d.module.scope.ctx p.1 p.2) (t a : Expr) : Sure (OpenIn d hs t a) := do
  let p := x.at_ d.module.known.depth
  let n := d.module.scope.ctx.length
  let ⟨scope⟩ ← (show Option (Shown (OneContext.within n p.1 = true)) from
    if z : n = 0 ∧ x.value.get.closed = true then
      some ⟨by
        change OneContext.within n (x.value.get.at_ _) = true
        rw [z.1,OneContext.Body.at_,ite_eq_left z.2]
        exact x.value.get.fix z.2⟩
    else sure _)
  let ⟨fixed⟩ ← sure (still p.1 = true)
  let ⟨ty⟩ ← sure (still p.2 = true ∧ OneContext.within n p.2 = true)
  match eq : hs with
  | [] =>
    let ⟨u⟩ ← level? p.1 t
    let ⟨v⟩ ← level? p.2 a
    some ⟨p.1,p.2,h,⟨fixed,scope⟩,ty,by rw [eq,runEmpty]; exact u,by rw [eq,runEmpty]; exact v⟩
  | x::xs =>
    let ⟨u⟩ ← level? (UK2.subst (x::xs) p.1) t
    let ⟨v⟩ ← level? (UK2.subst (x::xs) p.2) a
    some ⟨p.1,p.2,h,⟨fixed,scope⟩,ty,by rw [eq]; exact u,by rw [eq]; exact v⟩

def member? (hs : List Expr) (k : String) (t a : Expr) : Sure (OpenIn d hs t a) := do
  let l ← d.level.get? k
  match c : d.module.known.cells[d.module.items.length-1-l]? with
  | none => none
  | some x => atCell? d hs x (d.module.known.typed _ _ c).2.2.1 t a
/-- `ts` and `ys` are how the kernel writes the types and `xs`. -/
def opens? (hs : List Expr) : (seen seen' : List Expr) → (bs : Ctx) → (xs ts ys : List Expr) → Sure (OpenAll d.fams.sig d.module.scope.ctx hs seen bs xs)
  | _,_,[],[],_,_ => some ⟨trivial⟩
  | seen,seen',b::bs,x::xs,t::ts,y::ys => do
    let ⟨h⟩ ← open? d hs x (UK2.subst seen b.ty) y (UK2.subst seen' t)
    let ⟨k⟩ ← opens? hs (x::seen) (y::seen') bs xs ts ys
    some ⟨⟨h,k⟩⟩
  | _,_,_,_,_,_ => none

/-! ### A part, once -/

/-- A part, with terms for its names (`own`) in which its holes are the
constants `holes`. The rest says what fills the holes: the entries `values` of
the linked kernel, and `fill` says the same of the names in `holes`. -/
structure Placing where
  mods : List Module
  world : World
  own : Terms
  holes : List Expr := []
  fill : Terms := {}
  values : List String := []
def Placing.ground (p : Placing) : SigMap := p.own.map ("?" ++ ·)
def Placing.filling (p : Placing) : SigMap := p.fill.map id
def Placing.piece (p : Placing) : Piece := ⟨p.mods,p.world,after p.filling p.ground⟩

theorem tableFind {T : _root_.Param.Table} {k f} (h : T.find k = some f) : f ∈ T ∧ f.name = k := ⟨List.mem_of_find?_eq_some h,eq_of_beq (List.find?_some (p := fun g : Decl => g.name == k) h)⟩

/-- Every typed entry uses only its context and declared families. -/
theorem entryScope {D : Sig} (closed : D.holes = [])
    (table : ∀ k f, D.find k = some f → stillDecl f = true)
    {g t a} (j : Types D g t a) :
    still t = true ∧ OneContext.within g.length t = true := by
  have name : ∀ {k f}, D.find k = some f → unknown k = false := by
    intro k f e
    have h := table k f e
    have eq := (tableFind e).2
    simp only [stillDecl,Bool.and_eq_true,Bool.not_eq_true'] at h
    exact eq ▸ h.1
  induction j using Types.rec
    (motive_2 := fun g _ _ xs _ => stills xs = true ∧ OneContext.withinAll g.length xs = true)
    (motive_3 := fun g _ _ _ _ _ cs _ => ∀ z ∈ cs,
      still z.2.2 = true ∧ OneContext.within g.length z.2.2 = true) with
  | var e => exact ⟨rfl,by simpa [OneContext.within] using (List.getElem?_eq_some_iff.mp e).choose⟩
  | global e => simp [_root_.Param.Sig.hole?,closed] at e
  | univ | nil => exact ⟨rfl,rfl⟩
  | fam e _ a | intro e _ _ a =>
    simp [still,OneContext.within,name e,a.1,a.2]
  | @elim _ _ ctx _ _ _ _ _ _ bs f routes arms _ _ _ _ _ _ a b c =>
    have all : ∀ (n : Nat) (xs : List Expr), (∀ x ∈ xs, still x = true ∧ OneContext.within n x = true) →
        stills xs = true ∧ OneContext.withinAll n xs = true := by
      intro n xs
      induction xs with
      | nil => exact fun _ => ⟨rfl,rfl⟩
      | cons x xs ih =>
        intro h
        have h1 := h x (.head _)
        have h2 := ih fun y m => h y (.tail _ m)
        simp [stills,OneContext.withinAll,h1,h2]
    simp only [still,OneContext.within,name f,Bool.not_false,Bool.true_and,Bool.and_eq_true]
    refine ⟨⟨b.1,?_,a.1⟩,⟨b.2,?_⟩,a.2⟩
    all_goals
      first | refine (all ctx.length bs ?_).1 | refine (all ctx.length bs ?_).2
      intro x mem
      obtain ⟨i,lt,rfl⟩ := List.getElem_of_mem mem
      exact c _ (List.mem_of_getElem? (zipAt (i := i) (List.getElem?_eq_getElem (by simp; omega))
        (zipAt (List.getElem?_eq_getElem (by omega)) (List.getElem?_eq_getElem lt))))
  | conv _ _ ih => exact ih
  | empty => rename_i h; cases h
  | branch _ _ _ _ a b =>
    rename_i z mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact a
    · exact b z mem
  | _ =>
    simp_all only [still,stills,OneContext.within,OneContext.withinAll,List.length_cons,
      Bool.and_eq_true,and_true]

/-- The address carried by the entry gives the term comparison directly.
The surface type is still checked against the type in the log. -/
def placedMember? (d : Kernel) (p : Placing)
    (table : ∀ k f, d.fams.sig.find k = some f → stillDecl f = true)
    (f : FnInfo) : Sure (OpenIn d p.holes (p.ground.glob f.key) (p.ground.act f.ty)) := do
  match g : p.own.globs.get? f.key with
  | none => none
  | some y =>
    let some ⟨(r,hs),src⟩ := y.source | none
    let ⟨size⟩ ← same? hs p.holes
    let ⟨q,h⟩ ← cellAt? d ⟨d.module.scope.sub,rfl⟩ f.key
    let ⟨idx⟩ ← same? q.1.idx r.idx
    let ⟨e⟩ ← sure (equalAtIndex q.1.sub r.sub q.1.idx = true)
    let ⟨ty⟩ ← level? (UK2.subst p.holes q.2) (p.ground.act f.ty)
    some ⟨by
      have same : q.1.term = r.term := by
        unfold Address.term
        rw [← idx]
        exact eq_of_beq e
      obtain ⟨l,j⟩ := h.2
      have scope := @entryScope d.fams.sig d.log.tabled.table.2.closed table
      refine ⟨q.1.term,q.2,h.1,scope h.1,scope j,?_,ty⟩
      simp only [Placing.ground,Terms.map,g]
      change y.term = UK2.subst hs r.term at src
      rw [same,← size,src]
      exact .refl _⟩

/-- The type of a global, if a part has it without a body. -/
def ground? (own : Terms) (hs : List Expr) (v : View) (d : Kernel) (nb : ∀ k, v.bodies k = none) : Sure (Ground d.fams.sig d.module.scope.ctx hs (own.map ("?" ++ ·)) v) := do
  let θ := own.map ("?" ++ ·)
  let ⟨known⟩ ← known? v nb v.w.env.families rfl
  let ⟨steady⟩ ← own.steady? _
  let ⟨fams⟩ ← every (P := fun p : String × Needs => (unknown p.2.name = true → p.2.args = [] ∧ p.2.types = []) ∧ (∀ a ∈ p.2.types, still a = true) ∧
    (unknown p.2.name = false → ∃ f, d.fams.sig.find p.2.name = some f ∧ p.2.args.length = f.params)) own.fams.toList fun p _ => do
      let ⟨a⟩ ← sure (∀ a ∈ p.2.types, still a = true)
      if u : unknown p.2.name = true then
        let ⟨b⟩ ← sure (p.2.args.isEmpty = true ∧ p.2.types.isEmpty = true)
        some ⟨fun _ => ⟨List.isEmpty_iff.mp b.1,List.isEmpty_iff.mp b.2⟩,a,fun h => by rw [u] at h; cases h⟩
      else match e : d.fams.sig.find p.2.name with
        | none => none
        | some f => do let ⟨b⟩ ← sure (p.2.args.length = f.params); some ⟨fun h => (u h).elim,a,fun _ => ⟨f,e,b⟩⟩
  let ⟨table⟩ ← every (P := fun f : Decl => stillDecl f = true) d.fams.sig.fams fun _ _ => sure _
  let ⟨defs⟩ ← every (P := fun p : String × Expr => Level (θ.glob p.1) (θ.act p.2)) v.w.defs fun _ _ => level? _ _
  let ⟨tables⟩ ← every (P := fun p : String × Bool × Family => (unknown (θ.fam p.1).name = true ∧ Hidden v p.1) ∨ (unknown (θ.fam p.1).name = false ∧
    ∃ g', d.fams.sig.find (θ.fam p.1).name = some g' ∧ (θ.fam p.1).args.length = g'.params ∧ OpenAll d.fams.sig d.module.scope.ctx hs [] ((g'.shape.indices.take g'.params).map Binder.index) (θ.fam p.1).args ∧
      RowsBy Level (rowsAt θ p.1 g') (rowsOf θ p.1 p.2.2) ∧ Levels (indicesAt g' (θ.fam p.1).args) ((p.2.2.indices.map Binder.index).map θ.binder))) v.w.env.families fun p _ =>
    if u : unknown (θ.fam p.1).name = true then
      match e : v.w.insts.find? fun i => i.family == p.1 && i.opaque_ with
      | none => none
      | some i => some ⟨.inl ⟨u,i,List.mem_of_find?_eq_some e,by have := List.find?_some e; simpa using this⟩⟩
    else match e : d.fams.sig.find (θ.fam p.1).name with
      | none => none
      | some g => do
        let ⟨x⟩ ← same? (θ.fam p.1).args.length g.params
        let ⟨u'⟩ ← opens? d hs [] [] ((g.shape.indices.take g.params).map Binder.index) (θ.fam p.1).args (g.shape.indices.take g.params)
          (((d.needs.get? p.1).map fun f => (f.bind d.look 0).args).getD [])
        let ⟨y⟩ ← rows? (rowsAt θ p.1 g) (rowsOf θ p.1 p.2.2)
        let ⟨z⟩ ← levels? ((indicesAt g (θ.fam p.1).args).map Binder.ty) (((p.2.2.indices.map Binder.index).map θ.binder).map Binder.ty)
        some ⟨.inr ⟨by simpa using u,g,rfl,x,u',y,z⟩⟩
  let ⟨insts⟩ ← every (P := fun i : Inst => ∀ b f, v.w.env.families.lookup i.family = some (b,f) →
      OpenAll d.fams.sig d.module.scope.ctx hs [] ((f.indices.take i.sort.length).map fun a => θ.binder (.index a)) (i.sort.map θ.act)) v.w.insts fun i _ =>
    match v.w.env.families.lookup i.family with
    | none => some ⟨fun _ _ h => by cases h⟩
    | some (_,f) => do
      let ⟨h⟩ ← opens? d hs [] [] ((f.indices.take i.sort.length).map fun a => θ.binder (.index a)) (i.sort.map θ.act)
        ((f.indices.take i.sort.length).zipIdx.map fun (a,n) => d.writeAt n a) (i.sort.map d.entry)
      some ⟨fun _ _ e => by cases e; exact h⟩
  let ⟨fns⟩ ← every (P := fun p : String × FnEntry => ∀ f, p.2.state = .done f → OpenIn d hs (θ.glob f.key) (θ.act f.ty)) v.w.fns fun p _ =>
    match p.2.state with
    | .done f => do let ⟨h⟩ ← member? d hs f.key (θ.glob f.key) (θ.act f.ty); some ⟨fun _ e => by cases e; exact h⟩
    | .pending | .busy => some ⟨fun _ e => by cases e⟩
  let ⟨globals⟩ ← every (P := fun x : UK2.Entry => plainB x.name = true ∧ (x.source = .external → In Plain 0 x.binding.ty ∧ OpenIn d hs (θ.glob x.name) (θ.act x.binding.ty))) v.w.env.globals fun x _ => do
    let ⟨a⟩ ← sure (plainB x.name = true)
    if e : (x.source matches .external) = true then
      let ⟨b⟩ ← sure (inB 0 x.binding.ty = true)
      let ⟨h⟩ ← member? d hs x.name (θ.glob x.name) (θ.act x.binding.ty)
      some ⟨a,fun _ => ⟨inOf _ b,h⟩⟩
    else some ⟨a,fun h => by rw [h] at e; exact (e rfl).elim⟩
  have mark : ∀ k : String, unknown ("?" ++ k) = true := fun k => by simp [unknown,String.toList_append]
  some ⟨{
    known, bodies := nb, steady
    bare := ⟨fun k => by
        rcases own.famAt ("?" ++ ·) k with ⟨f,m,e⟩ | e <;> rw [e]
        · exact (fams _ m).1
        · exact fun _ => ⟨rfl,rfl⟩,fun k => by
        rcases own.famAt ("?" ++ ·) k with ⟨f,m,e⟩ | e <;> rw [e]
        · exact (fams _ m).2.1
        · exact fun _ h => by cases h⟩
    sized := fun k => by
      rcases own.famAt ("?" ++ ·) k with ⟨f,m,e⟩ | e <;> rw [e]
      · exact (fams _ m).2.2
      · intro h; rw [mark] at h; cases h
    table := fun k f h => table f (tableFind h).1
    defs := fun k t h => defs _ (lookupMem h)
    tables := fun k b f h => tables _ (lookupMem h)
    insts, fns := fun k e f m h => fns _ m f h
    names := fun x m => plainOf (globals x m).1
    typed := fun x m => (globals x m).2}⟩

theorem Ground.view {D g hs θ w} {all mod tps law all' mod' tps' law' owner} (G : Ground D g hs θ (viewOf all w mod tps law)) : Ground D g hs θ (viewOf all' w mod' tps' law' owner) := by
  obtain ⟨⟨a,b,c,e,f,g,h,i,j⟩,k,l,m,n,o,p,q,r,s,t,u⟩ := G
  exact ⟨⟨a,b,c,e,f,g,h,i,j⟩,k,l,m,n,o,p,q,r,s,t,u⟩

/-! ### What fills the holes -/

def holesSub : List Expr → Sub
  | [] => .var
  | x::xs => OneContext.put (holesSub xs) x

def addressSub : List Address → Sub
  | [] => .var
  | x::xs => fun i => match i with
    | 0 => x.term
    | j+1 => addressSub xs j

private theorem addressPut (x : Address) (xs) :
    addressSub (x::xs) = OneContext.put (addressSub xs) x.term := by
  funext i
  cases i <;> rfl

private theorem addressGet {xs : List Address} {i x} (h : xs[i]? = some x) :
    addressSub xs i = x.term := by
  induction xs generalizing i with
  | nil => simp at h
  | cons y ys ih =>
    cases i with
    | zero => cases h; rfl
    | succ i => exact ih (by simpa using h)

/-- Preserve the general comparison when the two addresses differ. -/
private def addressEven? (xs : List Address) (fill : Terms) (i : Nat) (u : Expr) :
    Sure (Ev (addressSub xs i) ((fill.map id).act u)) := do
  let direct : Sure (Ev (addressSub xs i) ((fill.map id).act u)) := do
    match h : xs[i]?, e : u with
    | some x, .global k =>
      match g : fill.globs.get? k with
      | none => none
      | some y =>
        let ⟨a⟩ ← same? x.idx y.idx
        let ⟨b⟩ ← sure (equalAtIndex x.sub y.sub x.idx = true)
        some ⟨by
          have hterm : x.term = y.term := by
            change x.sub x.idx = y.sub y.idx
            rw [← a]
            exact eq_of_beq b
          rw [addressGet h,hterm,e,SigMap.act]
          simp only [Terms.map,g]
          exact .refl _⟩
    | _, _ => none
  direct <|> even? _ _

/-- The entries `ks` of the linked kernel `l` are members of the types of the holes `g`. -/
private def valuesAt? (l : Kernel) (sub : {s : Sub // s = l.module.scope.sub}) (z : l.module.scope.ctx = []) {D : Sig} (grow : ∀ {t a}, Types D [] t a → Types l.fams.sig [] t a)
    (grow' : ∀ {g t a}, Types D g t a → Types l.fams.sig g t a) :
    (g : Ctx) → _root_.Param.Formed D g → List String → Option {xs : List Address // _root_.Param.Maps l.fams.sig (addressSub xs) g []}
  | [],_,[] => some ⟨[],fun _ _ h => by simp at h⟩
  | b::g,w,k::ks => do
    have w' : _root_.Param.Formed D g ∧ TypeOf D g b.ty := by cases w with | cons a b => exact ⟨a,_,b⟩
    let ⟨xs,m⟩ ← valuesAt? l sub z grow grow' g w'.1 ks
    let ⟨p,h⟩ ← cellAt? l sub k
    match _root_.Param.against (a := UK3.run (addressSub xs) b.ty) l.log.tabled.table.2.ready .nil
        (by obtain ⟨u,j⟩ := w'.2; have := _root_.Param.substitution l.log.tabled.table.1.tidy (grow' j) m; rw [runUniv] at this; exact ⟨u,this⟩)
        (.yes p.2 (z ▸ h.1) (z ▸ h.2)) with
    | .isFalse _ => none
    | .isTrue j => some ⟨p.1::xs,by
        rw [addressPut]
        intro i c e
        cases i with
        | zero =>
          cases e
          show Types _ [] p.1.term (UK3.run (OneContext.put (addressSub xs) p.1.term) (lift 1 b.ty))
          rw [Surface.Machine.skipPut]; exact j
        | succ i =>
          have := m i c e
          show Types _ [] (addressSub xs i) (UK3.run (OneContext.put (addressSub xs) p.1.term) (lift (i+1+1) c.ty))
          rw [show lift (i+1+1) c.ty = lift 1 (lift (i+1) c.ty) from (UK3.lift_add (i+1) 1 c.ty).symm,Surface.Machine.skipPut]; exact this⟩
  | [],_,_::_ | _::_,_,[] => none

private def addresses? (l : Kernel) (z : l.module.scope.ctx = []) {D : Sig} (grow : ∀ {t a}, Types D [] t a → Types l.fams.sig [] t a)
    (grow' : ∀ {g t a}, Types D g t a → Types l.fams.sig g t a) :=
  valuesAt? l ⟨l.module.scope.sub,rfl⟩ z grow grow'

theorem addressSub_eq (xs : List Address) :
    addressSub xs = holesSub (xs.map Address.term) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [addressPut,ih]; rfl

def values? (l : Kernel) (z : l.module.scope.ctx = []) {D : Sig} (grow : ∀ {t a}, Types D [] t a → Types l.fams.sig [] t a)
    (grow' : ∀ {g t a}, Types D g t a → Types l.fams.sig g t a)
    (g : Ctx) (w : _root_.Param.Formed D g) (ks : List String) :
    Option {xs : List Expr // _root_.Param.Maps l.fams.sig (holesSub xs) g []} := do
  let ⟨xs,m⟩ ← addresses? l z grow grow' g w ks
  return ⟨xs.map Address.term,by rw [← addressSub_eq]; exact m⟩

def found? (L : Sig) (f : Decl) : Sure (L.find f.name = some f) := match e : L.find f.name with
  | none => none
  | some g => do let ⟨a⟩ ← same? g f; some ⟨by rw [a]⟩

def vals? (l : Kernel) (z : l.module.scope.ctx = []) : (seen : List Expr) → (bs : Ctx) → (xs : List Expr) → Sure (Vals l.fams.sig.fams seen bs xs)
  | _,[],[] => some ⟨trivial⟩
  | seen,b::bs,x::xs => do
    let ⟨p,h⟩ ← typed? l.log.tabled.table.2.ready l.module.known (back l x) (back l (UK2.subst seen b.ty))
    let ⟨u⟩ ← even? p.1 x
    let ⟨v⟩ ← even? p.2 (UK2.subst seen b.ty)
    let ⟨k⟩ ← vals? l z (x::seen) bs xs
    some ⟨⟨((El.of l.log.tabled.table.1 l.log.tabled.table.2.closed (z ▸ h)).conv v).even u,k⟩⟩
  | _,_::_,[] | _,[],_::_ => none

namespace CommonTable
open OneContext (Log)

def Agrees (D L : OneContext.Fams) (f : Decl) :=
  L.sig.find f.name = some f ∧ L.need f.name = D.need f.name

def compare (D L : OneContext.Fams) (f : Decl) : Sure (Agrees D L f) := do
  let ⟨a⟩ ← found? L.sig f
  let ⟨b⟩ ← same? (L.need f.name) (D.need f.name)
  some ⟨a,b⟩

def original {D L : OneContext.Fams} (_ : Log D) (_ : Log L) :=
  every (P := Agrees D L) D.sig.fams fun f _ => compare D L f

theorem present {D : OneContext.Fams} (d : Log D) : ∀ f ∈ D.sig.fams, D.sig.find f.name = some f := by
  induction d with
  | nil => simp
  | @push D d g ns ok ih =>
    intro f mem
    rcases List.mem_cons.mp mem with rfl|h
    · simp [OneContext.Fams.push,OneContext.findData]
    have a := ih f h
    have b : (OneContext.declStill g).name ≠ f.name := by
      intro e
      have e : g.name = f.name := e
      rw [← e,ok.1.1.2.1] at a
      contradiction
    simp [OneContext.Fams.push,OneContext.findData,b,a]

def fast {D L : OneContext.Fams} (d : Log D) (l : Log L) :=
  if h : Extension.same d l then
    some (⟨fun f i => by
      unfold Agrees
      rw [← Extension.same_eq d l h]
      exact ⟨present d f i,rfl⟩⟩ : Shown (∀ f ∈ D.sig.fams, Agrees D L f))
  else original d l

theorem success {D : OneContext.Fams} (xs : List Decl) (h : ∀ f ∈ xs, D.sig.find f.name = some f) :
    (every (P := Agrees D D) xs fun f _ => compare D D f).isSome = true := by
  induction xs with
  | nil => rfl
  | cons f xs ih =>
    have a := h f (.head _)
    have b : (found? D.sig f).isSome = true := by
      unfold found?
      generalize D.sig.find f.name = o at a ⊢
      subst o
      simp [same?]
    have c : (compare D D f).isSome = true := by
      cases e : found? D.sig f <;> simp [compare,e,same?] at b ⊢
    specialize ih (fun g i => h g (.tail _ i))
    rw [every]
    cases e : compare D D f <;> simp [e] at c ⊢
    cases e : every (P := Agrees D D) xs (fun f _ => compare D D f) <;> simp [e] at ih ⊢

@[csimp] theorem original_eq : @original = @fast := by
  funext D L d l
  unfold fast
  split
  · rename_i h
    have e := Extension.same_eq d l h
    subst L
    have a : (original d l).isSome = true := success _ (present d)
    cases e : original d l
    · simp [e] at a
    · rfl
  · rfl

end CommonTable

/-- **What is compared when a part is linked**: the types of what fills its
holes, and that an unknown type becomes a family of the linked table. Nothing
that the part declares is looked at. -/
def fitAddresses? (p : Placing) (v : View) (d l : Kernel) (z : l.module.scope.ctx = []) :
    Option {xs : List Address // Fit d.fams.sig l.fams.sig d.module.scope.ctx p.holes p.ground v p.filling (addressSub xs)} := do
  let τ := p.filling
  let ⟨steady⟩ ← p.fill.steady? id
  let ⟨only⟩ ← every (P := fun q : String × Needs => unknown q.1 = true ∧ unknown q.2.name = false ∧
      (∀ r ∈ p.fill.fams.toList, q.2.name = r.2.name → q.2.args.length = r.2.args.length) ∧ ∀ f, d.fams.sig.find q.2.name = some f → q.2.args.length = f.params) p.fill.fams.toList fun q _ => do
    let ⟨a⟩ ← sure (unknown q.1 = true ∧ unknown q.2.name = false)
    let ⟨b⟩ ← sure (∀ r ∈ p.fill.fams.toList, q.2.name = r.2.name → q.2.args.length = r.2.args.length)
    match e : d.fams.sig.find q.2.name with
    | none => some ⟨a.1,a.2,b,fun _ h => by rw [e] at h; cases h⟩
    | some f => do let ⟨c⟩ ← sure (q.2.args.length = f.params); some ⟨a.1,a.2,b,fun _ h => by rw [e] at h; cases h; exact c⟩
  let ⟨find⟩ ← CommonTable.original d.log l.log
  let ⟨names⟩ ← every (P := fun f : Decl => unknown f.name = false) d.fams.sig.fams fun _ _ => sure _
  have larger : OneContext.Larger d.fams l.fams := ⟨fun k f h => by obtain ⟨m,rfl⟩ := tableFind h; exact (find f m).1,
    fun k c h => by simp [_root_.Param.Sig.hole?,d.log.tabled.table.2.closed] at h,fun k f h => by obtain ⟨m,rfl⟩ := tableFind h; exact (find f m).2⟩
  have grow : ∀ {g t a}, Types d.fams.sig g t a → Types l.fams.sig g t a := fun j => OneContext.typesGrow larger d.log.tabled.table.1.known l.log.tabled.table.1.tidy j
  let ⟨xs,typed⟩ ← addresses? l z grow grow d.module.scope.ctx d.module.known.formed p.values
  let ⟨size⟩ ← same? p.holes.length d.module.scope.ctx.length
  let ⟨same⟩ ← every (P := fun q : Expr × Nat => Ev (addressSub xs q.2) (τ.act q.1)) p.holes.zipIdx fun q _ => addressEven? xs p.fill q.2 q.1
  let ⟨types⟩ ← every (P := fun q : String × Bool × Family => unknown (p.ground.fam q.1).name = true → ∃ g', l.fams.sig.find (τ.fam (p.ground.fam q.1).name).name = some g' ∧
    Front l.fams.sig.fams g' (τ.fam (p.ground.fam q.1).name).args ∧ SameTypes (indicesFrom g' (τ.fam (p.ground.fam q.1).name).args) ((q.2.2.indices.map Binder.index).map (after τ p.ground).binder)) v.w.env.families fun q _ =>
    if u : unknown (p.ground.fam q.1).name = true then
      let f := τ.fam (p.ground.fam q.1).name
      match e : l.fams.sig.find f.name with
      | none => none
      | some g => do
        let ⟨a⟩ ← sure (g.params ≤ f.args.length)
        let ⟨b⟩ ← vals? l z [] ((g.shape.indices.take f.args.length).map Binder.index) f.args
        let ⟨c⟩ ← types? (indicesFrom g f.args) ((q.2.2.indices.map Binder.index).map (after τ p.ground).binder)
        some ⟨fun _ => ⟨g,rfl,⟨a,b,steady.args _⟩,c⟩⟩
    else some ⟨fun h => (u h).elim⟩
  some ⟨xs,{
    given := {
      fills := ⟨steady,fun k h => by
        rcases p.fill.famAt id k with ⟨f,m,e⟩ | e
        · rw [(only _ m).1] at h; cases h
        · exact e⟩
      grow, typed, size
      same := fun i h e => same (h,i) (List.mem_zipIdx_iff_getElem?.mpr e)
      find := larger.find}
    alike := fun k k' u u' e => by
      rcases p.fill.famAt id k with ⟨f,m,h⟩ | h <;> rcases p.fill.famAt id k' with ⟨f',m',h'⟩ | h'
      all_goals
        change p.filling.fam k = _ at h
        change p.filling.fam k' = _ at h'
        rw [h,h'] at e ⊢
      · exact (only _ m).2.2.1 _ m' e
      · have := (only _ m).2.1; rw [e] at this; rw [show unknown k' = false from this] at u'; cases u'
      · have := (only _ m').2.1; rw [← e] at this; rw [show unknown k = false from this] at u; cases u
    apart := fun k f u h => by
      rcases p.fill.famAt id k with ⟨f',m,e⟩ | e
      all_goals
        change p.filling.fam k = _ at e
        rw [e] at h ⊢
      · exact (only _ m).2.2.2 f h
      · obtain ⟨m,e⟩ := tableFind h; have := names f m; rw [e] at this; rw [show unknown k = false from this] at u; cases u
    types := fun k b f h => types _ (lookupMem h)}⟩

/-- Keep the materialized certificate available to callers that need its values. -/
def fit? (p : Placing) (v : View) (d l : Kernel) (z : l.module.scope.ctx = []) :
    Option {xs : List Expr // Fit d.fams.sig l.fams.sig d.module.scope.ctx p.holes p.ground v p.filling (holesSub xs)} := do
  let ⟨xs,h⟩ ← fitAddresses? p v d l z
  return ⟨xs.map Address.term,by rw [← addressSub_eq]; exact h⟩

/-! ### What a constructor is called -/

/-- A constructor is told by its family and its number, as the tables of the parts say. -/
def marksOf (ps : List Piece) : Marks where
  ctor := fun k j x => ∃ p ∈ ps, ∃ i ∈ p.world.insts, (p.map.fam i.family).name = k ∧ (x,j) ∈ i.ctors
  eq := fun k => ∃ q ∈ ps, ∃ p ∈ q.world.env.families, isEq p.1 = true ∧ (q.map.fam p.1).name = k

namespace ConstructorIndex

def AgreeOn (i h : Inst) := ∀ a ∈ i.ctors, ∀ b ∈ h.ctors, b.2 = a.2 → b.1 = a.1

def Fits (ps : List Piece) (k : String) (i : Inst) :=
  ∀ r ∈ ps, ∀ h ∈ r.world.insts, (r.map.fam h.family).name = k → AgreeOn i h

def plain (ps : List Piece) (k : String) (i : Inst) : Option (Shown (Fits ps k i)) :=
  every _ fun r _ => every _ fun h _ => by unfold AgreeOn; exact sure _

private theorem complete {α} {P : α → Prop} (xs : List α) (f : ∀ x ∈ xs, Option (Shown (P x)))
    (ok : ∀ x h, P x → (f x h).isSome) (p : ∀ x ∈ xs, P x) : (every xs f).isSome := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [every]
    have a := ok x (.head _) (p x (.head _))
    have b := ih (fun y h => f y (.tail _ h)) (fun y h => ok y _) (fun y h => p y (.tail _ h))
    obtain ⟨u,e⟩ := Option.isSome_iff_exists.mp a
    obtain ⟨v,d⟩ := Option.isSome_iff_exists.mp b
    rw [e,d]; rfl

private def rows (ps : List Piece) :=
  ps.flatMap fun r => r.world.insts.map fun h => ((r.map.fam h.family).name,h)

private theorem fits (ps k i) : Fits ps k i ↔
    ∀ p ∈ (Index.groups Prod.fst (rows ps)).get k, AgreeOn i p.2 := by
  simp [Fits,Index.groups_eq,rows]
  exact ⟨fun f _ _ x hx y hy e d h => d ▸ f x hx y hy (e.trans h),
    fun f x hx y hy e => f _ _ x hx y hy rfl rfl e⟩

abbrev Test (ps : List Piece) := {f // f = plain ps}

/-- Check only constructors with the same image in the linked world. -/
@[noinline] def prepare (ps : List Piece) : Test ps :=
  if ps.length < 16 then ⟨_,rfl⟩ else
  let idx := Index.groups Prod.fst (rows ps)
  ⟨fun k i => if h : ∀ p ∈ idx.get k, ∀ a ∈ i.ctors, ∀ b ∈ p.2.ctors, b.2 = a.2 → b.1 = a.1
    then some ⟨(fits ps k i).mpr h⟩ else none, by
    funext k i
    split
    · rename_i h
      have p := (fits ps k i).mpr h
      have ok : (plain ps k i).isSome := by
        unfold plain
        apply complete _ _ _ p
        intro r _ pr
        apply complete _ _ _ pr
        intro j _ pj
        unfold sure
        split
        · rfl
        · contradiction
      obtain ⟨⟨_⟩,e⟩ := Option.isSome_iff_exists.mp ok
      rw [e]
    · rename_i h
      cases plain ps k i with
      | none => rfl
      | some p => exact False.elim (h ((fits ps k i).mp p.proof))⟩

end ConstructorIndex

def markedVia (ps : List Piece) (test : ConstructorIndex.Test ps) (q : Piece) (m : q ∈ ps) (v : View) (e : v.w = q.world) : Sure (Marked (marksOf ps) q.map v v.w.env.families) := do
  let ⟨same⟩ ← every (P := fun i : Inst => ConstructorIndex.Fits ps (q.map.fam i.family).name i)
    v.w.insts fun i _ => test.val (q.map.fam i.family).name i
  let ⟨once⟩ ← every (P := fun i : Inst => ∀ p ∈ i.ctors, ∀ q ∈ i.ctors, p.1 = q.1 → p.2 = q.2) v.w.insts fun _ _ => sure _
  let ⟨data⟩ ← every (P := fun i : Inst => ∀ r ∈ ps, ∀ p ∈ r.world.env.families, isEq p.1 = true → (r.map.fam p.1).name ≠ (q.map.fam i.family).name) v.w.insts fun _ _ => every _ fun _ _ => sure _
  -- The converse view of the same separation, for a match on an equation.
  let ⟨distinct⟩ ← every (P := fun p : String × Bool × Family => isEq p.1 = true →
      ∀ r ∈ ps, ∀ i ∈ r.world.insts, (r.map.fam i.family).name ≠ (q.map.fam p.1).name)
    v.w.env.families fun _ _ => sure _
  let ⟨known⟩ ← every (P := fun i : Inst => (v.w.env.families.lookup i.family).isSome = true) v.w.insts fun _ _ => sure _
  some ⟨{
    names := fun i n _ _ h => ⟨q,m,i,e ▸ n,rfl,h⟩
    same := fun i m _ _ _ a ⟨r,n,h,n',f,b⟩ => same i m r n h n' f _ a _ b rfl
    once := fun i m _ _ _ a b => once i m _ a _ b rfl
    eq := fun k p k' h => ⟨⟨q,m,(k,p),e ▸ lookupMem h,k',rfl⟩,
      fun _ _ ⟨r,mr,i,mi,eq,_⟩ => distinct (k,p) (lookupMem h) k' r mr i mi eq⟩
    data := fun i m ⟨r,n,p,n',k,h⟩ => data i m r n p n' k h
    known := fun i m => Option.isSome_iff_exists.mp (known i m)}⟩

def marked? (ps : List Piece) := markedVia ps ⟨_,rfl⟩

theorem markedVia_eq (ps) (test : ConstructorIndex.Test ps) : markedVia ps test = marked? ps := by
  rw [show test = ⟨_,rfl⟩ from Subtype.ext test.property]
  rfl

/-! ### Types of proofs -/

/-- After `n` arguments, the type is an equation, as it is written. -/
def proofB (eqs : List String) : Nat → Expr → Bool
  | 0,.fam k _ => eqs.contains k
  | n+1,.pi _ _ _ t => proofB eqs n t
  | _,_ => false
/-- Only the result family of a proof is inspected. -/
def proofAt (eqs : List String) (θ : SigMap) : Nat → Expr → Bool
  | 0, .fam k _ => eqs.contains (θ.fam k).name
  | n+1, .pi _ _ _ t => proofAt eqs θ n t
  | n, .global k => proofB eqs n (θ.glob k)
  | _, _ => false

theorem proofAt_eq (eqs θ n t) : proofAt eqs θ n t = proofB eqs n (θ.act t) := by
  induction n generalizing t with
  | zero => cases t <;> simp [proofAt,proofB,SigMap.act]
  | succ n ih => cases t <;> simp [proofAt,proofB,SigMap.act,ih]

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
    if made.all fun f => proofAt eqs θ d.params.length f.ty then .fn {d with body := d.body.map fun _ => .name d.pos "refl" []} else .fn {d with body := none}
  | i => i}

def eqsOf (ps : List Piece) : List String := (ps.flatMap fun q => (q.world.env.families.filter fun p => isEq p.1).map fun p => (q.map.fam p.1).name).eraseDups
theorem eqsMark {ps} : ∀ k ∈ eqsOf ps, (marksOf ps).eq k := fun k h => by
  obtain ⟨q,m,h⟩ := List.mem_flatMap.mp (List.mem_eraseDups.mp h)
  obtain ⟨p,h,e⟩ := List.mem_map.mp h
  obtain ⟨a,b⟩ := List.mem_filter.mp h
  exact ⟨q,m,p,a,b,e⟩
/-- `sources` for every part. -/
def Placing.sources (all : List Module) (ps : List Placing) : List Module :=
  let eqs := eqsOf (ps.map (·.piece))
  ps.foldl (fun all p => Reread.sources all p.world p.piece.map eqs) all

/-- Whether the name `x` can mean the function `key`. -/
def named (v : View) (x key : String) : Bool := match ownerOf v x with
  | some (m,d) => if d.tparams.isEmpty then key == baseOf v m d else key.startsWith (baseOf v m d ++ "[")
  | none => false

/-- Read the body `b` of `g` in the part `q`, as its function `f`. What fills the holes is not used. -/
def read? (H : Hints) (mods : List Module) (w : World) (e : FnEntry) (f : FnInfo) (m : String) (g : FnDecl) (b : Syn) : Sure (Read mods w f m g b) :=
    match q : mods.find? (·.name == m) with
    | none => none
    | some mod => match l : w.defs.lookup f.key with
      | none => none
      | some whole => match r : enter H g.pos g.name (viewOf mods w mod e.tps g.law f.key) b (g.params.map Param.name) f.ty whole [] (viewOf mods w mod e.tps g.law f.key) (startOf w) with
        | .error _ => none
        | .ok y => some ⟨H,g.pos,g.name,_,whole,y,⟨mod,List.mem_of_find?_eq_some q,eq_of_beq (List.find?_some (p := fun n : Module => n.name == m) q),_,_,_,rfl⟩,l,r⟩

/-- What `Program.join` asks of the function `f` of the part `p`, whose body is `b`. -/
def Told (L : Sig) (ps : List Piece) (p : Piece) (f : FnInfo) (m : String) (g : FnDecl) (b : Syn) : Prop :=
  (∃ pos, b = .name pos "refl" [] ∧ "refl" ∉ g.params.map Param.name ∧ Ends L (marksOf ps) g.params.length (p.map.act f.ty)) ∨
  ∃ q ∈ ps, ∃ f', (∃ k e, (k,e) ∈ q.world.fns ∧ e.state = .done f') ∧ Read q.mods q.world f' m g b ∧ Ev (p.map.glob f.key) (q.map.glob f'.key) ∧ Ev (p.map.act f.ty) (q.map.act f'.ty)

/-- Look for the function among the entries of the part `q`. -/
def within? (H : Piece → Hints) (L : Sig) (ps : List Piece) (p : Piece) (f : FnInfo) (m : String) (g : FnDecl) (b : Syn) (q : Piece) (mq : q ∈ ps) (v : View) :
    (es : List (String × FnEntry)) → (∀ x ∈ es, x ∈ q.world.fns) → Sure (Told L ps p f m g b)
  | [],_ => none
  | (k,e)::es,sub =>
    let one : Sure (Told L ps p f m g b) := if named v g.name k then match st : e.state with
      | .done f' => do
        let ⟨a⟩ ← even? (p.map.act f.ty) (q.map.act f'.ty)
        let ⟨c⟩ ← even? (p.map.glob f.key) (q.map.glob f'.key)
        let ⟨r⟩ ← read? (H q) q.mods q.world e f' m g b
        some ⟨.inr ⟨q,mq,f',⟨k,e,sub _ (.head _),st⟩,r,c,a⟩⟩
      | _ => none
      else none
    match one with
    | some r => some r
    | none => within? H L ps p f m g b q mq v es fun x m => sub x (.tail _ m)
def elsewhere? (H : Piece → Hints) (L : Sig) (ps : List Piece) (p : Piece) (f : FnInfo) (m : String) (g : FnDecl) (b : Syn) :
    (qs : List Piece) → (∀ q ∈ qs, q ∈ ps) → Sure (Told L ps p f m g b)
  | [],_ => none
  | q::qs,sub =>
    let here : Sure (Told L ps p f m g b) := match q.mods.find? (·.name == m) with
      | none => none
      | some mod => within? H L ps p f m g b q (sub q (.head _)) (viewOf q.mods q.world mod [] false) q.world.fns fun _ h => h
    match here with
    | some r => some r
    | none => elsewhere? H L ps p f m g b qs fun x m => sub x (.tail _ m)

/-- Look for the part that read the body: first `p`, then the others. -/
def told? (H : Piece → Hints) (L : Sig) (ps : List Piece) (eqs : List String) (em : ∀ k ∈ eqs, (marksOf ps).eq k) (p : Piece) (mem : p ∈ ps) (key : String) (e : FnEntry) (me : (key,e) ∈ p.world.fns) (f : FnInfo) (st : e.state = .done f)
    (m : String) (g : FnDecl) (b : Syn) : Sure (Told L ps p f m g b) :=
  let own : Unit → Sure (Told L ps p f m g b) := fun _ => do
    let ⟨r⟩ ← read? (H p) p.mods p.world e f m g b
    some ⟨.inr ⟨p,mem,f,⟨key,e,me,st⟩,r,.refl _,.refl _⟩⟩
  let compare : Sure (Told L ps p f m g b) := match own () with
    | some r => some r
    | none => elsewhere? H L ps p f m g b ps fun _ h => h
  match z : b with
  | .name pos x ts =>
    if h : (x = "refl" ∧ ts.isEmpty = true) ∧ "refl" ∉ g.params.map Param.name ∧ proofB eqs g.params.length (p.map.act f.ty) = true then
      some ⟨.inl ⟨pos,by rw [h.1.1,List.isEmpty_iff.mp h.1.2],h.2.1,endsOf em h.2.2⟩⟩
    else z ▸ compare
  | _ => z ▸ compare

theorem ownerMem {v : View} {x m d} (h : ownerOf v x = some (m,d)) : ∃ mod ∈ v.all, .fn d ∈ mod.items ∧ (x = d.name ∨ x = mod.name ++ "." ++ d.name) := by
  unfold ownerOf at h
  obtain ⟨k,_,h⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨mod,q,h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · rename_i i; cases h
    have := List.find?_some i
    refine ⟨mod,List.mem_of_find?_eq_some q,List.mem_of_find?_eq_some i,?_⟩
    simp only [Bool.and_eq_true] at this
    rw [show d.name = bare mod.name x from eq_of_beq this.2]
    exact bare_or mod.name x
  · cases h
/-- Both names of every function. -/
def fnNames (all : List Module) : List String := LinkIndex.distinct (all.flatMap fun m => m.items.filterMap fun | .fn d => some [d.name,m.name ++ "." ++ d.name] | _ => none).flatten
theorem fnNamed {all : List Module} {mod d} (h : mod ∈ all) (i : .fn d ∈ mod.items) {x}
    (n : x = d.name ∨ x = mod.name ++ "." ++ d.name) : x ∈ fnNames all :=
  List.mem_eraseDups.mpr (List.mem_flatten.mpr ⟨[d.name,mod.name ++ "." ++ d.name],List.mem_flatMap.mpr ⟨mod,h,List.mem_filterMap.mpr ⟨_,i,rfl⟩⟩,by simpa using n⟩)

/-- What `certify` says: the sources `srcs` are the program that the parts `ps` make over the table `L`. -/
structure Certified (L : Sig) (srcs : List Module) (ps : List Piece) : Prop where
  declared : Declared L
  closed : L.holes = []
  program : Program L (marksOf ps) srcs (Joined ps)

/-- Check the declarations and readings for the parts linked in `l`. -/
def certifyWith (H : Piece → Hints) (l : Kernel) (ps : List Placing) (srcs : List Module) : Sure (Certified l.fams.sig srcs (ps.map (·.piece))) := do
  let pieces := ps.map (·.piece)
  let L := l.fams.sig
  let ⟨whole⟩ ← sure (l.module.items.all (·.body.isSome) = true)
  have z : l.module.scope.ctx = [] := by rw [l.module.eq]; exact OneContext.wholeCtx (List.all_eq_true.mp whole)
  have D := l.log.tabled.table.1
  have full := l.log.tabled.table.2.closed
  let ⟨here⟩ ← every (P := fun p : Placing => ∀ m v, Views p.mods p.world m v → Here L (marksOf pieces) Plain p.piece.map v (startOf p.world)) ps fun p mem => do
    let v := viewOf p.mods p.world default [] false
    let ⟨G⟩ ← ground? p.own p.holes v p.world.env.kernel fun _ => rfl
    let ⟨_,F⟩ ← fitAddresses? p v p.world.env.kernel l z
    let ⟨M⟩ ← marked? pieces p.piece (List.mem_map_of_mem mem) v rfl
    some ⟨fun _ _ ⟨mod,_,_,tps,law,owner,e⟩ => by
      subst e
      exact Ground.here (v := viewOf p.mods p.world mod tps law owner) (Ground.view G) ⟨F.given,F.alike,F.apart,F.types⟩ D full ⟨M.names,M.same,M.once,M.eq,M.data,M.known⟩ rfl⟩
  let eqs := eqsOf pieces
  let ⟨names⟩ ← every (P := fun p : Piece => ∀ x ∈ fnNames p.mods, (x == "refl") = false ∧ isUpper x = false) pieces fun p _ => every _ fun _ _ => sure _
  let ⟨told⟩ ← every (P := fun p : Piece => ∀ mod ∈ p.mods, ∀ x ∈ fnNames p.mods, ∀ q ∈ p.world.fns, ∀ f, q.2.state = .done f → named (viewOf p.mods p.world mod [] false) x q.1 = true →
      ∀ m' g b, Meaning.body srcs mod.name x = some (m',g) → g.body = some b → Told L pieces p f m' g b) pieces fun p mp => every _ fun mod _ =>
    every _ fun x _ => every _ fun (key,e) mem => if n : named (viewOf p.mods p.world mod [] false) x key = true then match st : e.state with
      | .pending | .busy => some ⟨fun _ h => by cases h⟩
      | .done f => match Meaning.body srcs mod.name x with
        | none => some ⟨fun _ _ _ _ _ _ h => by cases h⟩
        | some (m',g) => match r : g.body with
          | none => some ⟨fun _ _ _ _ _ _ h k => by cases h; rw [r] at k; cases k⟩
          | some b => do
            let ⟨t⟩ ← told? H L pieces eqs eqsMark p mp key e mem f st m' g b
            some ⟨fun _ h _ _ _ _ k l => by cases h; cases k; rw [r] at l; cases l; exact t⟩
      else some ⟨fun _ _ h => (n h).elim⟩
  some ⟨D,full,.join (fun q mq m v vw => by
      obtain ⟨p,mp,rfl⟩ := List.mem_map.mp mq
      exact here p mp m v vw)
    (fun p mp m v x f ⟨mod,_,_,tps,law,owner,e⟩ ⟨_,_,_,_,o,_⟩ => by
      subst e
      obtain ⟨n,h,i,r⟩ := ownerMem o
      exact names p mp _ (fnNamed h i r))
    (fun p mp m v x f m' g b ⟨mod,h,n,tps,law,owner,e⟩ nm hb db => by
      subst e; subst n
      have nm' : Names (viewOf p.mods p.world mod [] false) _ _ := nm
      obtain ⟨_,_,key,e,o,mem,st,k⟩ := nm'
      obtain ⟨n,h',i,r⟩ := ownerMem o
      refine told p mp mod h _ (fnNamed h' i r) (key,e) mem _ st ?_ _ _ _ hb db
      unfold named
      rw [o]
      dsimp only
      split at k <;> rename_i z
      · rw [ite_eq_left z]; exact beq_iff_eq.mpr k
      · rw [ite_eq_right z]; exact k)⟩

/-- Extract each table once at the boundary. -/
def certify (l : Kernel) (ps : List Placing) (srcs : List Module) :=
  certifyWith (fun p => p.world.hints) l ps srcs

/-! ### One function of a program -/

/-- The function that `x` means in the module `m`, in a part that saw it. -/
def meant? (ps : List Piece) (m x : String) : Option {r : Piece × FnInfo // ∃ v, Joined ps r.1.map (startOf r.1.world) m v ∧ Names v x r.2} :=
  let rec go : (qs : List Piece) → (∀ q ∈ qs, q ∈ ps) → Option {r : Piece × FnInfo // ∃ v, Joined ps r.1.map (startOf r.1.world) m v ∧ Names v x r.2}
    | [],_ => none
    | p::qs,sub =>
      let here : Option {r : Piece × FnInfo // ∃ v, Joined ps r.1.map (startOf r.1.world) m v ∧ Names v x r.2} := match q : p.mods.find? (·.name == m) with
        | none => none
        | some mod =>
          let v := viewOf p.mods p.world mod [] false
          match o : ownerOf v x with
          | none => none
          | some (m',d) => match h : p.world.fns.find? fun p => p.1 == baseOf v m' d with
            | none => none
            | some (key,e) => match st : e.state with
              | .done f => if t : d.tparams.isEmpty = true then
                  some ⟨(p,f),v,⟨p,sub p (.head _),rfl,rfl,mod,List.mem_of_find?_eq_some q,eq_of_beq (List.find?_some (p := fun n : Module => n.name == m) q),_,_,_,rfl⟩,
                    m',d,key,e,o,List.mem_of_find?_eq_some h,st,by rw [ite_eq_left t]; exact eq_of_beq (List.find?_some (p := fun p : String × FnEntry => p.1 == baseOf v m' d) h)⟩
                else none
              | _ => none
      match here with
      | some r => some r
      | none => go qs fun x m => sub x (.tail _ m)
  go ps fun _ h => h

/-! ### The parts of a program

Nothing here has to be right: `certify` looks at all that it returns. In the
linked kernel an unknown type keeps its name, and stands for what fills it. -/

/-- The first arguments of a family, with every entry in its place. They have the families of the kernel already. -/
def Needs.placed (globs : Std.HashMap String Stored) (f : Needs) : Needs :=
  let go := fun (t : Expr) =>
    let t := (SigMap.mk (fun k => {name := k}) fun k => ((globs.get? k).map (·.term)).getD (.global k)).act t
    (compute t).toOption.getD t
  {f with args := f.args.map go}

/-- A linked part may read each address many times. The cells already
give the substitution at all the positions they cover. -/
private def cellSub (cells : Array OneContext.Cell) (depth : Nat) (sub : Sub) : Sub :=
  fun i => match cells[i]? with
    | some c => (c.at_ depth).1
    | none => sub i

theorem cellSub_eq (d : Kernel) :
    cellSub d.module.known.cells.toArray d.module.known.depth d.module.scope.sub = d.module.scope.sub := by
  funext i
  simp only [cellSub,List.getElem?_toArray]
  cases h : d.module.known.cells[i]? with
  | none => rfl
  | some c => exact (d.module.known.typed _ _ h).2.1.symm

private def placingSub (d : Kernel) (mods : List Module) (n : Nat) :
    {s : Sub // s = d.module.scope.sub} :=
  if n ≥ 256 && mods.any (·.of.isSome) then ⟨_,cellSub_eq d⟩ else ⟨_,rfl⟩

/-- Read both sides of a member comparison through the same cells as placing. -/
def placedCells (d : Kernel) (mods : List Module) : {f // f = cell? d} :=
  let sub := placingSub d mods d.module.items.length
  ⟨cellUsing? d sub,by rw [show sub = ⟨_,rfl⟩ from Subtype.ext sub.property]; rfl⟩

/-- The names of a part. An unknown type is `λ i. ?H i`. -/
def placing (mods : List Module) (built : World) (l : Kernel) (names : Renaming) : Placing :=
  let d := built.env.kernel
  let world := {built with defs := running built}
  let n := d.module.items.length
  let at_ : Std.HashMap Nat String := d.level.fold (fun m k i => m.insert (n-1-i) k) {}
  let open_ := d.module.items.zipIdx.filterMap fun (x,i) => if x.body.isNone then at_.get? i else none
  let indices := fun k => if d.needs.contains k then none else (built.env.families.lookup k).map fun f => f.2.indices.length
  let holes := open_.map fun k => match indices k with
    | some n => (List.range n).foldr (fun _ t => .lam .many .index (.univ 0) t) (.fam ("?" ++ k) ((List.range n).reverse.map .var))
    | none => .global k
  let sub := placingSub d mods n
  let final : {s : Sub // s = l.module.scope.sub} := ⟨l.module.scope.sub,rfl⟩
  let globs := d.level.fold (fun m k i => match d.module.known.cells[n-1-i]? with
    | some _ => m.insert k (if holes.isEmpty then stored d sub (n-1-i) else openedEntry d holes (n-1-i))
    | none => m) {}
  let linked := fun (k : String) => (l.level.get? k).map fun i => stored l final (l.module.items.length-1-i)
  let rec body : Nat → Expr → Expr | n+1,.lam _ _ _ t => body n t | _,t => (compute t).toOption.getD t
  let fill := open_.foldl (fun (t : Terms) k => match indices k with
    | some n => match (linked k).map (fun x => body n x.term) with
      | some (.fam g xs) => {t with fams := t.fams.insert ("?" ++ k) ⟨g,xs.take (xs.length-n),
          ((l.fams.sig.find g).map fun f => f.shape.indices.take (xs.length-n)).getD []⟩}
      | _ => t
    | none => match linked (names.consts.getD k k) with
      | some x => {t with globs := t.globs.insert k x}
      | none => t) {}
  {mods, world, own := ⟨d.needs.map fun _ => Needs.placed globs,globs⟩, holes, fill, values := open_.map fun k => if (indices k).isSome then k else names.consts.getD k k}

/-- A program as one part without holes. -/
def wholeOf (all : List Module) (b : World) : List Placing := [placing all b b.env.kernel {}]
/-- The parts that `build` links, and the linked world. What fills a hole with
type parameters is made while linking, at types that only the user of the hole
has. The linked world is then one more part, for the modules that fill the hole. -/
def placedParts (all : List Module) : Err (World × List Placing) := do
  let parts ← splitParts all
  let specs := parts.filterMap (·.spec)
  if specs.isEmpty then
    let some p := parts.head? | throw "no modules"
    return (p.world,wholeOf all p.world)
  let parts ← order specs (parts.length+1) parts []
  let (w,placed) ← link parts
  let made := fun k => parts.any fun p => p.world.fns.any fun (x,e) => x == k && (e.state matches .done _)
  let late := parts.filter fun p => p.spec.any fun s => placed.any fun q => q.names.consts.toList.any fun (k,x) => k != x && k.contains '[' && k.startsWith (s ++ ".") && !made x
  return (w,placed.map (fun p => placing p.part.modules p.part.world w.env.kernel p.names) ++ late.map fun p => placing p.modules w w.env.kernel {})
#print axioms certifyWith
#print axioms certify
end Surface.Reread
