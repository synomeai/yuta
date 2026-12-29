import Yuta.Surface.ReadIndex
import Yuta.Surface.Link
import Yuta.Kernel.UK2.Sharing

/-! 宣言が参照する大域名を、出現順に値または未定義と組にする。
展開は見つけた値に再帰しない。値の中の変更は値そのものの比較で拾う。 -/
namespace Surface.Reread.BodyTable
open UK2

-- Count leaves, so a long unary spine alone never triggers interning.
-- Stop when the unboxed counter reaches zero.
mutual
private def probe (b : UInt32) (t : @& Expr) : UInt32 :=
  if b == 0 then 0 else
  match t with
  | .var _ | .global _ | .univ _ => b - 1
  | .pi _ _ a t | .lam _ _ a t | .sigma _ _ a t | .app a t => probe (probe b a) t
  | .pack a x y | .split a x y => probe (probe (probe b a) x) y
  | .fam _ [x] | .intro _ _ [x] => probe b x
  | .fam _ xs | .intro _ _ xs => probeList b xs
  | .elim _ _ m bs x => probe (probeList (probe b m) bs) x
private def probeList (b : UInt32) (xs : @& List Expr) : UInt32 :=
  if b == 0 then 0 else
  match xs with
  | [] => b - 1
  | [x] => probe b x
  | x::xs => probeList (probe b x) xs
end

-- Only the choice of comparison may depend on ownership. Ignore the root
-- itself, since the caller already holds it.
private def Hint := Quot (fun _ _ : Bool => True)
private def hint (b : Bool) : Hint := Quot.mk _ b
private instance : Subsingleton Hint where
  allEq := by
    intro x y
    induction x using Quot.ind
    induction y using Quot.ind
    exact Quot.sound trivial

@[inline] private def choose {α : Type} [Subsingleton α] (h : Hint) (f : Bool → α) :=
  Quot.lift f (fun _ _ _ => Subsingleton.elim ..) h

@[inline] private def more (h : Hint) (k : Unit → Hint) :=
  choose h fun found => if found then h else k ()

mutual
private def below (root : Bool) (t : @& Expr) : Hint :=
  if t matches .var _ | .univ _ | .global _ then hint false else
  withIsExclusive t (fun own =>
    if !root && !own then hint true else
    match t with
    | .pi _ _ a t | .lam _ _ a t | .sigma _ _ a t | .app a t =>
      more (below false a) fun _ => below false t
    | .pack a x y | .split a x y =>
      more (below false a) fun _ => more (below false x) fun _ => below false y
    | .fam _ xs | .intro _ _ xs => belowList xs
    | .elim _ _ m bs x =>
      more (below false m) fun _ => more (belowList bs) fun _ => below false x
    | _ => hint false) (by exact Subsingleton.elim ..)
private def belowList (xs : @& List Expr) : Hint :=
  match xs with
  | [] => hint false
  | x::xs => more (below false x) fun _ => belowList xs
end

private def compareLarge (a b : @& Expr) : Shared.Result (a == b) :=
  choose (below true a) fun useTable =>
    if useTable then
      ⟨let (x,y) := ShareCommon.shareCommon' (a,b)
       withPtrEq x y (fun _ => x == y) (by intro h; simp [h]),rfl⟩
    else ⟨a == b,rfl⟩

/-- Intern the roots together only for large, shared terms.
Both comparisons return the same Boolean regardless of ownership. -/
private def compareTerms (a b : @& Expr) :=
  withPtrEq a b (fun _ =>
    if probe 16384 a == 0 then (compareLarge a b).val else a == b)
    (by intro h; subst b; simp [Shared.resultEq])

private theorem compareTerms_eq (a b) : compareTerms a b = (a == b) := by
  unfold compareTerms withPtrEq
  simp [Shared.resultEq]

/-- Expanding two copies of a call can leave the same function under
different binders. Compare that child before traversing its body. -/
private def calls (a b : Expr) :=
  match a,b with
  | .lam k m x (.app f u),.lam l n y (.app g v) =>
    k == l && m == n && compareTerms x y && (compareTerms f g && compareTerms u v)
  | _,_ => compareTerms a b

private theorem calls_eq (a b) : calls a b = (a == b) := by
  unfold calls
  split
  · simp only [compareTerms_eq]
    rfl
  · exact compareTerms_eq ..

private def equal (a b : @& Expr) :=
  withPtrEq a b (fun _ => calls a b) (by intro e; simp [calls_eq,e])

private abbrev comparison : BEq Expr := ⟨equal⟩

theorem comparison_eq : instBEqExpr = comparison :=
  congrArg BEq.mk (funext fun a => funext fun b => (calls_eq a b).symm)

attribute [local csimp] comparison_eq

abbrev Defs := List (String × Expr)
abbrev Read := String → Option Expr

mutual
def observe (get : Read) : Expr → List (Option Expr)
  | .global k => [get k]
  | .pi _ _ x y | .lam _ _ x y | .sigma _ _ x y | .app x y => observe get x ++ observe get y
  | .pack x y z | .split x y z => observe get x ++ observe get y ++ observe get z
  | .fam _ xs | .intro _ _ xs => observations get xs
  | .elim _ _ m bs x => observe get m ++ observations get bs ++ observe get x
  | _ => []
def observations (get : Read) : List Expr → List (Option Expr)
  | [] => []
  | x::xs => observe get x ++ observations get xs
end

private theorem lengths (a b : Read) (t : Expr) :
    (observe a t).length = (observe b t).length := by
  induction t using Expr.rec (motive_2 := fun xs =>
    (observations a xs).length = (observations b xs).length) <;>
    simp_all only [observe,observations,List.length_append,List.length_cons]

private theorem manyLengths (a b : Read) (xs : List Expr) :
    (observations a xs).length = (observations b xs).length := by
  induction xs <;> simp_all [observations,lengths a b]

private theorem separate {a b c d : List α} (h : a.length = b.length) :
    a ++ c = b ++ d ↔ a = b ∧ c = d :=
  ⟨fun e => List.append_inj e h,by rintro ⟨rfl,rfl⟩; rfl⟩

theorem expand_eq (a b : Defs) (t : Expr) :
    observe (fun k => a.lookup k) t = observe (fun k => b.lookup k) t → expand a t = expand b t := by
  induction t using Expr.rec (motive_2 := fun xs =>
    observations (fun k => a.lookup k) xs = observations (fun k => b.lookup k) xs → xs.map (expand a) = xs.map (expand b)) <;>
    simp (disch := simp only [List.length_append,lengths (fun k => a.lookup k) (fun k => b.lookup k),
      manyLengths (fun k => a.lookup k) (fun k => b.lookup k)]) only
      [observe,observations,expand,List.map_cons,List.map_nil,List.cons.injEq,separate] at * <;> try grind
  all_goals intro; rw [expand,expand] <;> simp

local instance : DecidableEq Expr := fun x y => decidable_of_iff (x == y) (Expr.eqb_iff x y)

structure Input where
  term : Expr
  actual : Expr
  seen : List (Option Expr)
  deriving DecidableEq

def input (get : Read) (t u : Expr) : Input := ⟨t,u,observe get t⟩

def original (ds : Defs) (_ : String) (t u : Expr) := expand ds t == u

structure Row where
  key : Input
  answer : Bool
  valid : ∀ ds k t u, input (Index.lookup ds).get t u = key → original ds k t u = answer

abbrev Rows := Std.HashMap String Row

def fresh (ds : Defs) (get : Read) (eq : get = (Index.lookup ds).get) (k : String) (t u : Expr) : Row :=
  ⟨input get t u, original ds k t u,by
    intro other name x y h
    simp only [input,Input.mk.injEq,eq] at h
    obtain ⟨rfl,rfl,h⟩ := h
    have rwLookup (xs : Defs) : (Index.lookup xs).get = fun k => xs.lookup k :=
      funext (Index.lookup_eq xs)
    rw [rwLookup,rwLookup] at h
    unfold original
    rw [expand_eq other ds _ h]⟩

def find (rows : Rows) (get : Read) (k : String) (t u : Expr) :
    Option {r : Row // input get t u = r.key} := do
  let r ← rows[k]?
  if h : input get t u = r.key then some ⟨r,h⟩ else none

abbrev Test := Defs → Index.Search (Expr → Expr → Bool)

def plain : Test := fun ds => ⟨original ds⟩

@[noinline] def test (rows : Rows) (ds : Defs) : Index.Search (Expr → Expr → Bool) :=
  let get := Index.lookup ds
  ⟨fun k t u => match find rows get.get k t u with
    | some r => r.val.answer
    | none => original ds k t u⟩

theorem test_eq (rows) : test rows = plain := by
  funext ds
  unfold test plain
  apply congrArg Index.Search.mk
  funext k t u
  split
  · rename_i r _; exact (r.val.valid ds k t u r.property).symm
  · rfl

structure Batch where
  rows : Rows := {}
  hits : Nat := 0
  misses : Nat := 0

/-- 表には直前の一世代だけを置く。記録のない名前も通常の比較を通す。 -/
def prepare (old : Rows) (w : World) : Batch := Id.run do
  let defs := Std.HashMap.ofList w.defs
  let get := Index.lookup w.defs
  let mut batch : Batch := {}
  for e in w.env.globals.reverse do
    let .definition t := e.source | continue
    let some u := defs[e.name]? | continue
    if let some r := find old get.get e.name t u then
      batch := {batch with rows := batch.rows.insert e.name r.val, hits := batch.hits+1}
    else
      let r := fresh w.defs get.get rfl e.name t u
      batch := {batch with rows := batch.rows.insert e.name r, misses := batch.misses+1}
  return batch

#print axioms expand_eq
#print axioms test_eq
end Surface.Reread.BodyTable
