import Yuta.Surface.ImportIndex
import Std.Data.HashMap
import Yuta.Surface.BodyTable
import Yuta.Surface.FactIndex
import Yuta.Surface.SyntaxEq
import Yuta.Kernel.UK3.Similar
import Yuta.Kernel.OneContext.Erase

/-! Read the source a second time and compare it with what the kernel checked.

The kernel guarantees that the translated laws are proved, not that they are
the laws in the source. So every declaration is read again, directly from its
syntax:

* a type gives the list of its constructors, compared with the kernel family;
* a law or a signature gives a proposition or a type, compared with the
  kernel's;
* a function gives equations, one for each way its matches can go. The
  translated term has to compute to the right side of each one.

Unknown values are fresh constants, not variables, so nothing here moves
between contexts. A stuck match splits the comparison into one for each
constructor. A case that hands a proof of `Z == S(Z)` to an empty `match` cannot
happen, so there is nothing to compare in it. When a function takes its own argument apart, compare the
source body at fresh arguments against a separately type-checked candidate.
No candidate is used to resolve a constructor or to interpret the source. -/
namespace Surface.Reread
open UK2 UK2.Expr Surface
open YutaUsage (Mode)

structure View where
  /-- The declaration instance whose syntax is being read. -/
  owner : String := ""
  w : World
  all : List Module
  mods : List String
  tps : List (String × TRef) := []
  vars : List (String × Expr × Expr) := []
  law : Bool := false
  /-- What each function name stands for, with its place among the globals. -/
  bodies : UK3.Names.Bodies := fun _ => none

/-- What is known of the unknown values. Reading again after a value was opened
makes the same constants under the same names, so `parts`, which name its
fields, are counted apart. -/
structure Case where
  env : UK2.Env
  next : Nat := 0
  parts : Nat := 0
  /-- Original ground equations and their bottom-up transition table.
  Keeping the inputs avoids feeding display terms back into the next graph. -/
  equations : List (Expr × Expr) := []
  facts : List (Expr × Expr) := []

/-- Why a reading stops. -/
inductive Stop where
  | wrong (msg : String)
  | open_ (value type : Expr)
  /-- What is known in this case is contradictory. -/
  | never
  /-- An unknown value does not have this shape. -/
  | impossible

abbrev R := ReaderT View (StateT Case (Except Stop))

def wrong (p : Pos) (m : String) : R α := throw (.wrong s!"{p.show}: {m}")
/-- Every function here is total, by a bound on the nesting. It is far above
what any memory holds, so it never decides anything. -/
def deep : Nat := 2^40
def tooDeep : R α := throw (.wrong "nested too deeply to compare")
def ofE (x : E α) : R α := match x with
  | .ok a => return a
  | .error m => throw (.wrong m)

/-- The body of a branch that does not use its `n` fields, apart from the types
written in it. -/
def ignores : Nat → Expr → Option Expr
  | 0,t => some t
  | n+1,.lam _ _ _ t =>
    let u := subst [.univ 0] t
    if OneContext.Many.erase t == lift 1 (OneContext.Many.erase u) then ignores n u else none
  | _,_ => none

/-- Moving a value along an equation does not change it: a proof without
unknowns always computes to `refl`. So a move along a proof that is still
unknown is dropped, also under a binder (`OneContext.Moves`). A branch that
uses the index of `refl` is not a move and stays. -/
def unmoved (t : Expr) : Expr :=
  match t with
  | .pi k b a t => .pi k b (unmoved a) (unmoved t)
  | .lam k b a t => .lam k b (unmoved a) (unmoved t)
  | .sigma b c a t => .sigma b c (unmoved a) (unmoved t)
  | .app f x => .app (unmoved f) (unmoved x)
  | .pack a x y => .pack (unmoved a) (unmoved x) (unmoved y)
  | .split x m b => .split (unmoved x) (unmoved m) (unmoved b)
  | .fam k xs => .fam k (xs.map unmoved)
  | .intro k j xs => .intro k j (xs.map unmoved)
  | .elim k [fields] m [b] x =>
    match if isEq k && fields.all (!·) then ignores fields.length (unmoved b) else none with
    | some t => t
    | none => .elim k [fields] (unmoved m) [unmoved b] (unmoved x)
  | .elim k r m bs x => .elim k r (unmoved m) (bs.map unmoved) (unmoved x)
  | t => t
termination_by t
decreasing_by all_goals first | (simp_wf; omega) | (have := List.sizeOf_lt_of_mem ‹_›; simp_wf; omega)


private def unmovedShared := UK2.Shared.run {
    elim := fun _ k r m bs x =>
      match r,bs with
      | [fields],[b] =>
        match if isEq k && fields.all (!·) then ignores fields.length b else none with
        | some t => t
        | none => .elim k [fields] m [b] x
      | _,_ => .elim k r m bs x
  } (fun _ => unmoved) (by
    intro d t
    cases t <;> rw [unmoved.eq_def] <;> try rfl
    rename_i k r m bs x
    rcases r with _|⟨a,_|⟨b,rs⟩⟩ <;> rcases bs with _|⟨u,_|⟨v,us⟩⟩ <;> rfl) 0

@[csimp] private theorem unmoved_eq : @unmoved = @unmovedShared := by
  funext t; unfold unmovedShared; rw [UK2.Shared.run_eq]

/-- Count nodes, disregarding the lengths of names. -/
def nodes : Expr → Nat
  | .pi _ _ a b | .lam _ _ a b | .sigma _ _ a b | .app a b => 1 + nodes a + nodes b
  | .pack a b c | .split a b c => 1 + nodes a + nodes b + nodes c
  | .intro _ _ xs | .fam _ xs => 1 + (xs.map nodes).sum
  | .elim _ _ m bs x => 1 + nodes m + nodes x + (bs.map nodes).sum
  | _ => 1
termination_by t => t
decreasing_by all_goals first | (simp_wf; omega) | (have := List.sizeOf_lt_of_mem ‹_›; simp_wf; omega)

/- Avoid the intermediate lists of sizes on every pass through the
termination check. -/
mutual
private def count : Expr → Nat
  | .pi _ _ a b | .lam _ _ a b | .sigma _ _ a b | .app a b => 1 + count a + count b
  | .pack a b c | .split a b c => 1 + count a + count b + count c
  | .intro _ _ xs | .fam _ xs => 1 + counts xs
  | .elim _ _ m bs x => 1 + count m + count x + counts bs
  | _ => 1
private def counts : List Expr → Nat
  | [] => 0
  | t::ts => count t + counts ts
end

@[csimp] private theorem nodes_eq : nodes = count := by
  funext t
  induction t using Expr.rec (motive_2 := fun ts => (ts.map nodes).sum = counts ts) with
  | nil => rfl
  | cons => simp only [counts,List.map_cons,List.sum_cons, *]
  | _ => simp only [nodes,count, *]

abbrev Equations := List (Expr × Expr)

/-- A state of the bottom-up tree automaton is a term in its class.
An absent transition builds an ordinary term from the child states. -/
def target (fs : Equations) (t : Expr) := (fs.lookup t).getD t

def layer (f : Expr → Expr) : Expr → Expr
  | .pi k b a t => .pi k b (f a) (f t)
  | .lam k b a t => .lam k b (f a) (f t)
  | .sigma b c a t => .sigma b c (f a) (f t)
  | .app a t => .app (f a) (f t)
  | .pack a x y => .pack (f a) (f x) (f y)
  | .split x m b => .split (f x) (f m) (f b)
  | .fam k xs => .fam k (xs.map f)
  | .intro k i xs => .intro k i (xs.map f)
  | .elim k r m bs x => .elim k r (f m) (bs.map f) (f x)
  | t => t

def canon (fs : Equations) (t : Expr) : Expr :=
  target fs <| match t with
  | .pi k b a u => .pi k b (canon fs a) (canon fs u)
  | .lam k b a u => .lam k b (canon fs a) (canon fs u)
  | .sigma b c a u => .sigma b c (canon fs a) (canon fs u)
  | .app a u => .app (canon fs a) (canon fs u)
  | .pack a x y => .pack (canon fs a) (canon fs x) (canon fs y)
  | .split x m b => .split (canon fs x) (canon fs m) (canon fs b)
  | .fam k xs => .fam k (xs.map (canon fs))
  | .intro k i xs => .intro k i (xs.map (canon fs))
  | .elim k r m bs x => .elim k r (canon fs m) (bs.map (canon fs)) (canon fs x)
  | t => t
termination_by t
decreasing_by all_goals first | (simp_wf; omega) | (have := List.sizeOf_lt_of_mem ‹_›; simp_wf; omega)

theorem canon_layer (fs : Equations) (t : Expr) :
    canon fs t = target fs (layer (canon fs) t) := by
  rw [canon.eq_def]; cases t <;> rfl

@[csimp] theorem canon_eq : @canon = @FactIndex.run := by
  funext fs
  rw [FactIndex.run_eq]
  change canon fs = FactIndex.visit (target fs)
  funext t
  induction t using Expr.rec (motive_2 := fun xs => xs.map (canon fs) = xs.map (FactIndex.visit (target fs))) with
  | nil => rfl
  | cons => simp only [List.map_cons, *]
  | _ => rw [canon_layer, FactIndex.visit.eq_def]; simp only [layer, *]

/-- Did the new computation expose this key? -/
def containsState (s t : Expr) : Bool :=
  s == t || match t with
  | .pi _ _ a b | .lam _ _ a b | .sigma _ _ a b | .app a b => containsState s a || containsState s b
  | .pack a b c | .split a b c => containsState s a || containsState s b || containsState s c
  | .intro _ _ xs | .fam _ xs => xs.any (containsState s)
  | .elim _ _ m bs x => containsState s m || bs.any (containsState s) || containsState s x
  | _ => false
termination_by t
decreasing_by all_goals first | (simp_wf; omega) | (have := List.sizeOf_lt_of_mem ‹_›; simp_wf; omega)

def support (fs : Equations) (v : Expr) := fs.map fun p => containsState p.1 v

/-- Only in the termination argument. No power set is built at runtime. -/
def masks : Nat → List (List Bool)
  | 0 => [[]]
  | n+1 => (masks n).map (false :: ·) ++ (masks n).map (true :: ·)

def remaining (fs : Equations) : List (List Bool) → List (List Bool)
  | [] => masks fs.length
  | x::xs => (remaining fs xs).erase x

theorem freshMask {fs : Equations} {v seen} (h : support fs v ∉ seen) :
    (remaining fs (support fs v :: seen)).length < (remaining fs seen).length := by
  have mem : support fs v ∈ remaining fs seen := by
    induction seen with
    | nil =>
      rw [remaining]; clear h
      induction fs with
      | nil => simp [support,masks]
      | cons a fs ih =>
        simp only [List.length_cons,masks,List.mem_append, List.mem_map]
        cases q : containsState a.1 v
        · exact .inl ⟨_,ih,by simp [support,q]⟩
        · exact .inr ⟨_,ih,by simp [support,q]⟩
    | cons a seen ih =>
      simp only [List.mem_cons,not_or] at h
      exact (List.mem_erase_of_ne h.1).mpr (ih h.2)
  rw [remaining,List.length_erase_of_mem mem]
  have := List.length_pos_of_mem mem
  omega

/-- Kernel reduction can expose a different set of keys, even when
it grows a term. Between first visits to such sets require strict
descent. This does not complete the combined reduction system. -/
def reduceWith (fs : Equations) (seen : List (List Bool)) (t : Expr) : E Expr := do
  let u := canon fs t
  if u == t then return t
  let v ← compute u
  if v == u || v == t then return u
  if _h : nodes v < nodes t then reduceWith fs seen v else
  if _h : support fs t ∉ seen then reduceWith fs (support fs t :: seen) v else return canon fs v
termination_by ((remaining fs seen).length, nodes t)
decreasing_by
  · exact Prod.Lex.right _ _h
  · exact Prod.Lex.left _ _ (freshMask _h)

def settleAt (facts : Equations) (t : Expr) : E Expr :=
  if facts.isEmpty then .ok t else reduceWith facts [] t

def settleExpanded (facts : Equations) (t : Expr) : E Expr := do
  settleAt facts (← compute (unmoved (← compute t)))

def settleIn (defs : List (String × Expr)) (facts : List (Expr × Expr)) (t : Expr) : E Expr :=
  settleExpanded facts (expand defs t)

/-! The left side of a declaration is fixed before any case is opened.
Only the last part of settling it depends on the equations. -/
namespace Prepared

/-- If every key contains a name, a subtree with no names is constant. -/
private inductive Part (α : Type) where
  | fixed (x : α)
  | change (f : Equations → α)

private def Part.run (fs : Equations) : Part α → α
  | .fixed x => x
  | .change f => f fs

private def combine (f : α → β → γ) : Part α → Part β → Part γ
  | .fixed a, .fixed b => .fixed (f a b)
  | x, y => .change fun fs => f (x.run fs) (y.run fs)

@[simp] private theorem runCombine (f : α → β → γ) (x y fs) :
    (combine f x y).run fs = f (x.run fs) (y.run fs) := by
  cases x <;> cases y <;> rfl

private def transition : Part Expr → Part Expr
  | .fixed t => .fixed t
  | .change f => .change fun fs => target fs (f fs)

private theorem emptyStep (q : Part Expr) : (transition q).run [] = q.run [] := by
  cases q <;> rfl

mutual
private def plan : Expr → Part Expr
  | .global x => .change fun fs => target fs (.global x)
  | .pi k b a t => transition <| combine (.pi k b) (plan a) (plan t)
  | .lam k b a t => transition <| combine (.lam k b) (plan a) (plan t)
  | .sigma b c a t => transition <| combine (.sigma b c) (plan a) (plan t)
  | .app a t => transition <| combine Expr.app (plan a) (plan t)
  | .pack a x y => transition <| combine (fun a p => .pack a p.1 p.2) (plan a) (combine Prod.mk (plan x) (plan y))
  | .split x m t => transition <| combine (fun a p => .split a p.1 p.2) (plan x) (combine Prod.mk (plan m) (plan t))
  | .fam k xs => transition <| combine (fun xs _ => .fam k xs) (plans xs) (.fixed ())
  | .intro k j xs => transition <| combine (fun xs _ => .intro k j xs) (plans xs) (.fixed ())
  | .elim k r m bs x => transition <| combine (fun m p => .elim k r m p.1 p.2) (plan m) (combine Prod.mk (plans bs) (plan x))
  | t => .fixed t
private def plans : List Expr → Part (List Expr)
  | [] => .fixed []
  | t::ts => combine List.cons (plan t) (plans ts)
end

private theorem emptyPlan (t : Expr) : (plan t).run [] = t := by
  induction t using Expr.rec (motive_2 := fun ts => (plans ts).run [] = ts) with
  | nil | global | univ | var => rfl
  | _ => simp only [plan,plans,emptyStep,runCombine, *]

private def hasName (t : Expr) : Bool :=
  match plan t with
  | .fixed _ => false
  | .change _ => true

private theorem miss (h : fs.all (fun p : Expr × Expr => hasName p.1) = true)
    {t} (e : hasName t = false) : target fs t = t := by
  unfold target
  induction fs with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨a,b⟩ := p
    simp only [List.all_cons,Bool.and_eq_true] at h
    have ne : t ≠ a := fun q => by rw [q,h.1] at e; contradiction
    simpa only [List.lookup_cons,beq_eq_false_iff_ne.mpr ne,beq_eq_false_iff_ne.mpr (Ne.symm ne),
      Bool.false_eq_true,ite_false] using ih h.2

private theorem runStep {fs : Equations} (h : fs.all (fun p => hasName p.1) = true)
    (t : Expr) (q : Part Expr) (e : plan t = transition q) :
    (plan t).run fs = target fs (q.run fs) := by
  cases q with
  | change => rw [e]; rfl
  | fixed x =>
    have eq := emptyPlan t
    rw [e] at eq
    change x = t at eq
    subst x
    change (plan t).run fs = target fs t
    rw [miss h (t := t) (by unfold hasName; rw [e]; rfl),e]
    rfl

private theorem runPlan {fs : Equations} (h : fs.all (fun p => hasName p.1) = true) (t : Expr) :
    (plan t).run fs = canon fs t := by
  induction t using Expr.rec (motive_2 := fun ts => (plans ts).run fs = ts.map (canon fs)) with
  | nil => rfl
  | cons => simp only [plans,runCombine,List.map_cons, *]
  | global => rw [canon_layer]; rfl
  | univ | var =>
    rw [canon_layer,miss h (by rfl)]
    rfl
  | _ =>
    rw [canon_layer, runStep h _ _ (by rw [plan])]
    simp only [runCombine,layer, *]

private def applyFacts (t : Expr) (p : Part Expr) (fs : Equations) :=
  if fs.all (fun q => hasName q.1) then p.run fs else canon fs t

/-- Opening a name normally changes the subject of a match. Check that
path before comparing all the branches. A match there is inconclusive. -/
private def focus : Expr → Expr
  | .elim _ _ _ _ x | .split x _ _ | .app x _ => focus x
  | t => t

private def unchanged (u t : Expr) : Bool :=
  match focus t with
  | .global k => focus u == .global k && u == t
  | _ => u == t

private theorem unchanged_eq (u t : Expr) : unchanged u t = (u == t) := by
  by_cases h : u = t
  · subst u; unfold unchanged; split <;> simp_all
  · unfold unchanged; split <;> simp [h]

/-- Cache just the first transition and the size of its input. Subsequent
transitions still use the ordinary termination test, including its masks. -/
private def reduce (t : Expr) (size : Thunk Nat) (p : Thunk (Part Expr)) (fs : Equations) : E Expr := do
  if fs.isEmpty then return t
  let u := applyFacts t p.get fs
  if unchanged u t then return t
  let v ← compute u
  if v == u || v == t then return u
  if nodes v < size.get then reduceWith fs [] v else reduceWith fs [support fs t] v

/-- Store data, so the compiler cannot move preparation under the
function taking the next branch's facts by eta-expansion. -/
private structure ReadyTerm where
  term : Expr
  size : Thunk Nat
  parts : Thunk (Part Expr)

private def prepare (defs : List (String × Expr)) (t : Expr) : E ReadyTerm := do
  let u ← compute (unmoved (← compute (expand defs t)))
  return ⟨u,Thunk.mk fun _ => nodes u,Thunk.mk fun _ => plan u⟩

private def run (left : E ReadyTerm) (fs : Equations) : E Expr := do
  let u ← left
  reduce u.term u.size u.parts fs

private theorem reduce_eq (t : Expr) (fs : Equations) :
    reduce t (Thunk.mk fun _ => nodes t) (Thunk.mk fun _ => plan t) fs = settleAt fs t := by
  have h : applyFacts t (plan t) fs = canon fs t := by
    unfold applyFacts; split
    · exact runPlan ‹_› _
    · rfl
  unfold reduce settleAt
  simp only [Thunk.get,h,unchanged_eq]
  split
  · rfl
  rw [reduceWith]
  simp only [List.not_mem_nil,not_false_eq_true,dite_true]
  rfl

private theorem prepare_eq (defs t fs) : run (prepare defs t) fs = settleIn defs fs t := by
  unfold run prepare settleIn settleExpanded
  cases h : compute (expand defs t) with
  | error => rfl
  | ok u =>
    simp only [bind,Except.bind]
    cases compute (unmoved u) with
    | error => rfl
    | ok => exact reduce_eq _ _

end Prepared

def settle (t : Expr) : R Expr := do ofE (settleIn (← read).w.defs (← get).facts t)

def known (x : String) (a : Expr) : R Expr := do
  modify fun s => {s with env := {s.env with globals := ⟨x,⟨reuse,a⟩,.external⟩ :: s.env.globals}}
  return .global x

def freshName (n : Nat) : String := "$" ++ toString n
def fresh (a : Expr) : R Expr := do
  let n := (← get).next
  modify fun s => {s with next := n+1}
  known (freshName n) a

def partName (n : Nat) : String := "$part" ++ toString n
/-- A field of a value that was opened. -/
def part (a : Expr) : R Expr := do
  let n := (← get).parts
  modify fun s => {s with parts := n+1}
  known (partName n) a

/-- Request the shapes of a neutral value. -/
def openUp (v a : Expr) : R α := throw (.open_ v a)

/-- `t` under one new binder that stands for the constant `c`. -/
def bindIn (c t : Expr) : R Expr := do
  return replace (lift 1 c) (.var 0) 0 (lift 1 t)

/-! Types -/

def fillerOf (v : View) (m : String) (has : Module → Bool) : Option Module :=
  v.all.find? fun n => n.of == some m && v.w.fillers.contains (m,n.name) && has n

/-- The declaration that a type name means here, and the key it has after the
holes are filled. -/
def typeNamed (x : String) : R (Option (DataDecl × String)) := do
  let v ← read
  for m in v.mods do
    let some mod := v.all.find? (·.name == m) | continue
    if let some (.data d) := itemOf mod x then
      let by_ := if d.ctors.isSome then none else fillerOf v m fun n => itemOf n d.name matches some (.data _)
      return some (d,(by_.map (·.name)).getD m ++ "." ++ d.name)
  return none

/-- Where a function name is declared. -/
def ownerOf (v : View) (x : String) : Option (String × FnDecl) :=
  v.mods.findSome? fun m => (v.all.find? (·.name == m)).bind fun mod =>
    match itemOf mod x with
    | some (.fn d) => some (m,d)
    | _ => none

/-- What a function of `m` is called after the holes are filled. -/
def baseOf (v : View) (m : String) (d : FnDecl) : String :=
  let by_ := if d.body.isSome then none else fillerOf v m fun n => itemOf n d.name matches some (.fn _)
  (by_.map (·.name)).getD m ++ "." ++ d.name

/-- The type that has a constructor of this name. -/
def makerOf (v : View) (c : String) : Option String :=
  v.mods.findSome? fun m => (v.all.find? (·.name == m)).bind fun mod =>
    mod.items.findSome? fun
      | .data d => if (d.ctors.getD []).any (·.name == c) then some (m ++ "." ++ d.name) else none
      | _ => none

/-- A function whose type is known. -/
def doneOf (v : View) (key : String) : Option FnInfo :=
  match v.w.fns.lookup key with
  | some {state := .done f, ..} => some f
  | _ => none

def instNamed (p : Pos) (t : TRef) : R Inst := do
  let some i := (← read).w.insts.find? (·.ref == t) | wrong p s!"{t.show false} was not translated"
  return i

/-- Whether a type, as written here, is information. -/
def refIsInfo (p : Pos) : TRef → R Bool
  | .pair b c x y => return (b == .index || (← refIsInfo p x)) && (c == .index || (← refIsInfo p y))
  | .fn once .. => return !once
  | t => do
    let i ← instNamed p t
    let v ← read
    -- A `type` hole hides that data fills it.
    let hides := fun (m : Module) => match itemOf m (short t.key) with
      | some (.data d) => !d.info && d.ctors.isNone && v.w.fillers.contains (m.name,i.owner)
      | _ => false
    return i.info && (v.mods.contains i.owner || !v.all.any hides)

def isInfo (fuel : Nat) (e : Syn) : R Bool :=
  match fuel with
  | 0 => tooDeep
  | fuel+1 => do
  match e with
  | .same .. => return true
  | .tuple _ a t =>
    -- As in `refIsInfo`: a part that is only an index does not count.
    if a.usage == some .index then isInfo fuel t else
    return (← (a.ty.map (isInfo fuel)).getD (return true)) && (← isInfo fuel t)
  | .arrow _ once .. => return !once
  | .call _ f _ => isInfo fuel f
  | .name _ x _ =>
    if let some t := (← read).tps.lookup x then return ← refIsInfo e.pos t
    return ((← typeNamed x).map (·.1.info)).getD false
  | _ => return false

def modeOf (u : Option Mode) (e : Syn) (law : Bool) : R Mode := do
  if let some m := u then return m
  if ← isInfo deep e then return reuse
  return if law then .index else lin

/-- The closed type that an argument in brackets names. -/
def refOf (fuel : Nat) (e : Syn) : R (Option TRef) :=
  match fuel with
  | 0 => tooDeep
  | fuel+1 => do
  let given := fun (t : Syn) => do
    let some r ← refOf fuel t | wrong t.pos "expected a type"
    return r
  let one := fun (a : Param) (rest : Syn) => do
    let some t := a.ty | wrong a.pos "missing type"
    if rest.dependsOn a.name then wrong a.pos "a type argument depends on a value"
    return (← modeOf a.usage t false,← given t)
  match e with
  | .name _ x ts =>
    if let some t := (← read).tps.lookup x then return some t
    let some (_,key) ← typeNamed x | return none
    return some (.mk key (← ts.mapM given))
  | .tuple _ a t =>
    let (m,x) ← one a t
    return some (.pair m (← modeOf none t false) x (← given t))
  | .arrow p once (a::ps) t =>
    let rest := if ps.isEmpty then t else .arrow p false ps t
    let (m,x) ← one a rest
    let inner ← given rest
    -- After a single-use argument the rest of the function is single-use.
    let tight := fun
      | .fn _ n y z => TRef.fn true n y z
      | t => t
    return some (.fn once m x (if !ps.isEmpty && (once || !YutaUsage.unrestricted m) then tight inner else inner))
  | _ => return none

/-- Equality at the last of `types`, each of which may depend on the values of
the earlier ones: two values of it, and `refl` for a value and itself. -/
def equalityShape (types : List Expr) (last : Expr) : Family :=
  ⟨types ++ [lift 1 last],[⟨types.map fun t => .stored ⟨.index,t⟩,
    ((List.range (types.length-1)).reverse.map fun i => .var (i+1)) ++ [.var 0,.var 0]⟩]⟩

/-- The type `a` as the last one of a row of types, with the values of the earlier
ones: a family after its indices, any other type alone. -/
def rowOf (a : Expr) : R (List Expr × List Expr) := do
  match a with
  | .fam k ix =>
    if ix.any isSort then pure ([],[a]) else
    let f ← ofE (family (← get).env k)
    pure (ix,f.indices ++ [.fam k ((List.range ix.length).reverse.map .var)])
  | _ => pure ([],[a])

/-- The kernel family that means equality at a type: two sides and the single
constructor `refl`, whose sides are the same. -/
def equalityAt (p : Pos) (a : Expr) : R (String × List Expr) := do
  let (ix,types) ← rowOf a
  let some (k,_) := (← get).env.families.reverse.find? fun (k,_,f) => isEq k && f == equalityShape types (types.getLast?.getD default)
    | wrong p "no equality was translated at this type"
  return (k,ix)

/-! Terms -/

def within (vars : List (String × Expr × Expr)) (x : R α) : R α :=
  withReader (fun v => {v with vars := vars ++ v.vars}) x

/-- The answer of `x`, if what it reads is right. -/
def attempt (x : R α) : R (Option α) := do
  try some <$> x catch
    | .wrong _ => pure none
    | s => throw s

/-- The answer of `x`, or that of `y` if what `x` reads is wrong. -/
def orElse (x y : R α) : R α := do
  try x catch
    | .wrong _ => y
    | s => throw s

/-- What `f` makes of those that it accepts. -/
def fitting (xs : List α) (f : α → R β) : R (List β) := do
  match xs with
  | [] => return []
  | x::xs =>
    let r ← attempt (f x)
    return r.toList ++ (← fitting xs f)

/-- Two parts of a program may each have made a function at one type. -/
def distinct : List (Expr × Expr) → List (Expr × Expr) → R (List (Expr × Expr))
  | [],seen => return seen
  | (t,a)::rest,seen => do
    let known ← seen.anyM fun (u,_) => do return (← settle u) == (← settle t)
    distinct rest (if known then seen else seen ++ [(t,a)])

/-- Whether `v` can be opened outside the binder of `c`: a constant that was
there before, at its own type. Any other value may have the type `a` only where
the binder has an argument. -/
def opens (c v a : Expr) : R Bool := do
  match v with
  | .global x =>
    if c == v then pure false else
    match (← get).env.globals.find? fun g => g.name == x && g.source matches .external with
    | some g => pure ((← settle g.binding.ty) == a)
    | none => pure false
  | _ => pure false

/-- The result is checked while the private names are still visible.
    Neither those names nor their external entries escape to the caller.
    The enclosing handler checks an open request with opens in the old case. -/
def leaveBinder (x : R α) : R α := fun v c =>
  match x v c with
  | .ok (r,_) => .ok (r,c)
  | .error e => .error e

/-- Only requests for names already in scope may cross a binder. -/
def below (c : Expr) (x : R Expr) : R Expr := do
  try leaveBinder x
  catch
    | .open_ v a => do
      if ← opens c v a then throw (.open_ v a)
      throw (.wrong "a match in this type cannot be compared")
    | .never => throw (.wrong "a case that cannot happen has no value in a type")
    | s => throw s

/-- The equality that `a` is: its family, the indices of its type and its two sides. -/
def equation (p : Pos) (m : String) (a : Expr) : R (String × List Expr × Expr × Expr) := do
  let .fam k all ← settle a | wrong p m
  let (true,y::x::ix) := (isEq k,all.reverse) | wrong p m
  let _ ← ofE (family (← get).env k)
  return (k,ix.reverse,x,y)

/-! Cases -/

namespace Ground

/-- Terms in equations are ground (the local names are constants).
The pool contains even the intermediate nodes of nested applications. -/
def collect (seen : List Expr) (t : Expr) : List Expr :=
  if seen.contains t then seen else
  let acc := t :: seen
  match t with
  | .pi _ _ a b | .lam _ _ a b | .sigma _ _ a b | .app a b => collect (collect acc a) b
  | .pack a b c | .split a b c => collect (collect (collect acc a) b) c
  | .fam _ xs | .intro _ _ xs => xs.foldl collect acc
  | .elim _ _ m bs x => collect (bs.foldl collect (collect acc m)) x
  | _ => acc
termination_by t
decreasing_by all_goals first | (simp_wf; omega) | (have := List.sizeOf_lt_of_mem ‹_›; simp_wf; omega)

def pool (fs : Equations) : List Expr :=
  (fs.foldl (fun ts (a,b) => collect (collect ts a) b) []).reverse

/-- Prefer states whose outer form can be inspected. This is a choice of
display name only. Edges are looked up once, never followed recursively. -/
def rank : Expr → Nat
  | .intro .. | .pack .. | .lam .. | .pi .. | .sigma .. | .fam .. => 0
  | .global _ => 1
  | _ => 2

def redirect (r : Equations) (a b : Expr) : Equations :=
  (a,b) :: r.map fun (t,u) => (t,if u == a then b else u)

def join (r : Equations) (p : Expr × Expr) : Equations :=
  let a := target r p.1
  let b := target r p.2
  if a == b then r else
  if rank a < rank b then redirect r b a else redirect r a b

def edges (ts : List Expr) (r : Equations) : Equations :=
  ts.map fun t => (layer (target r) t,target r t)

/-- Two transitions with the same input, or two constructors in the
same class. The latter also give equations between corresponding fields. -/
def consequences (p q : Expr × Expr) : Equations :=
  if p.1 == q.1 then [(p.2,q.2)] else
  if p.2 != q.2 then [] else
  match p.1,q.1 with
  | .intro _ _ xs,.intro _ _ ys => xs.zip ys
  | _,_ => []

/-- A pair of identity transitions cannot force a union. -/
def pending (fs : Equations) : Option (Expr × Expr) :=
  (fs.filter (fun p => p.1 != p.2)).findSome? fun p =>
    fs.findSome? fun q => (consequences p q).find? fun (x,y) => x != y

/-- Each union removes one distinct state of the finite subterm pool. -/
def close (ts : List Expr) (r : Equations) : List Expr → Equations
  | [] => r
  | _::rest =>
    match pending (edges ts r) with
    | none => r
    | some p => close ts (join r p) rest

def transitionTable (ts : List Expr) (r : Equations) : Equations :=
  (edges ts r).filter fun p => p.1 != p.2

def clash : Expr × Expr → Bool
  | (.intro _ i _, .intro _ j _) => i != j
  | _ => false

def model (table fs : Equations) :=
  fs.all fun (x,y) => canon table x == canon table y

/-- A table of constructor assignments often already is a model. -/
def direct (fs : Equations) :=
  fs.all (fun p => !(p.1 matches .intro ..)) && model fs fs

def compile (fs : Equations) : Option Equations :=
  let ts := pool fs
  let r := close ts (fs.foldl join []) ts
  if r.any clash then none else some (transitionTable ts r)

/-- Check the defining equations of the finite algebra. This certificate
also suffices for contexts that were not in the original subterm pool. -/
def solve (fs : Equations) : Except Stop Equations :=
  if direct fs then .ok fs else
  match compile fs with
  | none => .error .impossible
  | some table =>
    if model table fs && model table table then .ok table else .error (.wrong "invalid case congruence")

end Ground

def learn (x y : Expr) : R Unit := fun _ s =>
  let equations := (x,y)::s.equations
  match Ground.solve equations with
  | .error e => .error e
  | .ok fs => .ok ((),{s with equations, facts := fs})

def openedAt (facts : Equations) (t : Expr) : Expr :=
  if facts.isEmpty then t else canon facts t

/-- Learn what two equal indices say about unknown values. `false` when they
cannot be equal. -/
def agree (fuel : Nat) (a b : Expr) : R Bool :=
  match fuel with
  | 0 => tooDeep
  | fuel+1 => do
  let a ← settle a
  let b ← settle b
  if a == b then return true
  match a,b with
  | .intro _ i xs,.intro _ j ys =>
    if i != j || xs.length != ys.length then return false
    (xs.zip ys).allM fun (x,y) => agree fuel x y
  | .intro ..,_ => learn b a; return true
  | _,_ => learn a b; return true

/-- New constants for the fields of a constructor, the last one first. -/
def partsOf (k : String) : List Field → List Expr → R (List Expr)
  | [],seen => return seen
  | f::fs,seen => do
    let x ← part (subst seen (f.binding k).ty)
    partsOf k fs (x::seen)

/-- The case where `v`, of the type `k ix`, has constructor `j`. -/
def shapeOf (v : Expr) (k : String) (ix : List Expr) (row : Row) (j : Nat) : R Unit := do
  let seen ← partsOf k row.fields []
  if ← (ix.zip row.result).allM fun (i,r) => agree deep i (subst seen r) then learn (← settle v) (.intro k j seen.reverse)
  else throw .impossible

/-- Every shape that an unknown value can have, each as its own case. -/
def shapes (v a : Expr) : R (List (R Unit)) := do
  match a with
  | .sigma b c s t =>
    return [do
      let x ← part s
      let y ← part (subst [x] t)
      learn v (.pack (.sigma b c s t) x y)]
  | .fam k ix =>
    let f ← ofE (family (← get).env k)
    if isEq k then return f.rows.zipIdx.map fun (row,j) => shapeOf v k ix row j
    let some inst := (← read).w.instOf k ix | throw (.wrong "match on another type")
    if inst.opaque_ then throw (.wrong "match on a type without known constructors")
    return f.rows.zipIdx.filterMap fun (row,j) =>
      if !inst.ctors.any (·.2 == j) then none else some (shapeOf v k ix row j)
  | _ => throw (.wrong "match on another type")

/-- Compare in every case. The state holds what is known about the case, and is
the same afterwards. -/
def everywhere (n : Nat) (x : R Unit) : R Unit := fun v start => do
  match x v start with
  | .ok _ | .error (.never) => return ((),start)
  | .error (.wrong m) => throw (.wrong m)
  | .error .impossible => throw .impossible
  | .error (.open_ t a) =>
    match n with
    | 0 => throw (.wrong "too many nested cases to compare")
    | m+1 =>
      let (cases,_) ← shapes t a v start
      cases.forM fun shape => match shape v start with
        | .error .impossible => return
        | .error s => throw s
        | .ok (_,s) => do let _ ← everywhere m x v {s with next := start.next}
      return ((),start)

/-- How many steps to compare by names, before both sides are unfolded. -/
private def steps : Nat := 1000

-- Keep the ordinary borrowed structural test in the inner lookup loop.
-- Compare complete normal forms with sharing.
attribute [local csimp] UK2.Shared.comparison_eq

/-- Whether two terms are equal by their names, without unfolding all of them.
Unfolding every name can make a term that no memory holds, so this comes first.
A yes is what full normal forms would say (`UK3.Names.similarTells`); a no says
nothing. -/
def byName (bodies : UK3.Names.Bodies) (l r : Expr) : Bool := (UK3.Names.similar bodies 400 l r steps).1

/-! Comparisons use names first, to avoid expanding large programs. -/

def look (bodies : UK3.Names.Bodies) (defs : List (String × Expr)) (facts : List (Expr × Expr))
    (l r : Expr) : E (Bool × Expr × Expr) := do
  let opened := openedAt (facts.filter (·.1 matches .global _))
  if byName bodies (opened l) (opened r) then return (true,l,r)
  let l ← settleIn defs facts l
  let r ← settleIn defs facts r
  return (l == r,l,r)


def equal (fuel : Nat) (l r : Expr) : R Bool :=
  match fuel with
  | 0 => tooDeep
  | _+1 => fun v c =>
    match look v.bodies v.w.defs c.facts l r with
    | .ok (yes,_,_) => .ok (yes,c)
    | .error m => .error (.wrong m)
where
  /-- In every case. An impossible case of `x` ends here, not in the caller. -/
  holds (x : R Bool) : R Bool := do
    try
      everywhere 256 do unless ← x do throw (.wrong "")
      pure true
    catch _ => pure false

/-- Compare two terms of type `a`, functions at an unknown argument. -/
def equalAt (fuel : Nat) (a l r : Expr) : R Bool :=
  match fuel with
  | 0 => tooDeep
  | fuel+1 => do
  if ← equal deep l r then return true
  match ← settle a with
  | .pi _ _ x t =>
    let c ← fresh x
    -- A case about this argument belongs to this comparison. Replaying
    -- the caller could give its name to a different binder.
    equal.holds (equalAt fuel (subst [c] t) (.app l c) (.app r c))
  | _ => return false


/-! A table is supplied by the caller. It is not part of the reading state. -/
abbrev Hints := List LambdaHint

namespace Hints

/-- Give the local constants used by the instantiated term to a temporary
kernel context, following dependencies of their types, oldest first. -/
def context (d : Kernel) (env : UK2.Env) (ts : List Expr) : Option Kernel := do
  let mut needed := namesInAll ts []
  let mut locals := []
  for e in env.globals do
    if e.name.startsWith "$" && needed.contains e.name then
      unless e.source == .external do return ← none
      needed := namesIn e.binding.ty needed
      locals := e :: locals
  let mut out := d
  for e in locals do
    if out.level.contains e.name then return ← none
    out ← out.push (.const e.name (.index e.binding.ty) none)
  return out

/-- Use the same typing judgement as the kernel. Resource accounting is
still done on the actual declaration, not on this temporary copy. -/
def typed (d : Kernel) (t a : Expr) : Bool :=
  fixedAt 0 t && fixedAt 0 a &&
    let ok := d.log.tabled.table.2.ready
    let n := d.module.known
    match (OneContext.walk ok n (d.entry a)).sorted ok n.formed,OneContext.walk ok n (d.entry t) with
    | .yes A _ l j,.yes g =>
      match _root_.Param.against ok n.formed (a := A.out) ⟨l,j⟩ g.ans with
      | .isTrue _ => true
      | .isFalse _ => false
    | _,_ => false

/-- Substitute current captures before asking the kernel for a derivation.
The originating scope has no authority over the values of its names. -/
def prepare (v : View) (c : Case) (h : LambdaHint) : E (Expr × Expr) := do
  unless fixedAt h.slots.length h.term && fixedAt h.slots.length h.type &&
      !anyGlobal (·.startsWith "$") h.term && !anyGlobal (·.startsWith "$") h.type do
    throw "unbound name in lambda hint"
  let values ← h.slots.zipIdx.mapM fun (slot,i) => do
    if !uses i h.term && !uses i h.type then return Expr.univ 0
    let some x := slot | throw s!"unnamed variable {i} in lambda hint"
    let some (u,_) := v.vars.lookup x | throw s!"missing capture {x}"
    settleIn v.w.defs c.facts u
  return (subst values h.term,subst values h.type)

def instantiate (h : LambdaHint) (g : Expr) : R Expr := fun v c =>
  match prepare v c h, settleIn v.w.defs c.facts g with
  | .ok (t,a), .ok expected =>
    match context v.w.env.kernel c.env [t,a,expected] with
    | none => wrong h.pos "invalid local context for lambda hint" v c
    | some d =>
      if typed d t expected &&
          (a == expected || (typed d t a && (settleIn v.w.defs c.facts a).toOption == some expected))
      then .ok (t,c) else wrong h.pos "ill-typed lambda hint" v c
  | .error m,_ | _,.error m => wrong h.pos m v c

/-- Each leaf records the facts *after* reading the body, still under
the fresh parameters. No part of this state escapes the comparison. -/
structure Leaf where
  args : List Expr
  goal : Expr
  value : Expr
  state : Case

/-- Read a body once per branch, independently of how many candidates
need to be tried. An empty list still requires a typed candidate. -/
def leaves (n : Nat) (x : R Expr) (args : List Expr) (a : Expr) (v : View) (start : Case) :
    Except Stop (List Leaf) := do
  match x v start with
  | .ok (r,d) => return [⟨args,a,r,d⟩]
  | .error .never => return []
  | .error (.open_ t b) =>
    match n with
    | 0 => throw (.wrong "too many nested cases to compare")
    | m+1 =>
      let (cases,_) ← shapes t b v start
      let rows ← cases.mapM fun shape => match shape v start with
        | .error .impossible => pure []
        | .error e => throw e
        | .ok (_,s) => leaves m x args a v {s with next := start.next}
      return rows.flatten
  | .error e => throw e

def under (readBody : Expr → R Expr) (p : Pos) :
    List Param → Expr → List Expr → R (List Leaf)
  | [],a,args => fun v c => (leaves 256 (readBody a) args.reverse a v c).map (·,c)
  | x::xs,a,args => do
    let .pi _ _ b e ← settle a | wrong p "missing lambda parameter"
    let c ← fresh b
    within [(x.name,c,b)] (under readBody p xs (subst [c] e) (c::args))

def same (v : View) (t : Expr) (leaf : Leaf) : Bool :=
  match equalAt deep leaf.goal (apps t leaf.args) leaf.value v leaf.state with
  | .ok (true,_) => true
  | _ => false

def verify (checks : List Leaf) (g : Expr) (h : LambdaHint) : R Expr := fun v c =>
  match instantiate h g v c with
  | .error e => .error e
  | .ok (t,_) =>
    if checks.all (same v t) then .ok (t,c)
    else wrong h.pos "lambda hint disagrees with the source body" v c

/-- Failure never passes a modified case to the next attempt. -/
def choose (test : LambdaHint → R Expr) : LambdaHint → List LambdaHint → R Expr
  | h,[] => test h
  | h,k::ks => fun v c =>
    match test h v c with
    | .error (.wrong _) => choose test k ks v c
    | r => r

/-- The only lookup in H. Position, owner and syntax narrow the search.
Every result is independently checked against all the source branches. -/
def checked (H : Hints) (p : Pos) (ps : List Param) (body : Syn) (g : Expr)
    (readBody : Expr → R Expr) : R Expr := fun v c =>
  let candidates := H.filter fun h =>
    (h.owner == v.owner || h.owner.isEmpty) && h.pos == p &&
    SourceEq.syn ((Syn.lam p h.params h.body).written (v.w.shorts.get? ·)) (.lam p ps body)
  match candidates with
  | [] => wrong p s!"missing lambda hint for {v.owner}" v c
  | h::hs =>
    match under readBody p ps g [] v c with
    | .error e => .error e
    | .ok (checks,_) => choose (verify checks g) h hs v c

/-- Keep the ordinary lambda rule whenever it produces a term. The whole
parameter list belongs to one occurrence, even if a later argument splits. -/
def direct (readBody : Expr → R Expr) (p : Pos) : List Param → Expr → R Expr
  | [],a => readBody a
  | x::xs,a => do
    let .pi k m b e ← settle a | wrong p "missing lambda parameter"
    let c ← fresh b
    let t ← within [(Param.name x,c,b)] (direct readBody p xs (subst [c] e))
    return .lam k m b (← bindIn c t)

/-- A successful reading is either direct or checked. Only a request
local to this binder or a contradiction calls for the second rule. -/
def lambda (H : Hints) (p : Pos) (ps : List Param) (body : Syn) (g : Expr)
    (readBody : Expr → R Expr) : R (Expr × Expr) := fun v c =>
  let use := fun _ : Unit => (checked H p ps body g readBody v c).map fun (t,d) => ((t,g),d)
  match direct readBody p ps g v c with
  | .ok (t,_) => .ok ((t,g),c)
  | .error (.open_ u a) =>
    match opens (.global (freshName c.next)) u a v c with
    | .ok (true,_) => .error (.open_ u a)
    | .ok (false,_) => use ()
    | .error s => .error s
  | .error .never => use ()
  | .error s => .error s
end Hints

/-! Reading -/

section
variable (H : Hints)

mutual
def type (fuel : Nat) (e : Syn) : R Expr :=
  match fuel with
  | 0 => tooDeep
  | fuel+1 => do
  try written fuel e catch
    | .never => wrong e.pos "a case that cannot happen has no value in a type"
    | s => throw s

def written (fuel : Nat) (e : Syn) : R Expr :=
  match fuel with
  | 0 => tooDeep
  | fuel+1 => do
  match e with
  | .same p a b =>
    let (x,y,t) ← orElse (do let (x,t) ← term fuel a none; return (x,← check fuel b t,t))
      (do let (y,t) ← term fuel b none; return (← check fuel a t,y,t))
    let t ← settle t
    let (k,ix) ← equalityAt p t
    return .fam k (ix ++ [x,y])
  | .arrow _ once ps t => params fuel ps (← read).law once fun _ => type fuel t
  | .tuple p a t =>
    let some b := a.ty | wrong p "missing type"
    let x ← type fuel b
    let m ← modeOf a.usage b false
    let c ← fresh x
    let y ← below c (within [(a.name,c,x)] (type fuel t))
    return .sigma m (← within [(a.name,c,x)] (modeOf none t false)) x (← bindIn c y)
  | .call p f xs =>
    let some r ← refOf deep f | wrong p "expected a type"
    family_ fuel p r xs
  | .name p .. =>
    let some r ← refOf deep e | wrong p "expected a type"
    family_ fuel p r []
  | _ => wrong e.pos "expected a type"

def family_ (fuel : Nat) (p : Pos) (r : TRef) (xs : List Syn) : R Expr :=
  match fuel with
  | 0 => tooDeep
  | fuel+1 => do
  if !r.named && !xs.isEmpty then wrong p "too many indices" else
  match r with
  | .pair b c x y => return .sigma b c (← family_ fuel p x []) (lift 1 (← family_ fuel p y []))
  | .fn once m x y => return .pi (if once then .once else .many) m (← family_ fuel p x []) (lift 1 (← family_ fuel p y []))
  | .mk .. =>
  let i ← instNamed p r
  let f ← ofE (family (← get).env i.family)
  return .fam i.family (← indices fuel p (f.indices.drop i.sort.length) xs i.sort)

/-- The indices of a family, each at its type under the earlier ones. -/
def indices (fuel : Nat) (p : Pos) (as : List Expr) (xs : List Syn) (done : List Expr) : R (List Expr) :=
  match fuel with
  | 0 => tooDeep
  | fuel+1 => do
  match as,xs with
  | [],[] => return done
  | a::as,x::xs => indices fuel p as xs (done ++ [← check fuel x (subst done.reverse a)])
  | [],_ => wrong p "too many indices"
  | _,[] => wrong p "missing index"

/-- The value of a source term that must have the type `a`. -/
def check (fuel : Nat) (e : Syn) (a : Expr) : R Expr :=
  match fuel with
  | 0 => tooDeep
  | fuel+1 => do
  let (t,b) ← term fuel e (some a)
  unless b == a do
    unless (← settle b) == (← settle a) do wrong e.pos "a value of another type"
  return t

/-- The first arm that takes `v`. A recursion goes by cases even where its first
arm takes everything (`split`). -/
def armsOf (fuel : Nat) (p : Pos) (same : List (String × Expr × Expr)) (v a : Expr) (split : Bool) (want : Option Expr) :
    List (Pat × Syn) → R (Expr × Expr) :=
  match fuel with
  | 0 => fun _ => tooDeep
  | fuel+1 => fun
  | (q,b)::arms => do
    let some vars ← bindPat fuel q v a | armsOf fuel p same v a split want arms
    if split && (q matches .var .. | .wild _) then
      if let .fam k ix ← settle a then
        let v ← settle v
        if !(v matches .intro ..) then openUp v (.fam k ix)
    within (vars ++ same) (term fuel b want)
  | [] => do
    if let .fam k ix ← settle a then
      -- No arm may be left out by mistake: every case that can be is refused.
      let known := ((← read).w.instOf k ix).any (!·.opaque_)
      let v ← settle v
      if (known || isEq k) && !(v matches .intro ..) then openUp v (.fam k ix)
    wrong p "no case fits this value"

/-- A function type, from its parameters as written. -/
def params (fuel : Nat) (ps : List Param) (law once : Bool) (out : List Expr → R Expr) (seen : List Expr := []) : R Expr :=
  match fuel with
  | 0 => tooDeep
  | fuel+1 => do
  match ps with
  | [] => out seen
  | a::ps =>
    let some t := a.ty | wrong a.pos "missing type"
    let x ← type fuel t
    let m ← modeOf a.usage t law
    let c ← fresh x
    let rest ← below c (within [(a.name,c,x)] (params fuel ps law (once || !YutaUsage.unrestricted m) out (seen ++ [c])))
    return .pi (if once then .once else .many) m x (← bindIn c rest)

/-- The value and the type of a source term. A match that depends on an
unknown value stops here and asks for the cases of that value. -/
def term (fuel : Nat) (e : Syn) (want : Option Expr) : R (Expr × Expr) :=
  match fuel with
  | 0 => tooDeep
  | fuel+1 => do
  match e with
  | .name p x ts =>
    if let some r := local_ (← read).vars x ts then return r
    if x == "refl" && ts.isEmpty then
      let some g := want | wrong p "refl"
      let (k,ix,x,y) ← equation p "refl" g
      unless x == y do wrong p "refl between different values"
      return (.intro k 0 (ix ++ [x]),g)
    if isUpper x then return ← build fuel p x [] want
    function fuel p x ts [] want
  | .call p (.name q x ts) xs =>
    if let some (f,a) := local_ (← read).vars x ts then return ← apply fuel p f a xs
    if isUpper x then return ← build fuel q x xs want
    function fuel q x ts xs want
  | .call p f xs =>
    let (f,a) ← term fuel f none
    apply fuel p f a xs
  | .bind _ _ q t x b =>
    let (v,a) ← match t with
      | some t => do
        let a ← type fuel t
        pure (← check fuel x a,a)
      | none => term fuel x none
    let some vars ← bindPat fuel q v a | wrong q.pos "the pattern does not fit"
    within vars (term fuel b want)
  | .cases p x eq arms =>
    let (v,a) ← term fuel x none
    let same ← if eq == "" then pure [] else do
      let v ← settle v
      let (k,ix) ← equalityAt p (← settle a)
      pure [(eq,Expr.intro k 0 (ix ++ [v]),Expr.fam k (ix ++ [v,v]))]
    armsOf fuel p same v a (arms.any (·.1 matches .ctor ..)) want arms
  | .lam p ps body =>
    let some g := want | wrong p "a function needs a type here"
    Hints.lambda H p ps body g (check fuel body)
  | .tuple p a b =>
    let some x := a.ty | wrong p "pair"
    match want with
    | some g =>
      let .sigma c d s t ← settle g | wrong p "a pair of another type"
      let u ← check fuel x s
      let v ← check fuel b (subst [u] t)
      return (.pack (.sigma c d s t) u v,g)
    | none =>
      let (u,s) ← term fuel x none
      let (v,t) ← term fuel b none
      let known := (← read).w.env.data
      let mode := fun a => do return if shareShape known (← settle a) then reuse else lin
      let g := Expr.sigma (← mode s) (← mode t) s (lift 1 t)
      return (.pack g u v,g)
  | .rewrite p back e b => do
    let some g := want | wrong p "a rewrite needs a type here"
    let (_,_,x,y) ← equation p "rewrite needs an equation" (← term fuel e none).2
    let (x,y) := if back then (y,x) else (x,y)
    return (← check fuel b (replace x y 0 (← settle g)),g)
  | _ => wrong e.pos "expected a value"

def apply (fuel : Nat) (p : Pos) (f a : Expr) (xs : List Syn) : R (Expr × Expr) :=
  match fuel with
  | 0 => tooDeep
  | fuel+1 => do
  match xs with
  | [] => return (f,a)
  | x::xs =>
    let .pi _ _ d t ← settle a | wrong p "too many arguments"
    let (v,b) ← term fuel x (some d)
    unless (← settle b) == (← settle d) do wrong x.pos "an argument of another type"
    apply fuel p (.app f v) (subst [v] t) xs

/-- A constructor, by the type it is expected to build. -/
def build (fuel : Nat) (p : Pos) (c : String) (xs : List Syn) (want : Option Expr) : R (Expr × Expr) :=
  match fuel with
  | 0 => tooDeep
  | fuel+1 => do
  let v ← read
  match want with
    | some g => do
      let .fam k ix ← settle g | wrong p s!"{c} builds another type"
      let some i := v.w.instOf k ix | wrong p s!"{c} builds another type"
      buildIn fuel p c xs i
    | none => do
      let some key := makerOf v c | wrong p s!"unknown constructor {c}"
      -- Type parameters are the ones that fit the fields.
      match ← fitting (v.w.insts.filter (·.ref.key == key)) (buildIn fuel p c xs) with
      | [r] => return r
      | [] => wrong p s!"{c} was not translated for these fields"
      | _ => wrong p s!"the type of {c} is not clear here"

def buildIn (fuel : Nat) (p : Pos) (c : String) (xs : List Syn) (inst : Inst) : R (Expr × Expr) :=
  match fuel with
  | 0 => tooDeep
  | fuel+1 => do
  let some (_,j) := inst.ctors.find? (·.1 == c) | wrong p s!"{c} builds another type"
  let some row := (← ofE (family (← get).env inst.family)).rows[j]? | wrong p "missing constructor"
  unless row.fields.length == xs.length do wrong p "field count"
  let seen ← fields fuel inst.family row.fields xs []
  return (.intro inst.family j seen.reverse,.fam inst.family (row.result.map (subst seen)))

/-- The fields of a constructor of `k`, the last one first. -/
def fields (fuel : Nat) (k : String) (fs : List Field) (xs : List Syn) (seen : List Expr) : R (List Expr) :=
  match fuel with
  | 0 => tooDeep
  | fuel+1 => do
  match fs,xs with
  | f::fs,x::xs => fields fuel k fs xs ((← check fuel x (subst seen (f.binding k).ty))::seen)
  | _,_ => return seen

/-- A declared function, after the holes are filled. Type parameters that
were left out are the ones that fit. -/
def function (fuel : Nat) (p : Pos) (x : String) (ts : List Syn) (xs : List Syn) (want : Option Expr) :
    R (Expr × Expr) :=
  match fuel with
  | 0 => tooDeep
  | fuel+1 => do
  let v ← read
  let some (m,d) := ownerOf v x | wrong p s!"unknown name {x}"
  let base := baseOf v m d
  let call := fun (f : FnInfo) => do
    let head := Expr.global f.key
    apply fuel p head f.ty xs
  if d.tparams.isEmpty then
    let some f := doneOf v base | wrong p s!"{x} was not translated"
    return ← call f
  let given ← ts.mapM fun t => do
    let some r ← refOf deep t | wrong t.pos "expected a type"
    return r
  let keys := v.w.fns.filterMap fun (k,(e : FnEntry)) =>
    if k.startsWith (base ++ "[") && (ts.isEmpty || e.tps.map (·.2) == given) then some k else none
  let fits ← fitting (keys.filterMap (doneOf v)) fun f => do
    let (t,a) ← call f
    if let some g := want then unless (← settle a) == (← settle g) do wrong p "a call of another type"
    return (t,a)
  match ← distinct fits [] with
  | [r] => return r
  | [] => wrong p s!"{x} was not translated for these arguments"
  | _ => wrong p s!"the type parameters of {x} are not clear here"

/-- The names a pattern gives to the parts of a value, or `none` when the
value has another shape. An unknown value is opened first. -/
def bindPat (fuel : Nat) (q : Pat) (v a : Expr) : R (Option (List (String × Expr × Expr))) :=
  match fuel with
  | 0 => tooDeep
  | fuel+1 => do
  match q with
  | .wild _ => return some []
  | .var _ x => return some [(x,v,a)]
  | .tuple p l r =>
    let .sigma _ _ s t ← settle a | wrong p "a pair pattern for another type"
    let v ← settle v
    let .pack _ x y := v | openUp v (← settle a)
    let some xs ← bindPat fuel l x s | return none
    let some ys ← bindPat fuel r y (subst [x] t) | return none
    return some (ys ++ xs)
  | .ctor p c args =>
    let .fam k ix ← settle a | wrong p "a constructor pattern for another type"
    if isEq k then
      unless c == "refl" && args.isEmpty do wrong p s!"{c} builds another type"
      let _ ← ofE (family (← get).env k)
      let u ← settle v
      let .intro .. := u | openUp u (.fam k ix)
      return some []
    let some inst := (← read).w.instOf k ix | wrong p "a constructor pattern for another type"
    let some (_,j) := inst.ctors.find? (·.1 == c) | wrong p s!"{c} builds another type"
    let v ← settle v
    let .intro _ i xs := v | openUp v (.fam k ix)
    if i != j then return none
    let some row := (← ofE (family (← get).env k)).rows[j]? | wrong p "missing constructor"
    unless args.length == xs.length && row.fields.length == xs.length do wrong p "field count"
    bindAll fuel k args xs row.fields []

/-- The patterns of the fields of a constructor of `k`. -/
def bindAll (fuel : Nat) (k : String) (qs : List Pat) (xs : List Expr) (fs : List Field) (seen : List Expr) :
    R (Option (List (String × Expr × Expr))) :=
  match fuel with
  | 0 => tooDeep
  | fuel+1 => do
  match qs,xs,fs with
  | q::qs,x::xs,f::fs =>
    let some here ← bindPat fuel q x (subst seen (f.binding k).ty) | return none
    let some more ← bindAll fuel k qs xs fs (x::seen) | return none
    return some (more ++ here)
  | _,_,_ => return some []
end

end

/-- Whether the kernel term `t` of the type `a` is what `body` says in this case. -/
def sameBody (H : Hints) (p : Pos) (name : String) (body : Syn) (a t : Expr) : R Unit := do
  let r ← check H deep body a
  unless ← equalAt deep a t r do
    wrong p s!"{name} was translated to something else:\n  source {(← read).w.print [] (← settle r)}\n  kernel {(← read).w.print [] (← settle t)}"

private def equationRows (env : UK2.Env) :=
  (env.families.filter (isEq ·.1)).reverse

theorem equationRows_eq (env) :
    equationRows env = env.families.reverse.filter (isEq ·.1) := by
  simp [equationRows,List.filter_reverse]

/-- Several families may mean the same equality. -/
private def renameEqualities (eqs : List (String × Bool × Family)) (t : Expr) : Expr :=
  (⟨fun k => ((eqs.filterMap fun (k,_,f) => (eqs.find? (·.2.2 == f)).map fun (j,_) => (k,j)).lookup k).getD k,.global⟩ : UK3.SigMap).act t

private def oneEquality (env : UK2.Env) (t : Expr) : Expr :=
  renameEqualities (equationRows env) t

private def sameType (a b : Expr) : R Bool := do
  let env := (← get).env
  return oneEquality env (← settle a) == oneEquality env (← settle b)

private def compareTypes (a b : Expr) : R Bool := do
  let eqs := equationRows (← get).env
  return renameEqualities eqs (← settle a) == renameEqualities eqs (← settle b)

@[csimp] theorem sameType_eq : @sameType = @compareTypes := rfl

private def pretty (t : Expr) : R String := do
  return (← read).w.print [] ((← settle t))

/-- Compare a type and its constructors with the kernel family. -/
private def data (H : Hints) (i : Inst) (d : DataDecl) : R Unit := do
  let f ← ofE (family (← get).env i.family)
  let group := (← read).w.insts.filter (·.family == i.family)
  let tags := group.flatMap fun j => j.ctors.map (·.2)
  unless tags.eraseDups.length == tags.length && tags.length == f.rows.length &&
      (group.map (·.sort)).eraseDups.length == group.length do
    wrong d.pos s!"{d.name} does not have the constructors in the source"
  let ctors := d.ctors.getD []
  unless ctors.map (·.name) == i.ctors.map (·.1) do wrong d.pos s!"{d.name} has other constructors"
  -- Index types, each under the earlier ones.
  let rec indices : List Param → List Expr → R Unit
    | [],seen => unless seen.length == f.indices.length do wrong d.pos s!"{d.name} has other indices"
    | a::ps,seen => do
      let some t := a.ty | wrong a.pos "missing type"
      let x ← type H deep t
      let some y := f.indices[seen.length]? | wrong a.pos "too many indices"
      unless ← sameType x (subst seen.reverse y) do wrong a.pos s!"{a.name} has another type"
      let c ← fresh x
      within [(a.name,c,x)] (indices ps (seen ++ [c]))
  indices d.indices i.sort
  for (c,(_,j)) in ctors.zip i.ctors do
    let some row := f.rows[j]? | wrong c.pos "missing constructor"
    unless row.fields.length == c.fields.length do wrong c.pos s!"{c.name} has another number of fields"
    let rec fields : List (Param × Field) → List Expr → R Unit
      | [],seen => do
        let made ← match c.result with
          | some r => type H deep r
          | none => pure (.fam i.family i.sort)
        unless ← sameType made (.fam i.family (row.result.map (subst seen))) do
          wrong c.pos s!"{c.name} builds another type"
      | (a,g)::rest,seen => do
        let some t := a.ty | wrong a.pos "missing type"
        let x ← type H deep t
        let b := g.binding i.family
        unless (← sameType x (subst seen b.ty)) && b.mode == (← modeOf a.usage t false) do
          wrong a.pos s!"a field of {c.name} differs from its source"
        let v ← fresh x
        within [(a.name,v,x)] (fields rest (v::seen))
    fields (c.fields.zip row.fields) []

private def alike (p : Pos) (source kernel : Expr) : R Unit := do
  let one := oneEquality (← get).env
  unless ← equal deep (one (← settle kernel)) (one (← settle source)) do
    wrong p s!"translated to something else:\n  source {← pretty source}\n  kernel {← pretty kernel}"

/-- Whether the values of a type are proofs of equations and nothing else. -/
def proofOnly : Expr → Bool
  | .fam k _ => isEq k
  | .pi _ _ _ t => proofOnly t
  | .sigma _ _ a t => proofOnly a && proofOnly t
  | _ => false

/-- The bodies of the functions, and of the laws that they take a value from: what
such a law returns is part of what the function computes. The cases of a law
have names of their own. -/
def running (w : World) : List (String × Expr) :=
  let told := w.fns.filterMap fun (k,(e : FnEntry)) => match e.state with
    | .done f => if f.law && !((compute (expand w.defs f.ty)).toOption.any proofOnly) then some k else none
    | _ => none
  let part := fun (l x : String) => x == l || x.startsWith (l ++ ".case ")
  let used := if told.isEmpty then [] else w.env.globals.foldl (fun used g =>
    match g.source with
    | .definition t =>
      if (w.defs.lookup g.name).isSome || used.any (part · g.name) then
        used ++ told.filter fun l => !used.contains l && anyGlobal (part l) t
      else used
    | _ => used) []
  if used.isEmpty then w.defs else w.env.globals.foldr (fun g defs => match g.source with
    | .definition t => if used.any (part · g.name) then (g.name,expand defs t)::defs else defs
    | _ => defs) w.defs

namespace Prepared

/-- The table may change on each replay. The view, including definitions,
is fixed even when a branch asks to open a further value. -/
private theorem sameView (v : View) (x y : R Unit) (h : x v = y v) (n : Nat) :
    everywhere n x v = everywhere n y v := by
  induction n with
  | zero => funext c; rw [everywhere,everywhere,h]
  | succ n ih => funext c; rw [everywhere,everywhere,h]; simp only [ih]

private def test (left : Thunk (E ReadyTerm)) (a t r : Expr) : R Bool := do
  let first : R Bool := fun v c =>
    let looked : E (Bool × Expr × Expr) := do
      let opened := openedAt (c.facts.filter (·.1 matches .global _))
      if byName v.bodies (opened t) (opened r) then return (true,t,r)
      let l ← run left.get c.facts
      let rhs ← settleIn v.w.defs c.facts r
      return (l == rhs,l,rhs)
    match looked with
    | .ok (yes,_,_) => .ok (yes,c)
    | .error m => .error (.wrong m)
  if ← first then return true
  match ← settle a with
  | .pi _ _ x b =>
    let c ← fresh x
    equal.holds (equalAt (deep-1) (subst [c] b) (.app t c) (.app r c))
  | _ => return false

private def replay (H : Hints) (p : Pos) (name : String) (body : Syn) (a t : Expr) : R Unit := fun v =>
  let left := Thunk.mk fun _ => prepare v.w.defs t
  everywhere 256 (do
    let r ← check H deep body a
    unless ← test left a t r do
      wrong p s!"{name} was translated to something else:\n  source {(← read).w.print [] (← settle r)}\n  kernel {(← read).w.print [] (← settle t)}") v

private def casesOf (H : Hints) (p : Pos) (name : String) (body : Syn) (a t : Expr) :=
  everywhere 256 (sameBody H p name body a t)

private theorem test_eq (v : View) (a t r : Expr) :
    test (Thunk.mk fun _ => prepare v.w.defs t) a t r v = equalAt deep a t r v := by
  have h : run (prepare v.w.defs t) = (fun fs => settleIn v.w.defs fs t) := funext (prepare_eq _ _)
  conv => rhs; rw [show deep = (deep-1)+1 from rfl,equalAt]
  funext c
  simp only [test,Thunk.get,h]
  rfl

@[csimp] private theorem replay_eq : @casesOf = @replay := by
  funext H p name body a t v
  apply sameView
  funext c
  simp only [sameBody, ReaderT.bind, StateT.bind, bind, Except.bind, test_eq]

end Prepared

/-- Compare the kernel term `t` of the type `a` with `body`, below the names of its parameters. -/
def enter (H : Hints) (p : Pos) (name : String) (own : View) (body : Syn) : List String → Expr → Expr → List (String × Expr × Expr) → R Unit
  | [],a,t,vars => withReader (fun _ => {own with vars}) (Prepared.casesOf H p name body a t)
  | x::xs,a,t,vars => do
    let .pi _ _ b e ← settle a | wrong p "missing parameter"
    let c ← fresh b
    enter H p name own body xs (subst [c] e) (.app t c) ((x,c,b)::vars)

/-- 宣言の記録のうち、核が検査した型との照合に必要な入力。
診断の位置は、成功しなかったときに今回の原文から取る。 -/
structure RecordInput where
  actual : Expr
  declared : Expr
  facts : List (Expr × Expr)
  required : Bool
  defined : Bool

def RecordInput.check (i : RecordInput) : E Bool := do
  let settleOne := settleExpanded i.facts
  return (← settleOne i.actual) == (← settleOne i.declared) && (!i.required || i.defined)

abbrev RecordCheck := String → RecordInput → E Bool

def directRecord : RecordCheck := fun _ i => i.check

def recordInput (ds : BodyTable.Defs) (facts : List (Expr × Expr)) (f : FnInfo)
    (entry : UK2.Entry) (d : FnDecl) : RecordInput :=
  ⟨expand ds entry.binding.ty,expand ds f.ty,facts,d.body.isSome,entry.source matches .definition _⟩

/-- What the kernel has checked is the entry, not our own record `f` of it. -/
private def recorded (checkRecord : RecordCheck) (f : FnInfo) (d : FnDecl) : R Expr := do
  let some entry := (← get).env.globals.find? (·.name == f.key) | wrong d.pos s!"{d.name} was not checked"
  let i := recordInput (← read).w.defs (← get).facts f entry d
  unless ← ofE (checkRecord f.key i) do
    wrong d.pos s!"{d.name} was checked at another type"
  return entry.binding.ty

/-- Compare the type of a declaration, then the equations of its body.
`says` is the declaration that gives the types: the hole, if there is one. -/
def declaration (checkRecord : RecordCheck) (H : Hints) (f : FnInfo) (says d : FnDecl) (own : View) : R Unit := do
  let some out := says.out | wrong says.pos "missing type"
  let start ← get
  let checked ← recorded checkRecord f d
  -- Binder by binder, so that a match in a type can depend on each of them.
  let rec says_ (fuel : Nat) (ps : List Param) (once : Bool) (out : Syn) (a : Expr) : R Unit :=
    match fuel with
    | 0 => tooDeep
    | fuel+1 => do
    match ps,out with
    | [],.arrow _ once ps out => says_ fuel ps once out a
    | [],.tuple p b out =>
      let some t := b.ty | wrong p "missing type"
      let .sigma m n x e ← settle a | alike p (← type H deep (.tuple p b out)) a
      says_ fuel [] false t x
      let c ← fresh x
      within [(b.name,c,x)] do
        unless m == (← modeOf b.usage t false) && n == (← modeOf none out false) do
          wrong p s!"a pair in {d.name} is used differently"
        says_ fuel [] false out (subst [c] e)
    | [],_ => alike out.pos (← type H deep out) a
    | b::ps,_ =>
      let some t := b.ty | wrong b.pos "missing type"
      let m ← modeOf b.usage t says.law
      let .pi k n x e ← settle a | wrong d.pos s!"{d.name} has fewer parameters"
      says_ fuel [] false t x
      unless k == (if once then .once else .many) && n == m do wrong b.pos s!"{b.name} is used differently"
      let c ← fresh x
      within [(b.name,c,x)] (says_ fuel ps (once || !YutaUsage.unrestricted m) out (subst [c] e))
  everywhere 256 do
    says_ deep says.params false out checked
  let some body := d.body | return
  let some whole := (← read).w.defs.lookup f.key | if says.law then return else wrong d.pos s!"{d.name} has no translation"
  -- What runs has every name unfolded. Where the entry says the same, its name will do.
  let whole := if (own.bodies f.key).isSome then .global f.key else whole
  let names := d.params.map Param.name
  set start
  enter H d.pos d.name own body names f.ty whole []

/-- The checked bodies of the functions, the oldest numbered lowest: only those
that are what runs once every name in them is unfolded. -/
def bodiesVia (test : BodyTable.Test) (w : World) : Std.HashMap String (Thunk (Option (Nat × Expr))) :=
  let defs := Std.HashMap.ofList w.defs
  let check := (test w.defs).get
  w.env.globals.reverse.zipIdx.foldl (fun m (e,i) =>
    match e.source, defs[e.name]? with
    | .definition t, some u => m.insert e.name (.mk fun _ => if check e.name t u then some (i,t) else none)
    | _, _ => m) {}

def bodiesOf := bodiesVia BodyTable.plain

/-- What of a world is read. -/
structure Reading where
  /-- Whether everything in the source has to be there. -/
  whole : Bool := true
  /-- Functions that were read already. Only the record of them is compared. -/
  done : Std.HashSet String := {}
  /-- The modules whose declarations are read. -/
  of : Option (List String) := none

/-- Read modules again and compare them with the world they were checked in.
`only` is one function with type parameters, read at unknown types with all that
it uses at them. -/
def compareVia (checkRecord : RecordCheck) (test : BodyTable.Test) (H : Hints) (all : List Module) (w : World) (only : Option String := none) (what : Reading := {}) : Err Unit := do
  let go := fun (v : View) (x : R Unit) => match (x.run v).run {env := w.env} with
    | .ok _ => (pure () : Err Unit)
    | .error (.wrong m) => throw s!"the translation differs from its source, or could not be compared: {m}"
    | .error (.open_ ..) => throw "a match in this type cannot be compared"
    | .error (.never) | .error .impossible => throw "a case that cannot happen has no value in a type"
  let w := {w with defs := running w}
  unless w.sorted do throw "types that share a family are not told apart"
  let checked := bodiesVia test w
  let candidates := Index.instances Prod.fst w.fns
  let bodies : UK3.Names.Bodies := fun k => checked[k]?.bind (·.get)
  -- What `only` uses at the unknown types was made for it alone.
  let mine := fun (ts : List TRef) => only.all fun key => ts.any (·.anyKey (·.startsWith (key ++ ".")))
  let index := ImportIndex.index all
  for m in all do
    let base : View := {w, all, mods := index.get m, bodies}
    for item in m.items do
      let key := m.name ++ "." ++ item.name
      match item with
      | .use .. => pure ()
      | .data d =>
        if d.ctors.isNone || what.of.any (!·.contains m.name) then continue
        if what.whole && only.isNone && d.tparams.isEmpty && !w.insts.any (·.ref.key == key) then fail d.pos s!"{d.name} was not translated"
        for i in w.insts do
          if i.ref.key == key && mine i.ref.args then
            go {base with tps := d.tparams.zip i.ref.args, owner := key} (data H i d)
      | .fn d =>
        if what.of.any (!·.contains m.name) then continue
        -- The Spec says what a filler must be, in the names of the Spec.
        let hole := m.of.bind fun s => (all.find? (·.name == s)).bind fun s =>
          match itemOf s d.name with
          | some (.fn h) => if h.body.isNone then some (s,h) else none
          | _ => none
        let (says,view) := match hole with
          | some (s,h) => (h,{base with mods := index.get s})
          | none => (d,base)
        let mut found := (if only.isNone then !d.tparams.isEmpty else only != some key) || d.body.isNone || !what.whole
        for (k,e) in candidates.get key do
          let e : FnEntry := e
          let .done f := e.state | continue
          unless k == key || k.startsWith (key ++ "[") do continue
          unless f.key == k && mine (e.tps.map (·.2)) do continue
          if what.done.contains k then
            go base (discard <| recorded checkRecord f d)
            found := true
            continue
          let given := (says.tparams.zip (e.tps.map (·.2)))
          go {view with tps := given, law := d.law, owner := f.key} (declaration checkRecord H f says d {base with tps := e.tps, law := d.law, owner := f.key})
          found := true
        unless found do fail d.pos s!"{d.name} was not translated"

def compareWith (H : Hints) (all : List Module) (w : World) (only : Option String := none) (what : Reading := {}) : Err Unit :=
  compareVia directRecord BodyTable.plain H all w only what

/-- Extract the table at the boundary, before starting the reader. -/
def compare (all : List Module) (w : World) (only : Option String := none) (what : Reading := {}) :=
  compareWith w.hints all w only what

/-- What fills the declaration `k` of a Spec, as the source says it. -/
def filled (all : List Module) (k : String) : String :=
  match k.splitOn "." with
  | [s,x] =>
    let hole := (all.find? (·.name == s)).bind (itemOf · x) |>.any fun
      | .data d => d.ctors.isNone
      | .fn d => d.body.isNone
      | _ => false
    let by_ := if hole then all.find? fun m => m.of == some s && (itemOf m x).isSome else none
    (by_.map (·.name)).getD s ++ "." ++ x
  | _ => k
partial def filledRef (all : List Module) : TRef → TRef
  | .mk k as => .mk (filled all k) (as.map (filledRef all))
  | .pair b c x y => .pair b c (filledRef all x) (filledRef all y)
  | .fn once m x y => .fn once m (filledRef all x) (filledRef all y)

/-- What linking is asked: that the declaration that the source names fills each
hole of the part. The kernel has compared only the types of these, and two
functions can have one type. That the entries of the part are the same but for
the holes is what `OneContext.linkAll` gives. -/
def joined (all : List Module) (out : World) (p : Placed) : Err Unit := do
  let w := p.part.world
  let entries := w.env.log.filterMap fun (i,_) => match i with
    | .const k _ body => some (k,body.isNone)
    | .data k _ hole .. => if hole then some (k,true) else none
  unless entries.length == p.fills.length do throw "linking lost a declaration"
  for i in w.insts do
    if i.opaque_ then continue
    -- A type that refers to what fills a hole can be another family here, with
    -- other numbers. The part that made that one is compared with it.
    let ref := filledRef all i.ref
    unless out.insts.any fun j => j.ref == ref && j.info == i.info && (j.ctors == i.ctors || p.names.fams.get? i.family != some j.family) do
      throw s!"linking changed {i.ref.show true}"
  for ((k,hole),fill) in entries.zip p.fills do
    let wrong := fun (_ : Unit) => (throw s!"linking put something else in the place of {k}" : Err Unit)
    if !hole then
      -- Another part may have the same declaration.
      let same := match out.env.kernel.bodies.get? k,(w.env.kernel.bodies.get? k).map p.names.act with
        | some s,some t => s == t || out.env.kernel.view.act s == out.env.kernel.view.act t
        | _,_ => false
      unless fill.isNone && p.names.name k == k && same do wrong ()
    else if let some i := w.insts.find? (·.family == k) then
      let some j := out.insts.find? (·.ref == filledRef all i.ref) | wrong ()
      unless fill == some k && p.names.fams.get? k == some j.family && out.env.kernel.bodies.get? k == some (← j.whole out) do wrong ()
    else
      let some (e : FnEntry) := w.fns.lookup k | wrong ()
      let some to := fill | wrong ()
      let some (g : FnEntry) := out.fns.lookup to | wrong ()
      let .done f := g.state | wrong ()
      let base := filled all ((k.splitOn "[").head!)
      unless f.key == to && p.names.consts.get? k == some to && (to == base || to.startsWith (base ++ "[")) &&
        g.tps.map (·.2) == e.tps.map (filledRef all ·.2) do wrong ()

/-- A table for each separate translation. Missing tables are empty. -/
structure Tables where
  linked : Hints := []
  parts : List Hints := []
  trials : List Hints := []

def Tables.ofBuilt (b : Built) : Tables :=
  ⟨b.world.hints, b.parts.map (·.part.world.hints), b.trials.map (·.2.2.hints)⟩

end Surface.Reread
