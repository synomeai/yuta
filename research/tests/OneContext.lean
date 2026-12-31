import research.tests.ColumnKernels
import Tests.ContextChecker

/-! Every column that the example programs make, written with one context.

A hole, a law, a hidden type and a definition become variables. A family that
uses some of them has them as parameters. The question is whether the verdicts
stay the same, for the declarations as they are and with one place changed. -/
namespace OneContextTest
open Yuta.Term Yuta.Term.Expr
open Yuta.Typing (Column Slot Decl Item)
open KernelCases (Stop R pick oneOf spin)
open YutaUsage (Grant Calls)
open OneContextTrial (Tel Ent mark)

instance : Inhabited Decl := ⟨⟨"",0,none,⟨[],[]⟩⟩⟩
instance : Inhabited Item := ⟨.data default⟩

partial def names (fams : Bool) (t : Expr) : List String :=
  let h := names fams
  match t with
  | .global k => if fams then [] else [k]
  | .univ _ | .var _ => []
  | .pi _ _ a t | .lam _ _ a t | .sigma _ _ a t | .app a t => h a ++ h t
  | .pack s x y | .split s x y => h s ++ h x ++ h y
  | .fam k xs | .intro k _ xs => (if fams then [k] else []) ++ xs.flatMap h
  | .elim k _ m bs x => (if fams then [k] else []) ++ h m ++ bs.flatMap h ++ h x

def fieldTerms : Field → List Expr
  | .stored b => [b.ty]
  | .child _ ix => ix
def famTerms (f : Family) : List Expr := f.indices ++ f.rows.flatMap fun r => r.fields.flatMap fieldTerms ++ r.result

/-- What stands in the new context, oldest first. -/
structure Var where
  name : String
  binding : Binder
  body : Option Expr := none
  /-- Its type with every body in place, in the names of the column. -/
  plain : Expr
  deriving Inhabited

structure State where
  /-- Families without constructors that nobody takes apart. -/
  hidden : List String := []
  vars : List Var := []
  /-- Which variables a family has as parameters, oldest first. -/
  needs : List (String × List String) := []
  table : Yuta.Typing.Table := []
  tel : Tel := []

def State.find (s : State) (k : String) : Option Var := s.vars.find? (·.name == k)

/-- What terms with bodies in place need, in the order of the context. -/
partial def State.close (s : State) (ts : List Expr) : List String :=
  let rec go (todo seen : List String) : List String := match todo with
    | [] => seen
    | k::ks => if seen.contains k then go ks seen else match s.find k with
      | some v => go (direct [v.plain] ++ ks) (k::seen)
      | none => go ks seen
  let got := go (direct ts) []
  (s.vars.map (·.name)).filter got.contains
where
  direct (ts : List Expr) : List String := ts.flatMap fun t =>
    names false t ++ (names true t).flatMap fun k => if s.hidden.contains k then [k] else (s.needs.lookup k).getD []

/-- `look k d` is the variable for `k` under `d` binders. -/
partial def State.act (s : State) (look : String → Nat → Expr) (d : Nat) (t : Expr) : Expr :=
  let h := s.act look
  let more := fun k (d : Nat) => ((s.needs.lookup k).getD []).map (look · d)
  match t with
  | .global k => look k d
  | .univ _ | .var _ => t
  | .pi k b a t => .pi k b (h d a) (h (d+1) t)
  | .lam k b a t => .lam k b (h d a) (h (d+1) t)
  | .app f x => .app (h d f) (h d x)
  | .sigma b c a t => .sigma b c (h d a) (h (d+1) t)
  | .pack x y z => .pack (h d x) (h d y) (h d z)
  | .split x m t => .split (h d x) (h (d+1) m) (h (d+2) t)
  | .fam k xs => if s.hidden.contains k then apps (look k d) (xs.map (h d)) else .fam k (more k d ++ xs.map (h d))
  | .intro k j xs => .intro k j (more k d ++ xs.map (h d))
  | .elim k p m bs x =>
    let ps := more k d
    let n := ps.length
    let Ps := ((s.table.find k).map (·.shape.indices.take n)).getD []
    let idle := fun (c : Calls) (t : Expr) => Ps.zipIdx.foldr (fun (a,i) t => .lam c .index (subst (ps.take i).reverse a) (lift 1 t)) t
    .elim k (p.map (List.replicate n false ++ ·)) (idle .many (h d m)) (bs.map (idle .once ∘ h d)) (h d x)

def indexOf (ks : List String) (k : String) (d : Nat) : Expr := match ks.idxOf? k with
  | some j => .var (d + (ks.length-1-j))
  | none => .global k

def State.here (s : State) : String → Nat → Expr := indexOf (s.vars.map (·.name))

def State.type (s : State) (look : String → Nat → Expr) (v : Var) : Expr :=
  match OneContextTrial.unmark v.binding.ty with
  | (some n,_) => mark n (s.act look 0 v.plain)
  | (none,_) => s.act look 0 v.plain

/-- `f` has the bodies in place. -/
def State.lift (s : State) (f : Decl) : List String × Decl :=
  let ks := s.close (famTerms f.shape)
  let n := ks.length
  let s := {s with needs := (f.name,ks)::s.needs}
  let look := indexOf ks
  let Ps := ks.zipIdx.map fun (k,i) => s.type (indexOf (ks.take i)) (s.find k).get!
  let pars := fun (depth : Nat) => Yuta.Typing.paramVars n depth
  let field := fun (x : Field) (i : Nat) => match x with
    | .stored b => .stored {b with ty := s.act look i b.ty}
    | .child m ix => Field.child m (pars i ++ ix.map (s.act look i))
  let indices := Ps ++ f.shape.indices.zipIdx.map fun (a,i) => s.act look i a
  let rows := f.shape.rows.map fun r => (⟨Ps.map (.stored ∘ Binder.index) ++ r.fields.zipIdx.map fun (x,i) => field x i,
    pars r.fields.length ++ r.result.map (s.act look r.fields.length)⟩ : Row)
  (ks,⟨f.name,n+f.params,f.share.map fun S => S.map (·+n),⟨indices,rows⟩⟩)

def options : OneContextTrial.Mode' := {lets := false}

def closedItem : Item → Bool
  | .data f => familyScoped f.name f.shape
  | .const s => fixedAt 0 s.binding.ty && s.body.all (fixedAt 0)

/-- A family without constructors that has a type as an index lives above
`Type`, and so does no family. As a variable it is a type like any other. -/
def large (hidden : List String) : Item → Bool
  | .data f => hidden.contains f.name && f.shape.indices.any (· matches .univ _)
  | _ => false

/-- The next item in the new context. `c` is the column before it. -/
def State.push (s : State) (c : Column) (i : Item) (check : Bool := true) (options := options) : E State := do
  -- A changed declaration may name a variable that it does not bind. The older
  -- constants are now variables, so it would mean one of them.
  unless closedItem i do throw "unbound variable"
  match i with
  | .data f =>
    let f := Yuta.Typing.SigMap.decl c.view f
    if s.hidden.contains f.name then
      let plain := f.shape.indices.foldr (Expr.pi .many .index) (.univ 0)
      let v : Var := {name := f.name, plain, binding := .index (if f.share.isSome then mark f.shape.indices.length plain else plain)}
      add v
    else
      let (ks,g) := s.lift f
      if check then OneContextTrial.accept s.table options g
      return {s with needs := (f.name,ks)::s.needs, table := g::s.table}
  | .const v =>
    let a := match v.share with | some n => mark n v.binding.ty | none => v.binding.ty
    add {name := v.name, binding := {v.binding with ty := a}, body := v.body, plain := c.view.act v.binding.ty}
where
  add (v : Var) : E State := do
    let a := s.act s.here 0 (OneContextTrial.unmark v.binding.ty).2
    let a := match (OneContextTrial.unmark v.binding.ty).1 with | some n => mark n a | none => a
    let e ← if check then OneContextTrial.assume s.table options s.tel ⟨v.binding.mode,a⟩ (v.body.map (s.act s.here 0)) else pure {binding := ⟨v.binding.mode,a⟩}
    return {s with vars := s.vars ++ [v], tel := e::s.tel}

def said : E α → Stop
  | .ok _ => none
  | .error m => some ((m.take 60).toString)

def old (c : Column) : Item → Stop
  | .data f => match Yuta.Typing.familyR (ColumnKernels.declared c) (ColumnKernels.ready c) f with
    | .isTrue _ => none | .isFalse _ => some "family"
  | .const s => match Yuta.Typing.constR (ColumnKernels.ready c) s with
    | .isTrue _ => none | .isFalse _ => some "constant"

/-- As a declaration of a column, where a family may name the entries before it. -/
def item : Surface.Made → Item
  | .data k share _ f _ => .data {name := k, params := 0, share := if share then some [] else none, shape := f}
  | .const k b body => .const {name := k, binding := b, body}

def terms : Item → List Expr
  | .data f => famTerms f.shape
  | .const s => s.binding.ty :: s.body.toList

partial def takenApart (t : Expr) : List String :=
  (KernelCases.subterms t).filterMap fun | .elim k .. => some k | _ => none

def change (pool : Array Expr) (names : List String) : Item → R Item
  | .data f => do
    let (k,b,g) ← KernelCases.changeFam pool (f.name,f.share.isSome,f.shape)
    return .data {name := k,params := 0,share := if b then some [] else none,shape := g}
  | .const s => do
    let e : Entry := {name := s.name, binding := s.binding, source := match s.body with | some t => .definition t | none => .external}
    let e ← KernelCases.changeEntry pool names e
    return .const {s with binding := e.binding, body := match e.source with | .definition t => some t | _ => none}

deriving instance Repr for Decl, Yuta.Typing.Const, Slot, Item

structure Count where
  families : Nat := 0
  lifted : Nat := 0
  hidden : Nat := 0
  most : Nat := 0

def compare (ref : IO.Ref KernelCases.Tallies) (gen : IO.Ref StdGen) (label : String) (is : List Item) (n : Nat) : IO Count := do
  let cut := is.flatMap fun i => (terms i).flatMap takenApart
  let hidden := is.filterMap fun | .data f => if f.shape.rows.isEmpty && !cut.contains f.name then some f.name else none | _ => none
  let mut s : State := {hidden}
  let mut c : Column := {}
  let mut pool : Array Expr := #[.univ 0]
  let mut count : Count := {hidden := hidden.length}
  for i in is do
    let c0 := c
    let s0 := s
    let kind := match i with
      | .data f => if hidden.contains f.name then "hidden type" else if (s.lift (Yuta.Typing.SigMap.decl c.view f)).1.isEmpty then "family" else "family over variables"
      | .const v => if v.body.isSome then (if v.binding.mode == .index then "law" else "definition") else (if v.binding.mode == .index then "open law" else "hole")
    let _ ← KernelCases.judge ref kind true (fun _ => old c0 i) (fun _ => said (s0.push c0 i)) fun _ => s!"{label}\n{(repr i).pretty.take 3000}"
    let known := s.vars.map (·.name) |>.filter fun k => !hidden.contains k
    let parts := (terms i).flatMap KernelCases.subterms
    let here := pool ++ parts.toArray
    for _ in List.range (if parts.length ≤ 400 then n else 0) do
      let j ← spin gen (change here known i)
      if j != i then
        let _ ← KernelCases.judge ref (if large hidden j then "hidden type over types*" else kind ++ "*") false (fun _ => old c0 j) (fun _ => said (s0.push c0 j)) fun _ => s!"{label}\n{(repr j).pretty.take 3000}"
    match s.push c i with
    | .ok t => s := t
    | .error _ => match s.push c i false with
      | .ok t => s := t
      | .error _ => return count
    c := c.push i
    if let .data f := i then
      let m := ((s.needs.lookup f.name).getD []).length
      unless hidden.contains f.name do
        count := {count with families := count.families+1, lifted := count.lifted + (if m == 0 then 0 else 1), most := max m count.most}
      if f.shape.indices.isEmpty then pool := pool.push (.fam f.name [])
      for (r,j) in f.shape.rows.zipIdx do if r.fields.isEmpty then pool := pool.push (.intro f.name j [])
  return count

def environments (all : List Surface.Spec) : Except String (List (String × List Item)) := do
  let (parts,trials) ← (Surface.splitting all).last
  let one := fun (name : String) (w : Surface.World) => (name,(w.env.log.map (item ·.1)).reverse)
  let mut out := (parts.map fun (target,_,w) => one s!"part {target.getD "-"}" w) ++
    trials.map fun (_,w) => one s!"trial {w.genericKey?.getD "-"}" w
  if let .ok b := Surface.build all then
    if parts.any (·.1.isSome) && b.holes.isEmpty then out := out ++ [one "linked" b.core]
  return out

def main (args : List String) : IO Unit := do
  let n :: seed :: dirs := args | throw (IO.userError "usage: one-context CHANGES SEED DIR ...")
  let ref ← IO.mkRef ([] : KernelCases.Tallies)
  let gen ← IO.mkRef (mkStdGen seed.toNat!)
  let mut seen : List (List Item) := []
  let mut total : Count := {}
  for dir in dirs do
    let files : Array String := ((← System.FilePath.readDir dir).map (·.path.toString)).qsort fun a b => decide (a < b)
    let mods ← files.toList.mapM fun (p : String) => do return ((← IO.FS.readFile p,p) : String × String)
    let .ok ms := mods.mapM fun ((s,p) : String × String) => Surface.parse p s | IO.println s!"{dir}: not parsed"; continue
    let .ok envs := environments ms.flatten | IO.println s!"{dir}: stopped before the kernel"; continue
    for (name,is) in envs do
      if seen.contains is then continue
      seen := is::seen
      let r ← compare ref gen s!"{dir} {name}" is n.toNat!
      total := ⟨total.families+r.families,total.lifted+r.lifted,total.hidden+r.hidden,max total.most r.most⟩
  IO.println s!"environments {seen.length}, families {total.families}, over variables {total.lifted} (at most {total.most} parameters), hidden types {total.hidden}"
  for (k,t) in (← ref.get).reverse do
    IO.println s!"{k}: {t.show}"
end OneContextTest
