import Yuta.Surface.ImportIndex
import Std.Data.HashMap

/-! What each name means, settled once. `resolve` is the only reader that knows
what is in scope where: it turns a tree of written names into a tree of
meanings, a variable by its number and a declaration by its key. After that,
collecting, comparing and replacing declarations are plain maps over a tree.

`write` goes back to written names, for people and for what still reads names.
It knows every name of the declaration it writes, so no two meanings get one name. -/
namespace Surface

inductive Name where
  /-- The variable or type parameter introduced as number `i` in its declaration. -/
  | bound (i : Nat)
  /-- The type, function or law `x`. `means` is its key, `A.next`. Empty where nothing
  declares it, as for `refl`. There are several only until that is refused. -/
  | decl (means : List String) (x : String)
  /-- The constructor `x` of one of the types `means`: the expected type decides.
  With each type comes the declaration that shows its constructors, which is
  another one where a hidden type is filled. Empty for a number that is not the
  name of one. A digit name keeps its spelling: removing the module would
  also allow the short form of a number. -/
  | ctor (means : List (String × String)) (x : String)
  deriving DecidableEq, Repr, Inhabited, Hashable

/-- What a name may mean is a set: written in one order, two of them are the same
where they have the same members, in whatever order the modules were read. -/
def candidates (ks : List String) : List String := ks.eraseDups.mergeSort

def Name.decls (ks : List String) (x : String) : Name := .decl (candidates ks) x
def Name.ctors (ks : List (String × String)) (x : String) : Name :=
  .ctor (ks.eraseDups.mergeSort fun a b => a.1 < b.1 || a.1 == b.1 && a.2 ≤ b.2) x

/-- A declaration by meaning. `shown` are the names that its variables were
given. They are not part of it: `fn f(x: N): N` and `fn f(y: N): N` are the same. -/
structure Resolved where
  item : Item Name
  shown : Array String
  deriving Inhabited

section Traverse
variable {ν μ : Type} {m : Type → Type} [Monad m]

mutual
/-- Every place of a name, in the order of the source: `bind` where a variable is
introduced, `use` where a name is used, with its type arguments, and `ctor` in a pattern. -/
partial def Syn.walk [Inhabited μ] (bind : ν → m μ) (use : Pos → ν → List (Syn μ) → m (Syn μ)) (ctor : ν → m μ) (e : Syn ν) : m (Syn μ) := do
  let go := Syn.walk bind use ctor
  match e with
  | .known t => return .known t
  | .hole p x => return .hole p x
  | .name p x ts => use p x (← ts.mapM go)
  | .call p f xs => return .call p (← go f) (← xs.mapM go)
  | .same p a b => return .same p (← go a) (← go b)
  | .arrow p o ps t => return .arrow p o (← ps.mapM (Param.walk bind use ctor)) (← go t)
  | .tuple p a b => return .tuple p (← Param.walk bind use ctor a) (← go b)
  | .lam p ps b => return .lam p (← ps.mapM (Param.walk bind use ctor)) (← go b)
  | .cases p x e arms => return .cases p (← go x) (← bind e) (← arms.mapM fun (q,b) => return (← Pat.walk bind ctor q,← go b))
  | .bind p u q t x b => return .bind p u (← Pat.walk bind ctor q) (← t.mapM go) (← go x) (← go b)
  | .rewrite p k a b => return .rewrite p k (← go a) (← go b)

partial def Param.walk [Inhabited μ] (bind : ν → m μ) (use : Pos → ν → List (Syn μ) → m (Syn μ)) (ctor : ν → m μ) : Param ν → m (Param μ)
  | .mk p u x t => return .mk p u (← bind x) (← t.mapM (Syn.walk bind use ctor))

partial def Pat.walk [Inhabited μ] (bind : ν → m μ) (ctor : ν → m μ) : Pat ν → m (Pat μ)
  | .wild p => return .wild p
  | .var p x => return .var p (← bind x)
  | .ctor p c xs => return .ctor p (← ctor c) (← xs.mapM (Pat.walk bind ctor))
  | .tuple p a b => return .tuple p (← Pat.walk bind ctor a) (← Pat.walk bind ctor b)
end

def Item.walk [Inhabited μ] (bind : ν → m μ) (use : Pos → ν → List (Syn μ) → m (Syn μ)) (ctor : ν → m μ) : Item ν → m (Item μ)
  | .use p x => return .use p x
  | .data d => do
    let go := Syn.walk bind use ctor
    let ps := fun (ps : List (Param ν)) => ps.mapM (Param.walk bind use ctor)
    return .data {d with
      tparams := ← d.tparams.mapM bind, indices := ← ps d.indices
      ctors := ← d.ctors.mapM (·.mapM fun c => return {c with fields := ← ps c.fields, result := ← c.result.mapM go})}
  | .fn d => do
    let go := Syn.walk bind use ctor
    return .fn {d with
      tparams := ← d.tparams.mapM bind, params := ← d.params.mapM (Param.walk bind use ctor)
      out := ← d.out.mapM go, body := ← d.body.mapM go}
end Traverse

def Name.keys (f : String → String) : Name → Name
  | .bound i => .bound i
  | .decl ks x => .decls (ks.map f) ((ks.head?.map fun k => lastName (f k)).getD x)
  | .ctor ks x =>
    let moved := ks.map fun (k,d) => (f k,f d)
    -- The module moves with the type that shows the constructor, not its digits.
    let x := match moved with
      | (_,d)::_ => if x.contains '.' then (d.splitOn ".").headD "" ++ "." ++ lastName x else x
      | [] => x
    .ctors moved x

def Name.uses : Name → List String
  | .bound _ => []
  | .decl ks _ => ks
  | .ctor ks _ => ks.flatMap fun (k,d) => if k == d then [k] else [k,d]

/-- The variables of a declaration, counted from `n`. -/
def Item.shift (n : Nat) (i : Item Name) : Item Name :=
  let name := fun | .bound i => Name.bound (i+n) | x => x
  Id.run (i.walk (m := Id) name (fun p x ts => .name p (name x) ts) name)

/-- Trees in place of variables. There is nothing to be captured. -/
def Syn.subst (σ : List (Name × Syn Name)) (e : Syn Name) : Syn Name :=
  Id.run (e.walk (m := Id) (fun x => x) (fun p (x : Name) ts => (σ.lookup x).getD (.name p x ts)) (fun x => x))

/-- `f` on every name that means a declaration. -/
def Item.keys (f : String → String) (i : Item Name) : Item Name :=
  let name := Name.keys f
  Id.run (i.walk (m := Id) name (fun p x ts => .name p (name x) ts) name)

def Syn.keys (f : String → String) (e : Syn Name) : Syn Name :=
  let name := Name.keys f
  Id.run (e.walk (m := Id) name (fun p x ts => .name p (name x) ts) name)

/-- The names of a tree, in order, variables where they are introduced included. -/
def Syn.names (e : Syn Name) : List Name :=
  let see := fun (x : Name) => (modifyGet fun xs => (x,x::xs) : StateM (List Name) Name)
  ((e.walk see (fun p x ts => return .name p (← see x) ts) see).run []).2.reverse

def Item.names (i : Item Name) : List Name :=
  let see := fun (x : Name) => (modifyGet fun xs => (x,x::xs) : StateM (List Name) Name)
  ((i.walk see (fun p x ts => return .name p (← see x) ts) see).run []).2.reverse

/-- The declarations that a declaration may use. -/
def Item.uses (i : Item Name) : List String := (i.names.flatMap Name.uses).eraseDups

/-! Where a name is looked up. -/

private def own (m : Module) (x : String) :=
  m.items.any fun i => !(i matches .use ..) && i.name == x

private def localNames (m : Module) : {f : String → Bool // f = own m} :=
  if m.items.length < 32 then ⟨own m,rfl⟩ else
  let keys := (m.items.filter fun i => !(i matches .use ..)).map Item.name
  let table := Names.counts keys
  ⟨table.contains,by
    funext x
    apply Bool.eq_iff_iff.mpr
    simp [table,Names.mem_counts,keys,List.mem_map,own,List.any_eq_true,and_assoc]⟩

private def dataRows (all : List Module) (sight : List String) :=
  (sight.filterMap fun k => all.find? (·.name == k)).map fun m =>
    (m,m.items.filter fun i => i matches .data ..)

structure Place where
  all : List Module
  home : Module
  view : Thunk (List String)
  locals : {f : String → Bool // f = own home} := localNames home
  rows : Option (Thunk {xs // xs = dataRows all view.get}) := none

def Place.sight (s : Place) := s.view.get

def Place.at (all : List Module) (m : Module) : Place :=
  {all, home := m, view := Thunk.mk fun _ => visible all m, locals := ⟨own m,rfl⟩}

@[simp] theorem Place.sight_at (all m) : (Place.at all m).sight = visible all m := rfl

/-- A Spec and what fills it declare one thing, which has the key of the Spec. -/
def Place.key (s : Place) (m : Module) (x : String) : String :=
  let spec := do
    let n ← s.all.find? (fun (n : Module) => some n.name == m.of)
    guard (itemOf n x).isSome
    return n.name
  spec.getD m.name ++ "." ++ x

private def Place.directKey (s : Place) (m : Module) (x : String) :=
  if m.of.isNone then m.name ++ "." ++ x else s.key m x

@[csimp] theorem Place.key_eq : @Place.key = @Place.directKey := by
  funext s m x
  unfold directKey
  split
  · rename_i h
    have miss : s.all.find? (fun (n : Module) => some n.name == m.of) = none := by
      simp [Option.isNone_iff_eq_none.mp h,List.find?_eq_none]
    simp [key,miss]
  · rfl

private def Place.scope (s : Place) (x : String) :=
  if s.locals.val x then [s.home.name] else declaring s.all s.sight x

/-- A failed local lookup already excludes the home module, unless the
qualified spelling changes when the module prefix is removed. -/
private def Place.importItem (s : Place) (m : Module) (x : String) :=
  if h : s.locals.val (bare m.name x) = false then
    if withPtrEq m s.home (fun _ => (itemOf m x).isNone) (by
        intro e
        subst m
        rw [s.locals.property] at h
        simp [own,itemOf,List.find?_eq_none,List.any_eq_false] at h ⊢
        intro i hi
        cases i <;> exact h _ hi) then none else itemOf m x
  else itemOf m x

private def Place.indexedScope (s : Place) (x : String) :=
  if s.locals.val x then [s.home.name] else
  let found := s.all.filterMap fun m => do
    guard (s.sight.contains m.name)
    return (m,← s.importItem m x)
  (found.filter fun (m,_) => !found.any fun (n,_) => n.of == some m.name).map (·.1.name)

@[csimp] theorem Place.indexedScope_eq : @Place.scope = @Place.indexedScope := by
  funext s x
  have same (m : Module) : s.importItem m x = itemOf m x := by
    unfold importItem
    simp only [withPtrEq]
    split
    · exact (show ∀ o : Option Item, (if o.isNone then none else o) = o from by intro o; cases o <;> rfl) _
    · rfl
  simp only [scope,indexedScope,declaring,same]

theorem Place.scope_eq (s : Place) (x) :
    s.scope x = Names.front (nameScopes s.all s.home s.sight x) := by
  unfold scope
  rw [s.locals.property]
  change _ = Names.front [if own s.home x then [s.home.name] else [], declaring s.all s.sight x]
  split
  · rfl
  · cases declaring s.all s.sight x <;> rfl

private def Place.matchesCtor (s : Place) (x : String) (m : Module) : Item → Option (String × String)
  | .data d => if (d.ctors.getD []).any (·.name == bare m.name x) then some (s.key m d.name,m.name ++ "." ++ d.name) else none
  | _ => none

private def Place.ctors (s : Place) (x : String) : List (String × String) :=
  match s.rows with
  | none => (s.sight.filterMap fun k => s.all.find? (·.name == k)).flatMap
      fun m => m.items.filterMap (s.matchesCtor x m)
  | some rows => rows.get.val.flatMap fun (m,is) => is.filterMap (s.matchesCtor x m)

theorem Place.ctors_eq (s : Place) (x) :
    s.ctors x = (s.sight.filterMap fun k => s.all.find? (·.name == k)).flatMap
      fun m => m.items.filterMap (s.matchesCtor x m) := by
  unfold ctors
  split
  · rfl
  rename_i rows _
  rw [rows.get.property]
  simp only [dataRows,sight,List.flatMap_map]
  congr 1
  funext m
  induction m.items with
  | nil => rfl
  | cons i is ih => cases i <;> simp [List.filterMap_cons,ih,matchesCtor]

/-- What `x` means here when no variable has that name: a type, or else a
function or constructor. The own module comes first for all but constructors. -/
def Place.means (s : Place) (type : Bool) (x : String) : Name :=
  let from_ := fun (k : String) => s.all.find? (·.name == k)
  let named := fun (none_ : Bool) => if none_ then x else lastName x
  if isUpper x && !type then
    let ks := s.ctors x
    .ctors ks (named (ks.isEmpty || isNumeral (lastName x)))
  else
    let ks := (s.scope x).filterMap fun k => (from_ k).map (s.key · (bare k x))
    .decls ks (named ks.isEmpty)

theorem Place.means_eq (s : Place) (type x) :
    s.means type x =
      (let from_ := fun (k : String) => s.all.find? (·.name == k)
       let named := fun (empty : Bool) => if empty then x else lastName x
       if isUpper x && !type then
         let ks := (s.sight.filterMap from_).flatMap fun m => m.items.filterMap (s.matchesCtor x m)
         Name.ctors ks (named (ks.isEmpty || isNumeral (lastName x)))
       else
         let ks := (Names.front (nameScopes s.all s.home s.sight x)).filterMap fun k =>
           (from_ k).map (s.key · (bare k x))
         Name.decls ks (named ks.isEmpty)) := by
  simp only [means,ctors_eq,scope_eq]

/-! Reading. -/

structure Reading where
  shown : Array String := #[]
  known : Std.HashMap (Bool × String) Name := {}

abbrev Read := StateM Reading

/-- The variables in scope, the last one first. -/
abbrev Locals := List (String × Nat)

variable (s : Place)

private def outside (type : Bool) (x : String) : Read Name := do
  if let some y := (← get).known.get? (type,x) then return y
  let y := s.means type x
  modify fun r => {r with known := r.known.insert (type,x) y}
  return y

/-- 実装と証明では、自分の宣言に次いで、埋める仕様の宣言を採る。
書き戻すときは元の候補を使い、ほかにも同名の宣言があれば修飾する。 -/
private def partName (type : Bool) (x : String) : Read Name := do
  let y ← outside s type x
  let some spec := s.home.of | return y
  if x.contains '.' then return y
  match y with
  | .decl ks@(_::_::_) n =>
    let k := spec ++ "." ++ x
    return if ks.contains k then .decl [k] n else y
  | .ctor ks@(_::_::_) n =>
    let own := ks.filter fun (_,k) => k.startsWith (s.home.name ++ ".")
    let near := if own.isEmpty then ks.filter (·.1.startsWith (spec ++ ".")) else own
    return if near.isEmpty then y else .ctor near n
  | _ => return y

/-- Introduce `x`. An unnamed variable has a number, too. -/
private def enter (vars : Locals) (x : String) : Read (Name × Locals) := do
  let i := (← get).shown.size
  modify fun r => {r with shown := r.shown.push x}
  return (.bound i,if x == "" then vars else (x,i)::vars)

private def pat (vars : Locals) : Pat → Read (Pat Name × Locals)
  | .wild p => return (.wild p,vars)
  | .var p x => do let (x,vars) ← enter vars x; return (.var p x,vars)
  | .ctor p c xs => do
    let c ← partName s false c
    let (ys,vars) ← xs.attach.foldlM (fun (ys,vars) ⟨x,_⟩ => do let (y,vars) ← pat vars x; return (y::ys,vars)) ([],vars)
    return (.ctor p c ys.reverse,vars)
  | .tuple p a b => do
    let (a,vars) ← pat vars a
    let (b,vars) ← pat vars b
    return (.tuple p a b,vars)

mutual
/-- `(x: a, b)` is a type or a value. In the type `x` stands for the first part in
`b`. In the value it is a label and nothing means it. A name with type arguments is
never a variable, and types and values do not hide each other. -/
private partial def tree (type : Bool) (vars : Locals) (e : Syn) : Read (Syn Name) := do
  let value := tree false vars
  match e with
  | .known t => return .known t
  | .hole p x => return .hole p x
  | .name p x ts =>
    let y ← match if ts.isEmpty && (type || !isUpper x) then vars.lookup x else none with
      | some i => pure (.bound i)
      | none => partName s type x
    return .name p y (← ts.mapM (tree true vars))
  | .call p f xs => return .call p (← tree type vars f) (← xs.mapM value)
  | .same p a b => return .same p (← value a) (← value b)
  | .rewrite p k a b => return .rewrite p k (← value a) (← tree type vars b)
  | .arrow p o ps t => let (ps,vars) ← params vars ps; return .arrow p o ps (← tree true vars t)
  | .lam p ps b => let (ps,vars) ← params vars ps; return .lam p ps (← tree type vars b)
  | .tuple p a b =>
    if type then
      let (as,vars) ← params vars [a]
      return .tuple p (as.headD (.mk p none default none)) (← tree true vars b)
    let .mk q u x t := a
    let t ← t.mapM value
    let (x,_) ← enter vars x
    return .tuple p (.mk q u x t) (← value b)
  | .cases p x e arms =>
    let x ← value x
    let (e,vars) ← enter vars e
    return .cases p x e (← arms.mapM fun (q,b) => do let (q,vars) ← pat s vars q; return (q,← tree type vars b))
  | .bind p u q t x b =>
    let t ← t.mapM (tree true vars)
    let x ← value x
    let (q,vars) ← pat s vars q
    return .bind p u q t x (← tree type vars b)

/-- Parameters, each in scope of what follows it. -/
private partial def params (vars : Locals) : List Param → Read (List (Param Name) × Locals)
  | [] => return ([],vars)
  | .mk p u x t::ps => do
    let t ← t.mapM (tree true vars)
    let (x,vars) ← enter vars x
    let (ps,vars) ← params vars ps
    return (.mk p u x t::ps,vars)
end

private def enterAll (xs : List String) : Read (List Name × Locals) :=
  xs.foldlM (fun (ys,vars) x => do let (y,vars) ← enter vars x; return (ys ++ [y],vars)) ([],[])

def Item.resolve (i : Item) : Resolved :=
  let go : Read (Item Name) := match i with
    | .use p x => return .use p x
    | .data d => do
      let (ts,vars) ← enterAll d.tparams
      let (ix,_) ← params s vars d.indices
      let ctors ← d.ctors.mapM (·.mapM fun c => do
        let (fields,vars) ← params s vars c.fields
        return {c with fields, result := ← c.result.mapM (tree s true vars)})
      return .data {d with tparams := ts, indices := ix, ctors}
    | .fn d => do
      let (ts,vars) ← enterAll d.tparams
      let (ps,vars) ← params s vars d.params
      return .fn {d with tparams := ts, params := ps, out := ← d.out.mapM (tree s true vars), body := ← d.body.mapM (tree s false vars)}
  let (i,r) := go.run {}
  ⟨i,r.shown⟩

/-- A value written outside of all declarations. -/
def Syn.resolve (e : Syn) : Syn Name := ((tree s false [] e).run {}).1

/-! Writing. -/

/-- The shortest name for a declaration here: with its module only where the
name alone would mean something else. -/
private def Place.word (y : Name) : Read String := do
  let (type,from_,x) := match y with
    | .bound _ => (false,[],"")
    | .decl ks x => (true,ks,x)
    | .ctor ks x => (false,ks.map Prod.snd,x)
  let alone ← outside s type x
  return match (from_.map fun k => (k.splitOn ".").headD "").eraseDups with
    | [k] => if alone == y then x else k ++ "." ++ lastName x
    | _ => x

/-- `x` with primes, until nobody has the name. -/
private def fresh (used : List String) (x : String) : String :=
  let xs := (List.range (used.length+1)).map fun n => x ++ String.ofList (List.replicate (n+1) '\'')
  (xs.find? (!used.contains ·)).getD x

/-- A declaration with written names, to stand in the module of `s`. Variables
hide each other as in the source, so it is enough to keep them apart from the
declarations. A new name is one that nothing here has. -/
def Resolved.write (r : Resolved) : Item :=
  let go : Read Item := do
    let mut words : Std.HashMap Name String := {}
    for x in r.item.names do
      unless words.contains x do match x with
        | .bound i => words := words.insert x (r.shown[i]?.getD "")
        | _ => words := words.insert x (← Place.word s x)
    let decls := words.toList.filterMap fun | (.decl ..,x) => some x | _ => none
    let mut used := words.toList.map Prod.snd
    let mut new : List (String × String) := []
    for x in (words.toList.filterMap fun | (.bound _,x) => some x | _ => none).eraseDups do
      if decls.contains x then
        let y := fresh used x
        used := y::used
        new := (x,y)::new
    let name := fun (x : Name) =>
      let w := words.getD x ""
      if x matches .bound _ then (new.lookup w).getD w else w
    return Id.run (r.item.walk (m := Id) name (fun p x ts => .name p (name x) ts) name)
  (go.run {}).1

/-- A declaration that was made and not read: its variables are numbers, and each
one that is used gets a name of its own to be written with. -/
def Resolved.apart (r : Resolved) : Resolved := Id.run do
  let keep := fun (x : Name) => (modifyGet fun xs => (x,xs ++ [x]) : StateM (List Name) Name)
  let spoken := (r.item.walk (m := StateM (List Name)) pure (fun p x ts => return .name p (← keep x) ts) pure |>.run []).2
  let binds := r.item.names.filterMap fun | .bound i => some i | _ => none
  let mut used : List String := []
  let mut shown := r.shown
  for i in binds.eraseDups do
    let x := shown[i]?.getD ""
    -- Where it is only introduced it needs no name.
    if x == "" && !spoken.contains (.bound i) then continue
    let x := if x == "" then "x" else x
    let y := if used.contains x then fresh used x else x
    used := y::used
    shown := shown.setIfInBounds i y
  return {r with shown}

/-- The program with each name written once: without its module where that changes
nothing, and with no variable that has the name of a declaration used beside it. -/
def oneName (all : List Module) : List Module :=
  let index := ImportIndex.index all
  all.map fun m =>
    let s : Place := {all, home := m, view := Thunk.mk fun _ => index.get m, rows := some (Thunk.mk fun _ => ⟨_,rfl⟩)}
    {m with items := m.items.map fun i => (i.resolve s).write s}

end Surface
