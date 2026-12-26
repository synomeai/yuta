import Yuta.Surface.Syntax

/-! What a program means, read off the syntax and nothing else. No kernel term,
declaration or check occurs here, so a translation can be held against it.

A value is a tree. `evalAt n` runs an expression in at most `n` nested steps;
`none` says that it needs more, or that it has no value. A type means which
trees belong to it and which two of them are the same, and a proposition is a
type whose values say nothing but that it holds. -/
namespace Surface.Meaning

inductive Val where
  | con (c : String) (args : List Val)
  | pair (x y : Val)
  /-- All proofs of equations are one value. -/
  | proof
  /-- A function: the module it was written in, what its names mean, the
  parameters still to come and the body. -/
  | fn (home : String) (vars : List (String × Val)) (params : List String) (body : Syn)
  deriving Inhabited

/-- Source interpretation has its own traversal of the import graph. It
uses no elaboration tables. Candidate order has no semantic significance. -/
def opened (m : Module) : List String :=
  m.items.filterMap (fun | .use _ x => some x | _ => none) ++ m.via.toList ++ m.of.toList

def near (all : List Module) : Nat → List String → List String
  | 0,ms => ms
  | n+1,ms => near all n (ms ++ (ms.flatMap fun x =>
      ((all.find? (·.name == x)).map opened).getD []).filter (!ms.contains ·)).eraseDups

private def only : List α → Option α
  | [a] => some a
  | _ => none

theorem onlyMem {xs : List α} {a} (h : only xs = some a) : a ∈ xs := by
  unfold only at h
  split at h
  · cases h; exact .head _
  · cases h

/-- Independent interpretation on parsed modules. A declaration of the
current module wins. Else compare all providers, counting a filled Spec
and the implementation of that name only once. -/
def named (all : List Module) (home x : String) (pick : String → Item → Option α) : Option (String × α) := do
  let m ← all.find? (·.name == home)
  if let some d := m.items.findSome? (pick (bare home x)) then return (home,d)
  let offers := (near all all.length [home]).filterMap fun k => do
    let n ← all.find? (·.name == k)
    let pick := pick (bare k x)
    let i ← n.items.find? fun i => (pick i).isSome
    let hole := match i with
      | .fn d => d.body.isNone
      | .data d => d.ctors.isNone
      | _ => false
    return (n, hole, ← pick i)
  only (offers.filterMap fun (n,hole,d) =>
    if hole && offers.any (fun o => o.1.of == some n.name) then none else some (n.name,d))

/-- Without an expected type two constructors with the same spelling are
ambiguous even in one module. -/
private def constructorOwner (all : List Module) (home c : String) : Option (String × DataDecl) :=
  let sight := near all all.length [home]
  only (all.flatMap fun m =>
    if !sight.contains m.name then [] else m.items.filterMap fun
      | .data d => if (d.ctors.getD []).any (·.name == c) then some (m.name,d) else none
      | _ => none)

/-- The module that fills a hole of `spec`. -/
def filler (all : List Module) (spec : String) (pick : Item → Option α) : Option (String × α) :=
  only (all.filterMap fun m =>
    if m.of == some spec then (m.items.findSome? pick).map (m.name,·) else none)

def fnItem (x : String) : Item → Option FnDecl
  | .fn d => if d.name == x then some d else none
  | _ => none

def dataItem (x : String) : Item → Option DataDecl
  | .data d => if d.name == x then some d else none
  | _ => none

/-- The declaration whose body runs. -/
def body (all : List Module) (home x : String) : Option (String × FnDecl) := do
  let (m,d) ← named all home x fnItem
  if d.body.isSome then return (m,d) else filler all m (fnItem d.name)

def paramName : Param → String
  | .mk _ _ "" (some (.name _ x [])) => x
  | a => a.name

/-- The names that a pattern gives to the parts of a value. -/
def fits : Pat → Val → Option (List (String × Val))
  | .wild _,_ => some []
  | .var _ x,v => some [(x,v)]
  | .tuple _ a b,.pair x y => return (← fits b y) ++ (← fits a x)
  | .tuple _ a b,.proof => return (← fits b .proof) ++ (← fits a .proof)
  | .ctor _ c ps,.con d vs => if c == d then go ps vs else none
  | _,_ => none
where
  go : List Pat → List Val → Option (List (String × Val))
    | [],[] => some []
    | p::ps,v::vs => return (← go ps vs) ++ (← fits p v)
    | _,_ => none

/-- The first arm that fits. -/
def choose (arms : List (Pat × Syn)) (v : Val) : Option (List (String × Val) × Syn) :=
  arms.findSome? fun (p,b) => (fits p v).map (·,b)

/-- The variable that a name means. Only a declaration takes type arguments. -/
def local_ (vars : List (String × α)) (x : String) (ts : List Syn) : Option α :=
  if ts.isEmpty then vars.lookup x else none

mutual
def evalAt (all : List Module) : Nat → String → List (String × Val) → Syn → Option Val
  | 0,_,_,_ => none
  | n+1,home,vars,e =>
    let go := evalAt all n home vars
    let declared := fun (x : String) => do
      let (m,d) ← body all home x
      let b ← d.body
      if d.params.isEmpty then evalAt all n m [] b else return .fn m [] (d.params.map paramName) b
    match e with
    | .name _ x ts =>
      match local_ vars x ts with
      | some v => some v
      | none =>
        if x == "refl" && ts.isEmpty then some .proof
        else if isUpper x then some (.con x [])
        else declared x
    | .call _ (.name p x ts) xs =>
      if (local_ vars x ts).isNone && special "absurd" x ts xs then none
      else if (local_ vars x ts).isNone && special "inject" x ts xs then some .proof
      else if (local_ vars x ts).isNone && isUpper x then return .con x (← xs.mapM go)
      else if (local_ vars x ts).isNone && x == "refl" then do applyAt all n (← declared x) (← xs.mapM go)
      else do applyAt all n (← go (.name p x ts)) (← xs.mapM go)
    | .call _ f xs => do applyAt all n (← go f) (← xs.mapM go)
    | .lam _ ps b => if ps.isEmpty then go b else some (.fn home vars (ps.map paramName) b)
    | .tuple _ a b => return .pair (← go (← a.ty)) (← go b)
    | .bind _ _ p _ x b => do
      let more ← fits p (← go x)
      evalAt all n home (more ++ vars) b
    | .cases _ x eq arms => do
      let (more,b) ← choose arms (← go x)
      evalAt all n home (more ++ (if eq == "" then [] else [(eq,.proof)]) ++ vars) b
    | .rewrite _ _ _ b => go b
    | .same .. | .arrow .. | .known .. | .hole .. => none

def applyAt (all : List Module) : Nat → Val → List Val → Option Val
  | _,v,[] => some v
  | _,.proof,_ => some .proof
  | 0,_,_ => none
  | n+1,.fn home vars ps b,v::vs =>
    match ps with
    | [] => none
    | [x] => do applyAt all n (← evalAt all n home ((x,v)::vars) b) vs
    | x::ps => applyAt all n (.fn home ((x,v)::vars) ps b) vs
  | _,_,_ => none
end

/-- Something that may have a value. Types only name computations, so that
reading a type never runs one. -/
abbrev Comp := Nat → Option Val

def Comp.gives (c : Comp) (v : Val) : Prop := ∃ n, c n = some v

/-- `e ⇓ v`, for an expression of module `home`. -/
def Runs (all : List Module) (home : String) (vars : List (String × Val)) (e : Syn) (v : Val) : Prop :=
  Comp.gives (fun n => evalAt all n home vars e) v

/-- A type, as written, with its names resolved. How often a value may be used
says nothing about which values there are, so it is not part of this. -/
inductive Ty where
  /-- A declared type: its module and name, its type arguments and its indices. -/
  | data (home name : String) (args : List Ty) (ix : List Comp)
  | pi (a : Ty) (b : Comp → Ty)
  | sigma (a : Ty) (b : Comp → Ty)
  | eq (a : Ty) (x y : Comp)
  /-- Not a type, or one whose equations are at an unknown type. -/
  | bad
  deriving Inhabited

mutual
/-- What two readings of one type say together, where one of them may not know a
part: `O` alone does not tell of what it is a list. -/
def Ty.or : Ty → Ty → Ty
  | .bad,t => t
  | .data m x as ix,.data _ _ bs _ => .data m x (Ty.orAll as bs) ix
  | .pi a b,.pi c d => .pi (a.or c) fun v => (b v).or (d v)
  | .sigma a b,.sigma c d => .sigma (a.or c) fun v => (b v).or (d v)
  | t,_ => t
def Ty.orAll : List Ty → List Ty → List Ty
  | a::as,b::bs => a.or b :: Ty.orAll as bs
  | as,_ => as
end

/-- What names mean inside a type. -/
structure Names where
  home : String
  types : List (String × Ty) := []
  vars : List (String × Comp × Ty) := []

def Names.put (s : Names) (x : String) (c : Comp) (a : Ty) : Names := {s with vars := (x,c,a)::s.vars}

def Names.run (all : List Module) (s : Names) (e : Syn) : Comp := fun n => do
  evalAt all n s.home (← s.vars.mapM fun (x,c,_) => return (x,← c n)) e

/-- All that is learned about each name. -/
def gather (ps : List String) (found : List (String × Ty)) : List (String × Ty) :=
  ps.map fun p => (p,((found.filter (·.1 == p)).map (·.2)).foldl Ty.or .bad)

/-- Type arguments that were left out, read off the type of an argument. -/
def learn (ps : List String) : Nat → Syn → Ty → List (String × Ty)
  | 0,_,_ => []
  | n+1,t,a => match t,a with
    | .name _ x [],_ => if ps.contains x then [(x,a)] else []
    | .name _ _ ts,.data _ _ args _ | .call _ (.name _ _ ts) _,.data _ _ args _ => (ts.zip args).flatMap fun (t,a) => learn ps n t a
    | .arrow p o (b::bs) t,.pi x y =>
      ((b.ty.map (learn ps n · x)).getD []) ++ learn ps n (if bs.isEmpty then t else .arrow p o bs t) (y fun _ => none)
    | .tuple _ b t,.sigma x y => ((b.ty.map (learn ps n · x)).getD []) ++ learn ps n t (y fun _ => none)
    | _,_ => []

mutual
/-- The type that an expression in type position means. The number bounds the
nesting of types and signatures, never a computation. -/
def typeAt (all : List Module) : Nat → Names → Syn → Ty
  | 0,_,_ => .bad
  | n+1,s,e =>
    let go := typeAt all n s
    let declared := fun (x : String) (ts xs : List Syn) => match named all s.home x dataItem with
      | none => .bad
      | some (m,d) =>
        let (m,_) := if d.ctors.isSome then (m,d) else (filler all m (dataItem d.name)).getD (m,d)
        .data m d.name (ts.map go) (xs.map (s.run all))
    match e with
    | .same _ a b =>
      match inferAt all n s a,inferAt all n s b with
      | none,none => .bad
      | t,u => .eq ((t.getD .bad).or (u.getD .bad)) (s.run all a) (s.run all b)
    | .arrow _ _ [] t => go t
    | .arrow p o (a::ps) t =>
      let x := (a.ty.map go).getD .bad
      .pi x fun c => typeAt all n (s.put a.name c x) (if ps.isEmpty then t else .arrow p o ps t)
    | .tuple _ a t =>
      let x := (a.ty.map go).getD .bad
      .sigma x fun c => typeAt all n (s.put a.name c x) t
    | .name _ x ts => match s.types.lookup x with
      | some t => t
      | none => declared x ts []
    | .call _ (.name _ x ts) xs => declared x ts xs
    | _ => .bad

/-- The type of an expression that shows it. -/
def inferAt (all : List Module) : Nat → Names → Syn → Option Ty
  | 0,_,_ => none
  | n+1,s,e =>
    let known := fun (ps : List String) (ts : List Syn) (as : List Param) (xs : List Syn) =>
      if ts.isEmpty then gather ps <| (as.zip xs).flatMap fun (a,x) => match a.ty,inferAt all n s x with
        | some t,some b => learn ps n t b
        | _,_ => []
      else ps.zip (ts.map (typeAt all n s))
    let result := fun (x : String) (ts xs : List Syn) => do
      let (m,d) ← named all s.home x fnItem
      let rest := d.params.drop xs.length
      let types := known d.tparams ts d.params xs
      let s' := (d.params.zip xs).foldl (fun (t : Names) (a,x) =>
        t.put a.name (s.run all x) ((a.ty.map (typeAt all n t)).getD .bad)) {home := m, types}
      let out ← d.out
      return typeAt all n s' (if rest.isEmpty then out else .arrow d.pos false rest out)
    let built := fun (c : String) (xs : List Syn) => do
      let (m,d) ← constructorOwner all s.home c
      let k ← (d.ctors.getD []).find? (·.name == c)
      let types := known d.tparams [] k.fields xs
      let args := d.tparams.map fun p => (types.lookup p).getD .bad
      let s' := (k.fields.zip xs).foldl (fun (t : Names) (a,x) =>
        t.put a.name (s.run all x) ((a.ty.map (typeAt all n t)).getD .bad)) {home := m, types}
      match k.result with
      | some (.call _ _ ix) => return Ty.data m d.name args (ix.map (s'.run all))
      | _ => return Ty.data m d.name args []
    match e with
    | .name _ x ts => match local_ s.vars x ts with
      | some (_,t) => some t
      | none => if x == "refl" && ts.isEmpty then none else if isUpper x then built x [] else result x ts []
    | .call _ (.name _ x ts) xs =>
      match local_ s.vars x ts with
      | some (_,t) => along (s.run all) t xs
      | none =>
        if special "absurd" x ts xs || special "inject" x ts xs then none
        else if isUpper x then built x xs else do
          let (_,d) ← named all s.home x fnItem
          let k := d.params.length
          along (s.run all) (← result x ts (xs.take k)) (xs.drop k)
    | .call _ f xs => do along (s.run all) (← inferAt all n s f) xs
    | .tuple _ a b => return .sigma (← inferAt all n s (← a.ty)) (fun _ => ((inferAt all n s b).getD .bad))
    | _ => none
where
  along (run : Syn → Comp) : Ty → List Syn → Option Ty
    | t,[] => some t
    | .pi _ b,x::xs => along run (b (run x)) xs
    | _,_ => none
end

/-- What the declared types mean: when two trees are the same value of one. -/
abbrev Declared := String → String → List Ty → List Comp → Val → Val → Prop

/-- When two values of a type are the same. A value belongs to a type when it
is the same as itself. Functions are the same when they agree on every
argument, whatever their text. -/
def Same (all : List Module) (D : Declared) : Ty → Val → Val → Prop
  | .data m x args ix,v,w => D m x args ix v w
  | .pi a b,f,g => ∀ v w, Same all D a v w →
      ∃ x y, Comp.gives (applyAt all · f [v]) x ∧ Comp.gives (applyAt all · g [w]) y ∧ Same all D (b fun _ => some v) x y
  | .sigma a b,p,q => ∃ x y u v, p = .pair x y ∧ q = .pair u v ∧ Same all D a x u ∧ Same all D (b fun _ => some x) y v
  | .eq a x y,_,_ => ∃ v w, x.gives v ∧ y.gives w ∧ Same all D a v w
  | .bad,_,_ => False

/-- The fields of a constructor, each read after the ones before it. -/
def Fields (all : List Module) (D : Declared) (n : Nat) : Names → List Param → List Val → List Val → (Names → Prop) → Prop
  | s,[],[],[],k => k s
  | s,a::as,v::vs,w::ws,k =>
    let t := (a.ty.map (typeAt all n s)).getD .bad
    Same all D t v w ∧ Fields all D n (s.put a.name (fun _ => some v) t) as vs ws k
  | _,_,_,_,_ => False

/-- Two lists of indices are the same, each at the type that the declaration
gives it. Equal text is not asked: `At(f)` and `At(g)` are one type when `f`
and `g` agree on every argument. -/
def Places (all : List Module) (D : Declared) (n : Nat) : Names → List Param → List Comp → List Comp → Prop
  | _,[],[],[] => True
  | s,a::as,x::xs,y::ys =>
    let t := (a.ty.map (typeAt all n s)).getD .bad
    (∃ v w, x.gives v ∧ y.gives w ∧ Same all D t v w) ∧ Places all D n (s.put a.name x t) as xs ys
  | _,_,_,_ => False

/-- `D` reads every declaration as it is written: a value is a constructor of
the type with fields of their types, and it lies at the indices that the
constructor states. `n` must be enough for every type of the program. -/
def Reads (all : List Module) (n : Nat) (D : Declared) : Prop :=
  ∀ m x args ix v w, D m x args ix v w ↔
    ∃ (md : Module) (d : DataDecl) (c : Ctor) (vs ws : List Val),
      all.find? (·.name == m) = some md ∧ md.items.findSome? (dataItem x) = some d ∧
      (d.ctors.getD []).find? (·.name == c.name) = some c ∧ v = .con c.name vs ∧ w = .con c.name ws ∧
      Fields all D n {home := m, types := d.tparams.zip args} c.fields vs ws fun s =>
        let start : Names := {home := m, types := d.tparams.zip args}
        match c.result with
        | some (.call _ _ rs) => Places all D n start d.indices (rs.map (s.run all)) ix
        | _ => ix = []

/-- The type that a declaration states, for given type arguments. A filler
takes it from the hole. -/
def stated (all : List Module) (n : Nat) (m : Module) (d : FnDecl) (args : List Ty) : Ty :=
  let (home,d) := ((m.of.bind fun s => do
    let h ← (← all.find? (·.name == s)).items.findSome? (fnItem d.name)
    if h.body.isNone then return (s,h) else none).getD (m.name,d))
  typeAt all n {home, types := d.tparams.zip args} (.arrow d.pos false d.params (d.out.getD default))

/-- A law holds when some value belongs to the proposition that it states. -/
def Holds (all : List Module) (D : Declared) (t : Ty) : Prop := ∃ v, Same all D t v v

/-! ### One meaning -/

/-- `y` says at least what `x` says. -/
def Below (x y : Option α) : Prop := ∀ v, x = some v → y = some v

theorem Below.refl (x : Option α) : Below x x := fun _ h => h
theorem Below.bind {x y : Option α} {f g : α → Option β} (h : Below x y) (k : ∀ a, Below (f a) (g a)) : Below (x.bind f) (y.bind g) := by
  intro v e
  obtain ⟨a,p,q⟩ := Option.bind_eq_some_iff.mp e
  rw [h a p]; exact k a v q
theorem Below.mapM {f g : α → Option β} (k : ∀ a, Below (f a) (g a)) : ∀ xs : List α, Below (xs.mapM f) (xs.mapM g)
  | [] => by simp [Below]
  | x::xs => by
    simp only [List.mapM_cons]
    exact Below.bind (k x) fun a => Below.bind (Below.mapM k xs) fun _ => .refl _

theorem more (all : List Module) : ∀ n, (∀ home vars e, Below (evalAt all n home vars e) (evalAt all (n+1) home vars e)) ∧
    ∀ f vs, Below (applyAt all n f vs) (applyAt all (n+1) f vs)
  | 0 => by
    refine ⟨fun _ _ _ _ h => by simp [evalAt] at h,fun f vs v h => ?_⟩
    cases vs <;> cases f <;> simp_all [applyAt]
  | n+1 => by
    obtain ⟨ev,ap⟩ := more all n
    constructor
    · intro home vars e
      rw [evalAt.eq_def all (n+1),evalAt.eq_def all (n+1+1)]
      cases e with
      | name p x ts =>
        dsimp only
        split; exact .refl _
        split; exact .refl _
        split; exact .refl _
        exact .bind (.refl _) fun a => .bind (.refl _) fun b => by split; exact ev _ _ _; exact .refl _
      | call p f xs =>
        have xs' := fun ys => Below.mapM (ev home vars) ys
        cases f with
        | name q x ts =>
          dsimp only
          split; exact .refl _
          split; exact .refl _
          split; exact Below.bind (xs' xs) fun _ => .refl _
          split
          · exact Below.bind (.bind (.refl _) fun _ => .bind (.refl _) fun _ => by split; exact ev _ _ _; exact .refl _) fun _ => Below.bind (xs' xs) fun _ => ap _ _
          exact Below.bind (ev _ _ _) fun _ => Below.bind (xs' xs) fun _ => ap _ _
        | _ => exact Below.bind (ev _ _ _) fun _ => Below.bind (xs' xs) fun _ => ap _ _
      | tuple p a b => exact .bind (.refl _) fun _ => Below.bind (ev _ _ _) fun _ => Below.bind (ev _ _ _) fun _ => .refl _
      | bind p u q t x b => exact Below.bind (ev _ _ _) fun _ => .bind (.refl _) fun _ => ev _ _ _
      | cases p x eq arms => exact Below.bind (ev _ _ _) fun _ => .bind (.refl _) fun _ => ev _ _ _
      | rewrite p b e x => exact ev _ _ _
      | lam p ps b => dsimp only; split; exact ev _ _ _; exact .refl _
      | _ => exact .refl _
    · intro f vs
      rw [applyAt.eq_def all (n+1),applyAt.eq_def all (n+1+1)]
      cases vs with
      | nil => exact .refl _
      | cons v vs =>
        cases f with
        | fn home vars ps b =>
          dsimp only
          split
          · exact .refl _
          · exact Below.bind (ev _ _ _) fun _ => ap _ _
          · exact ap _ _
        | _ => exact .refl _

theorem mono (all : List Module) {n m} (le : n ≤ m) : ∀ home vars e, Below (evalAt all n home vars e) (evalAt all m home vars e) := by
  induction le with
  | refl => intros; exact .refl _
  | step _ ih => intro h vs e v p; exact (more all _).1 h vs e v (ih h vs e v p)

/-- An expression has at most one value. -/
theorem Runs.unique {all home vars e v w} (p : Runs all home vars e v) (q : Runs all home vars e w) : v = w := by
  obtain ⟨n,p⟩ := p; obtain ⟨m,q⟩ := q
  have a := mono all (Nat.le_max_left n m) home vars e v p
  have b := mono all (Nat.le_max_right n m) home vars e w q
  simpa using a.symm.trans b
/-! ### What a translation must give

Nothing here says how the kernel keeps its declarations. It has terms that
apply to each other, and some terms compute to a constructor or to a pair. -/

structure Target where
  Term : Type
  app : Term → Term → Term
  /-- The two compute to a common term. -/
  same : Term → Term → Prop
  /-- The term computes to this constructor: the module and the data declaration
  that have it in the source, and its name there. -/
  builds : Term → String → String → String → List Term → Prop
  pairs : Term → Term → Term → Prop

/-- Which values the terms of the declared types stand for. -/
abbrev Target.Data (K : Target) := String → String → List Ty → List Comp → Val → K.Term → Prop

/-- The term stands for the value. For functions: at every argument that some
term stands for, the source has a value, and the applied term stands for it. A
term for an equation says that both sides have the same value. -/
def Target.Stands (K : Target) (all : List Module) (D : Declared) (R : K.Data) : Ty → Val → K.Term → Prop
  | .data m x args ix,v,t => R m x args ix v t
  | .pi a b,f,t => ∀ v u, K.Stands all D R a v u →
      ∃ w, Comp.gives (applyAt all · f [v]) w ∧ K.Stands all D R (b fun _ => some v) w (K.app t u)
  | .sigma a b,p,t => ∃ x y u w, p = .pair x y ∧ K.pairs t u w ∧
      K.Stands all D R a x u ∧ K.Stands all D R (b fun _ => some x) y w
  | .eq a x y,_,_ => ∃ v w, x.gives v ∧ y.gives w ∧ Same all D a v w
  | .bad,_,_ => False

/-- Two types mean the same. -/
def Target.Alike (K : Target) (all : List Module) (D : Declared) (R : K.Data) (a b : Ty) : Prop :=
  (∀ v w, Same all D a v w ↔ Same all D b v w) ∧ ∀ v t, K.Stands all D R a v t ↔ K.Stands all D R b v t

/-- The declarations of `own` are read as `Reads` does, with a term on one side.
A type of another module fills a hole or a type parameter. What its terms look
like is then not known here, and any relation may be given for it that keeps
three things: the value is one of the type, computation of the term, and types
that mean the same. -/
def Target.Renders (K : Target) (own all : List Module) (n : Nat) (D : Declared) (R : K.Data) : Prop :=
  (∀ m x args ix v t, R m x args ix v t → D m x args ix v v) ∧
  (∀ m x args ix v t u, K.same t u → R m x args ix v t → R m x args ix v u) ∧
  (∀ (md : Module) (d : DataDecl) (args : List (Ty × Ty)) ix iy v t, md ∈ all → md.items.findSome? (dataItem d.name) = some d →
    (∀ a ∈ args, K.Alike all D R a.1 a.2) → Places all D n {home := md.name, types := d.tparams.zip (args.map (·.1))} d.indices ix iy →
    R md.name d.name (args.map (·.1)) ix v t → R md.name d.name (args.map (·.2)) iy v t) ∧
  ∀ (md : Module) (d : DataDecl), md ∈ own → own.find? (·.name == md.name) = some md → md.items.findSome? (dataItem d.name) = some d → d.ctors.isSome = true →
    ∀ args ix v t, R md.name d.name args ix v t ↔ D md.name d.name args ix v v ∧
      ∃ (c : Ctor) (vs : List Val) (ts : List K.Term),
        (d.ctors.getD []).find? (·.name == c.name) = some c ∧ v = .con c.name vs ∧ K.builds t md.name d.name c.name ts ∧
        fields {home := md.name, types := d.tparams.zip args} n R c.fields vs ts
where
  fields (s : Names) (n : Nat) (R : K.Data) : List Param → List Val → List K.Term → Prop
    | [],[],[] => True
    | a::as,v::vs,t::ts =>
      let b := (a.ty.map (typeAt all n s)).getD .bad
      K.Stands all D R b v t ∧ fields (s.put a.name (fun _ => some v) b) n R as vs ts
    | _,_,_ => False

/-- The term `t` for a declaration stands for some value of the type that the
source states, at the types `args` for its type parameters. For a function this
is the value that its source runs to; for a law it says that the law holds. -/
def Target.Gives (K : Target) (all : List Module) (n : Nat) (D : Declared) (R : K.Data) (m : Module) (d : FnDecl) (args : List Ty) (t : K.Term) : Prop :=
  ∃ v, K.Stands all D R (stated all n m d args) v t ∧ (d.law = false → Runs all m.name [] (.name d.pos d.name []) v)

/-- The specification, for modules that may have holes. `more` are any modules
that fill them, and `made` relates a declaration to its term once the holes are
filled. If the terms put into the holes stand for what `more` says, then the
terms of all other declarations stand for what they say. Nothing is asked of how
`more` was translated, so it is one statement about a finished program (`more`
is empty), about a part that was checked by itself, and about exchange. -/
def Target.Faithful (K : Target) (own more : List Module) (n : Nat) (made : Module → FnDecl → List Ty → K.Term → Prop) : Prop :=
  let all := own ++ more
  ∀ D R, Reads all n D → K.Renders own all n D R →
    (∀ m ∈ own, ∀ d, .fn d ∈ m.items → d.body = none → ∀ args t, made m d args t → K.Gives all n D R m d args t) →
    ∀ m ∈ own, ∀ d, .fn d ∈ m.items → d.body.isSome = true → ∀ args t, made m d args t → K.Gives all n D R m d args t

end Surface.Meaning
