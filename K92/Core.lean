import research.K91AB

namespace Yuta.K92
open K7 Mixed K1

-- Raw de Bruijn indices. Declaration arguments and fields are oldest first.
-- A motive binds the indices followed by the value. A fold branch binds
-- ordinary fields, type-only children and then one result per child.
inductive T where
  | u (level : Nat)
  | v (index : Nat)
  | pi (calls : Calls) (mode : Mode) (dom body : T)
  | lam (calls : Calls) (mode : Mode) (dom body : T)
  | app (f x : T)
  | sigma (a b : Mode) (fst snd : T)
  | pack (ty x y : T)
  | split (x motive body : T)
  | fam (d : Nat) (params indices : List T)
  | mk (d tag : Nat) (params fields : List T)
  | elim (d : Nat) (fold : Bool) (value motive : T) (branches : List T)
  deriving BEq, Repr, Inhabited

structure Ctor where
  fields : List (Mode × T) := []
  kids : List (List T) := []
  result : List T := []
  deriving Inhabited, BEq

structure Decl where
  params : List T := []
  indices : List T := []
  ctors : List Ctor
  deriving Inhabited, BEq

abbrev Env := List Decl
def slots (c : Ctor) (fold : Bool) :=
  c.fields.length + c.kids.length * (if fold then 2 else 1)

-- Simultaneous capture-avoiding substitution. Unknown declarations are
-- rejected before elimination. This traversal never unfolds definitions.
def walk (e : Env) (σ : Nat → Nat → T) (depth : Nat) (t : T) : T :=
  match t with
  | .v i => if i < depth then .v i else σ depth (i-depth)
  | .u l => .u l
  | .pi k b a x => .pi k b (walk e σ depth a) (walk e σ (depth+1) x)
  | .lam k b a x => .lam k b (walk e σ depth a) (walk e σ (depth+1) x)
  | .sigma b c a x => .sigma b c (walk e σ depth a) (walk e σ (depth+1) x)
  | .app f x => .app (walk e σ depth f) (walk e σ depth x)
  | .pack a x y => .pack (walk e σ depth a) (walk e σ depth x) (walk e σ depth y)
  | .split x m y => .split (walk e σ depth x) (walk e σ (depth+1) m) (walk e σ (depth+2) y)
  | .fam i ps is => .fam i (ps.attach.map (fun x => walk e σ depth x.val)) (is.attach.map (fun x => walk e σ depth x.val))
  | .mk i c ps xs => .mk i c (ps.attach.map (fun x => walk e σ depth x.val)) (xs.attach.map (fun x => walk e σ depth x.val))
  | .elim i f x m bs =>
    let d := e[i]?.getD default
    .elim i f (walk e σ depth x) (walk e σ (depth+d.indices.length+1) m)
      (bs.attach.mapIdx fun j y => walk e σ (depth+slots (d.ctors[j]?.getD default) f) y.val)

termination_by sizeOf t
decreasing_by
  all_goals simp_wf
  all_goals first | omega | (have := List.sizeOf_lt_of_mem x.property; omega) | (have := List.sizeOf_lt_of_mem y.property; omega)

def liftT (e : Env) (n : Nat) := walk e (fun depth i => .v (i+n+depth)) 0
def substT (e : Env) (σ : Nat → T) := walk e (fun depth i => liftT e depth (σ i)) 0
def plug (e : Env) (xs : List T) :=
  let rev := xs.reverse
  substT e (fun i => rev[i]?.getD (.v (i-xs.length)))
-- Replace a declaration's free binders but retain the most recent n.
def keep (e : Env) (n : Nat) (xs : List T) :=
  plug e ((xs.map (liftT e n)) ++ (List.range n).reverse.map T.v)
-- Open a motive in an extended context. Outer variables skip the new locals.
def specialize (e : Env) (n : Nat) (xs : List T) :=
  let rev := xs.reverse
  substT e (fun i => rev[i]?.getD (.v (i-xs.length+n)))

inductive Error where
  | invalid | scope | mismatch | usage | capture | budget | missing | branch | erased
  deriving BEq, Repr, Inhabited
abbrev Result := Except Error
def demand (b : Bool) (err : Error := .invalid) : Result Unit :=
  if b then pure () else throw err
def get (xs : List α) (i : Nat) : Result α :=
  match xs[i]? with | some x => pure x | none => throw .scope

-- Bounded conversion. Exhaustion is distinct from a type mismatch.
def nf (e : Env) : Nat → T → Result T
  | 0,_ => throw .budget
  | n+1,t => do
    let go := nf e n
    match t with
    | .u _ | .v _ => pure t
    | .pi k b a x => return .pi k b (← go a) (← go x)
    | .lam k b a x => return .lam k b (← go a) (← go x)
    | .sigma b c a x => return .sigma b c (← go a) (← go x)
    | .pack a x y => return .pack (← go a) (← go x) (← go y)
    | .fam d ps is => return .fam d (← ps.mapM go) (← is.mapM go)
    | .mk d j ps xs => return .mk d j (← ps.mapM go) (← xs.mapM go)
    | .app f x =>
      match ← go f with
      | .lam _ _ _ body => go (plug e [x] body)
      | g => return .app g (← go x)
    | .split x m b =>
      match ← go x with
      | .pack _ a v => go (plug e [a,v] b)
      | y => return .split y (← go m) (← go b)
    | .elim d f x m bs =>
      match ← go x with
      | .mk i j _ xs =>
        demand (d == i)
        let c ← get (← get e i).ctors j
        let recs := if f then (xs.drop c.fields.length).map (fun y => T.elim d true y m bs) else []
        go (plug e (xs ++ recs) (← get bs j))
      | y => return .elim d f y (← go m) (← bs.mapM go)

-- Runtime slots for erased fields carry no payload. A ghost lambda is
-- removed by opening a vacant slot without consuming an argument.
inductive IR where
  | hole
  | typeOnly
  | v (i : Nat)
  | lam (b : IR)
  | capture (keep : List Bool) (b : IR)
  | ghost (b : IR)
  | app (f x : IR)
  | tag (j : Nat) (xs : List IR)
  | cases (fold : Bool) (x : IR) (bs : List (Nat × IR))
  deriving BEq, Repr, Inhabited

inductive Val where
  | empty
  | closure (code : IR) (saved : List Val)
  | tag (j : Nat) (xs : List Val)
  deriving Inhabited, Repr

-- K9.5h. Keep indices stable even when dropping references. An all-dead
-- environment can be dropped in full; the next binder still starts at 0.
def retain (mask : List Bool) (g : List Val) : List Val :=
  if mask.any id then mask.zipWith (fun keep x => if keep then x else .empty) g else []

-- Evaluation of a child reuses the lexical environment, without
-- appending the tree being visited to every closure.
mutual
def run : Nat → List Val → IR → Result Val
  | 0,_,_ => throw .budget
  | n+1,g,p => do
    match p with
    | .hole => return .empty
    | .typeOnly => throw .erased
    | .v i =>
      let x ← get g i
      if let .empty := x then throw .erased
      return x
    | .lam b => return .closure b g
    | .capture mask b => return .closure b (retain mask g)
    | .ghost b => run n (.empty :: g) b
    | .app f x =>
      let .closure b s ← run n g f | throw .invalid
      run n ((← run n g x)::s) b
    | .tag j xs => return .tag j (← xs.mapM (run n g))
    | .cases fold x bs => select n g fold bs (← run n g x)

def select : Nat → List Val → Bool → List (Nat × IR) → Val → Result Val
  | 0,_,_,_,_ => throw .budget
  | n+1,g,fold,bs,.tag j xs => do
    let (count,b) ← get bs j
    if fold then
      let ys ← (xs.drop count).mapM (select n g true bs)
      let args := xs.take count ++ List.replicate ys.length Val.empty ++ ys
      run n (args.reverse ++ g) b
    else run n (xs.reverse ++ g) b
  | _+1,_,_,_,_ => throw .invalid
end
end Yuta.K92
