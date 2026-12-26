import YutaUsage.Mode

/-! One grammar for Spec, Impl, Proof and Library. The role of a module only
decides whether it may leave a declaration open; it never changes how a type,
a function or a proof is written. -/
namespace Surface
open YutaUsage (Mode)

structure Pos where
  file : String := ""
  line : Nat := 0
  col : Nat := 0
  deriving Inhabited, BEq, Repr

inductive Pat where
  | wild (p : Pos)
  | var (p : Pos) (x : String)
  | ctor (p : Pos) (c : String) (args : List Pat)
  | tuple (p : Pos) (a b : Pat)
  deriving Inhabited, Repr

/-- A closed type, as an argument of another one: a name qualified by its
module, such as `List[Page]`, a pair or a function. Usage is written out, so
equal types are equal here. A function of several parameters is nested. -/
inductive TRef where
  | mk (key : String) (args : List TRef)
  | pair (b c : Mode) (x y : TRef)
  | fn (once : Bool) (m : Mode) (x y : TRef)
  deriving BEq, Repr, Inhabited

/-- Empty for a pair or a function. -/
def TRef.key : TRef → String | .mk k _ => k | _ => ""
def TRef.args : TRef → List TRef | .mk _ a => a | .pair _ _ x y | .fn _ _ x y => [x,y]
partial def TRef.size (t : TRef) : Nat := t.args.foldl (fun n a => n + a.size) 1
partial def TRef.anyKey (p : String → Bool) (t : TRef) : Bool := p t.key || t.args.any (anyKey p)
partial def TRef.holds (u t : TRef) : Bool := t == u || t.args.any (holds u)
def TRef.named : TRef → Bool | .mk .. => true | _ => false

mutual
inductive Syn where
  /-- A type already resolved, never written in source. -/
  | known (t : TRef)
  | name (p : Pos) (x : String) (targs : List Syn)
  | call (p : Pos) (f : Syn) (args : List Syn)
  | same (p : Pos) (a b : Syn)
  | arrow (p : Pos) (once : Bool) (params : List Param) (out : Syn)
  | tuple (p : Pos) (a : Param) (b : Syn)
  | lam (p : Pos) (params : List Param) (body : Syn)
  /-- With a name, each arm also gets the equation between `x` and its pattern. -/
  | cases (p : Pos) (x : Syn) (eq : String) (arms : List (Pat × Syn))
  | bind (p : Pos) (usage : Option Mode) (pat : Pat) (ty : Option Syn) (x body : Syn)
  | rewrite (p : Pos) (back : Bool) (e body : Syn)
  /-- `?name`: a part still to be written. -/
  | hole (p : Pos) (x : String)
/-- A missing name is empty. A missing type comes from the hole being filled
or from the expected function type. -/
inductive Param where
  | mk (p : Pos) (usage : Option Mode) (name : String) (ty : Option Syn)
end
deriving instance Inhabited for Syn
deriving instance Inhabited for Param

def Param.pos : Param → Pos | .mk p .. => p
def Param.usage : Param → Option Mode | .mk _ u .. => u
def Param.name : Param → String | .mk _ _ x _ => x
def Param.ty : Param → Option Syn | .mk _ _ _ t => t

/-- The parameters of `fn(x) { ... }`, where a lone name is the parameter and not its type. -/
def asNames (ps : List Param) : List Param := ps.map fun
  | .mk p u "" (some (.name _ x [])) => .mk p u x none
  | a => a

def Syn.pos : Syn → Pos
  | .known _ => {}
  | .name p .. | .call p .. | .same p .. | .arrow p .. | .tuple p .. | .lam p ..
  | .cases p .. | .bind p .. | .rewrite p .. | .hole p _ => p

def Pat.pos : Pat → Pos
  | .wild p | .var p _ | .ctor p .. | .tuple p .. => p

def Pos.show (p : Pos) : String := s!"{p.file}:{p.line}:{p.col}"

structure Ctor where
  pos : Pos
  name : String
  fields : List Param
  result : Option Syn := none
  deriving Inhabited

/-- `data` is information: it may be dropped and used again. `type` is a
resource, used exactly once. Without constructors either one is a hole. -/
structure DataDecl where
  pos : Pos
  name : String
  info : Bool
  tparams : List String := []
  indices : List Param := []
  ctors : Option (List Ctor)
  deriving Inhabited

/-- A function, or a law when its result is a proposition. Without a body it
is a hole. -/
structure FnDecl where
  pos : Pos
  name : String
  law : Bool
  tparams : List String := []
  params : List Param := []
  out : Option Syn
  body : Option Syn
  deriving Inhabited

inductive Item where
  | data (d : DataDecl)
  | fn (f : FnDecl)
  | use (p : Pos) (x : String)
  deriving Inhabited

def Item.name : Item → String
  | .data d => d.name
  | .fn f => f.name
  | .use _ x => x

def Item.pos : Item → Pos
  | .data d => d.pos
  | .fn f => f.pos
  | .use p _ => p

inductive Role where
  | spec | impl | proof | library
  deriving BEq, Inhabited, Repr

structure Module where
  pos : Pos
  role : Role
  name : String
  of : Option String := none
  via : Option String := none
  items : List Item
  deriving Inhabited

def isUpper (x : String) : Bool := x.front.isUpper

def Pat.binds : Pat → List String
  | .wild _ => []
  | .var _ x => [x]
  | .ctor _ _ args => (args.attach.map fun ⟨a,_⟩ => a.binds).flatten
  | .tuple _ a b => a.binds ++ b.binds

/-- Free names, with local binders removed. Used to order declarations and to
find recursion. -/
partial def Syn.refs (bound : List String) : Syn → List String
  | .known _ => []
  | .name _ x ts => (if bound.contains x then [] else [x]) ++ ts.flatMap (refs bound)
  | .call _ f xs => f.refs bound ++ xs.flatMap (refs bound)
  | .same _ a b => a.refs bound ++ b.refs bound
  | .arrow _ _ ps t => tel bound ps t
  | .lam _ ps t => tel bound (asNames ps) t
  | .tuple _ a b => tel bound [a] b
  | .cases _ x e arms => x.refs bound ++ arms.flatMap fun (p,b) => pat p ++ b.refs (e :: p.binds ++ bound)
  | .bind _ _ p t x b => (t.map (refs bound)).getD [] ++ x.refs bound ++ pat p ++ b.refs (p.binds ++ bound)
  | .rewrite _ _ e b => e.refs bound ++ b.refs bound
  | .hole .. => []
where
  tel (bound : List String) : List Param → Syn → List String
    | [],t => t.refs bound
    | p::ps,t => (p.ty.map (refs bound)).getD [] ++ tel (p.name::bound) ps t
  pat : Pat → List String
    | .ctor _ c xs => c :: xs.flatMap pat
    | .tuple _ a b => pat a ++ pat b
    | _ => []

/-- Whether a part of the body is still to be written. -/
partial def Syn.open_ : Syn → Bool
  | .hole .. => true
  | .call _ f xs => f.open_ || xs.any open_
  | .same _ a b | .rewrite _ _ a b | .bind _ _ _ _ a b => a.open_ || b.open_
  | .tuple _ a b => (a.ty.map open_).getD false || b.open_
  | .lam _ _ b => b.open_
  | .cases _ x _ arms => x.open_ || arms.any (·.2.open_)
  | _ => false

def telescopeRefs (bound : List String) (ps : List Param) (t : Syn) : List String :=
  Syn.refs.tel bound ps t

private def unit : Syn := .name {} "" []

def Item.refs : Item → List String
  | .use .. => []
  | .data d => telescopeRefs d.tparams d.indices unit ++
      (d.ctors.getD []).flatMap fun c => telescopeRefs d.tparams c.fields (c.result.getD unit)
  | .fn f => telescopeRefs f.tparams f.params (f.out.getD unit) ++
      telescopeRefs f.tparams f.params (f.body.getD unit)

end Surface
