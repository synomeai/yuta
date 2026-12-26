import Yuta.Kernel.Usage.Mode

/-! One grammar for Spec, Impl, Proof and Library. The role of a module only
decides whether it may leave a declaration open; it never changes how a type,
a function or a proof is written. -/
namespace Surface
open YutaUsage (Mode)

structure Pos where
  file : String := ""
  line : Nat := 0
  col : Nat := 0
  deriving Inhabited, BEq, Repr, Hashable

inductive Pat where
  | wild (p : Pos)
  | var (p : Pos) (x : String)
  | ctor (p : Pos) (c : String) (args : List Pat)
  | tuple (p : Pos) (a b : Pat)
  deriving Inhabited, BEq, Repr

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
def Param.asBinder : Param → Param
  | .mk p u "" (some (.name _ x [])) => .mk p u x none
  | a => a

def asNames (ps : List Param) : List Param := ps.map Param.asBinder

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
  /-- What it counts besides its fields: the `1` of `S(N) = 1`. -/
  adds : Option Nat := none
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

/-- A name written in digits. -/
def isNumeral (x : String) : Bool := x.front.isDigit

/-- The name without the module in front of it. -/
def lastName (x : String) : String := if x.toList.contains '.' then ((x.splitOn ".").getLast?).getD x else x

/-- What `x` is called inside the module `m`. Every declaration has two names,
`next` and `Talk.next`: the second one is the first one in `Talk` and nothing in
any other module. Where one of them is enough, the second is gone before this is
asked (`Yuta/Surface/Qualified.lean`). -/
def bare (m x : String) : String := if x.contains '.' && x.startsWith (m ++ ".") then (x.drop (m.length+1)).toString else x

/-- The name of a type or of a constructor. A constructor may be a number. -/
def isUpper (x : String) : Bool := (lastName x).front.isUpper || isNumeral x

/-- The smallest number that a constructor writes. A name that is a number says it. -/
def Ctor.least (c : Ctor) : Option Nat := c.adds <|> if isNumeral c.name then c.name.toNat? else none

def Pat.bindingSites : Pat → List (Pos × String)
  | .wild _ => []
  | .var p x => [(p,x)]
  | .ctor _ _ args => (args.attach.map fun ⟨a,_⟩ => a.bindingSites).flatten
  | .tuple _ a b => a.bindingSites ++ b.bindingSites

def Pat.binds (q : Pat) : List String := q.bindingSites.map Prod.snd

/-- One lexical walk. Record the binders introduced inside the expression,
not the surrounding parameters: recursion must tell them apart. A constructor
in a pattern is a reference, but cannot be a recursive call. -/
structure Occurrence where
  name : String
  bound : List String
  args : Option (List Syn)

partial def Syn.free (bound : List String) : Syn → List Occurrence
  | .known _ | .hole .. => []
  | .name _ x ts => headRef bound x ts []
  | .call _ (.name _ x ts) xs => headRef bound x ts xs ++ xs.flatMap (free bound)
  | .call _ f xs => f.free bound ++ xs.flatMap (free bound)
  | .same _ a b | .rewrite _ _ a b => a.free bound ++ b.free bound
  | .arrow _ _ ps t => tel bound ps t
  | .lam _ ps t => tel bound (asNames ps) t
  | .tuple _ a b => tel bound [a] b
  | .cases _ x e arms => x.free bound ++ arms.flatMap fun (p,b) =>
      pat bound p ++ b.free (e :: p.binds ++ bound)
  | .bind _ _ p t x b => (t.map (free bound)).getD [] ++ x.free bound ++
      pat bound p ++ b.free (p.binds ++ bound)
where
  headRef (bound : List String) (x : String) (ts xs : List Syn) : List Occurrence :=
    (if bound.contains x then [] else [⟨x,bound,some xs⟩]) ++ ts.flatMap (free bound)
  tel (bound : List String) : List Param → Syn → List Occurrence
    | [],t => t.free bound
    | p::ps,t => (p.ty.map (free bound)).getD [] ++ tel (p.name::bound) ps t
  pat (bound : List String) : Pat → List Occurrence
    | .ctor _ c xs => ⟨c,bound,none⟩ :: xs.flatMap (pat bound)
    | .tuple _ a b => pat bound a ++ pat bound b
    | _ => []

/-- Parameters of the surrounding function mask free uses without becoming
inner binders themselves. Constructor patterns do not look up variables. -/
def Syn.external (bound : List String) (t : Syn) : List Occurrence :=
  (t.free []).filter fun o => o.args.isNone || !bound.contains o.name

def Syn.refs (bound : List String) (t : Syn) : List String :=
  (t.external bound).map Occurrence.name

def Syn.callsOf (f : String) (params : List String) (t : Syn) : List (List Syn × List String) :=
  (t.external params).filterMap fun o => if o.name == f then o.args.map (·,o.bound) else none

theorem Syn.call_iff {f : String} {params : List String} {t : Syn} {xs bs} :
    (xs,bs) ∈ t.callsOf f params ↔ f ∉ params ∧ ⟨f,bs,some xs⟩ ∈ t.free [] := by
  constructor
  · intro h
    obtain ⟨⟨x,b,a⟩,mem,e⟩ := List.mem_filterMap.mp h
    obtain ⟨mem,k⟩ := List.mem_filter.mp mem
    cases a <;> simp at e
    obtain ⟨rfl,rfl,rfl⟩ := e
    exact ⟨by simpa using k,mem⟩
  · rintro ⟨h,mem⟩
    exact List.mem_filterMap.mpr ⟨⟨f,bs,some xs⟩,List.mem_filter.mpr ⟨mem,by simp [h]⟩,by simp⟩

theorem Syn.shadowed {f : String} {params : List String} (h : f ∈ params) (t : Syn) :
    t.callsOf f params = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  rintro ⟨xs,bs⟩ hz
  exact (call_iff.mp hz).1 h

theorem Syn.call_is_free {f : String} {params : List String} {t : Syn} {xs bs}
    (h : (xs,bs) ∈ t.callsOf f params) : f ∈ t.refs params := by
  obtain ⟨notBound,mem⟩ := call_iff.mp h
  exact List.mem_map.mpr ⟨⟨f,bs,some xs⟩,List.mem_filter.mpr ⟨mem,by simp [notBound]⟩,rfl⟩

/-- Whether a call means `k`, which is `absurd` or `inject`, and not a declared
function of that name: it has one argument and no type arguments. In the same
way, `refl` is a proof only where it is not called. -/
def special (k x : String) (ts xs : List Syn) : Bool := x == k && ts.isEmpty && xs.length == 1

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
  (Syn.free.tel bound ps t).map Occurrence.name

/-- The terms directly inside, each with whether it is the result of `e`. -/
def Syn.parts : Syn → List (Bool × Syn)
  | .call _ _ xs => xs.map (false,·)
  | .tuple _ a b => (a.ty.map (false,·)).toList ++ [(false,b)]
  | .lam _ _ b => [(true,b)]
  | .cases _ _ _ arms => arms.map fun (_,b) => (true,b)
  | .bind _ _ _ _ x b => [(false,x),(true,b)]
  | .rewrite _ _ _ b => [(true,b)]
  | _ => []

def Syn.withParts (e : Syn) (xs : List Syn) : Syn := match e with
  | .call p f _ => .call p f xs
  | .tuple p (.mk q u n (some _)) _ => .tuple p (.mk q u n (some (xs[0]?.getD default))) (xs[1]?.getD default)
  | .tuple p a _ => .tuple p a (xs[0]?.getD default)
  | .lam p ps _ => .lam p ps (xs[0]?.getD default)
  | .cases p x e arms => .cases p x e (arms.zip xs |>.map fun ((q,_),b) => (q,b))
  | .bind p u q t _ _ => .bind p u q t (xs[0]?.getD default) (xs[1]?.getD default)
  | .rewrite p b h _ => .rewrite p b h (xs[0]?.getD default)
  | e => e

private def unit : Syn := .name {} "" []

def Item.refs : Item → List String
  | .use .. => []
  | .data d => telescopeRefs d.tparams d.indices unit ++
      (d.ctors.getD []).flatMap fun c => telescopeRefs d.tparams c.fields (c.result.getD unit)
  | .fn f => telescopeRefs f.tparams f.params (f.out.getD unit) ++
      telescopeRefs f.tparams f.params (f.body.getD unit)

end Surface
