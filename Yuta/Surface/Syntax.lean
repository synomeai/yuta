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

inductive Pat (ν : Type := String) where
  | wild (p : Pos)
  | var (p : Pos) (x : ν)
  | ctor (p : Pos) (c : ν) (args : List (Pat ν))
  | tuple (p : Pos) (a b : Pat ν)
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
inductive Syn (ν : Type := String) where
  /-- A type already resolved, never written in source. -/
  | known (t : TRef)
  | name (p : Pos) (x : ν) (targs : List (Syn ν))
  | call (p : Pos) (f : Syn ν) (args : List (Syn ν))
  | same (p : Pos) (a b : Syn ν)
  | arrow (p : Pos) (once : Bool) (params : List (Param ν)) (out : Syn ν)
  | tuple (p : Pos) (a : Param ν) (b : Syn ν)
  | lam (p : Pos) (params : List (Param ν)) (body : Syn ν)
  /-- With a name, each arm also gets the equation between `x` and its pattern. -/
  | cases (p : Pos) (x : Syn ν) (eq : ν) (arms : List (Pat ν × Syn ν))
  | bind (p : Pos) (usage : Option Mode) (pat : Pat ν) (ty : Option (Syn ν)) (x body : Syn ν)
  | rewrite (p : Pos) (back : Bool) (e body : Syn ν)
  /-- `?name`: a part still to be written. -/
  | hole (p : Pos) (x : String)
/-- A missing name is empty, also where `_` is written. A missing type comes from the hole being filled
or from the expected function type. -/
inductive Param (ν : Type := String) where
  | mk (p : Pos) (usage : Option Mode) (name : ν) (ty : Option (Syn ν))
end
deriving instance Inhabited for Syn
deriving instance Inhabited for Param

def Param.pos : Param ν → Pos | .mk p .. => p
def Param.usage : Param ν → Option Mode | .mk _ u .. => u
def Param.name : Param ν → ν | .mk _ _ x _ => x
def Param.ty : Param ν → Option (Syn ν) | .mk _ _ _ t => t

def Syn.pos : Syn → Pos
  | .known _ => {}
  | .name p .. | .call p .. | .same p .. | .arrow p .. | .tuple p .. | .lam p ..
  | .cases p .. | .bind p .. | .rewrite p .. | .hole p _ => p

def Pat.pos : Pat → Pos
  | .wild p | .var p _ | .ctor p .. | .tuple p .. => p

def Pos.show (p : Pos) : String := s!"{p.file}:{p.line}:{p.col}"

structure Ctor (ν : Type := String) where
  pos : Pos
  name : String
  fields : List (Param ν)
  result : Option (Syn ν) := none
  /-- What it counts besides its fields: the `1` of `S(N) = 1`. -/
  adds : Option Nat := none
  deriving Inhabited

/-- `data` is information: it may be dropped and used again. `type` is a
resource, used exactly once. Without constructors either one is a hole. -/
structure DataDecl (ν : Type := String) where
  pos : Pos
  name : String
  info : Bool
  tparams : List ν := []
  indices : List (Param ν) := []
  ctors : Option (List (Ctor ν))
  deriving Inhabited

/-- A function, or a law when its result is a proposition. Without a body it
is a hole. -/
structure FnDecl (ν : Type := String) where
  pos : Pos
  name : String
  law : Bool
  tparams : List ν := []
  params : List (Param ν) := []
  out : Option (Syn ν)
  body : Option (Syn ν)
  deriving Inhabited

inductive Item (ν : Type := String) where
  | data (d : DataDecl ν)
  | fn (f : FnDecl ν)
  | use (p : Pos) (x : String)
  deriving Inhabited

def Item.name : Item ν → String
  | .data d => d.name
  | .fn f => f.name
  | .use _ x => x

def Item.pos : Item ν → Pos
  | .data d => d.pos
  | .fn f => f.pos
  | .use p _ => p

inductive Role where
  | spec | impl | proof | library
  deriving BEq, Inhabited, Repr

section
/-- Where something is written is no part of what it says. -/
local instance (priority := high) : BEq Pos := ⟨fun _ _ => true⟩
deriving instance BEq for Pat, Syn, Param
deriving instance BEq for Ctor
deriving instance BEq for DataDecl, FnDecl
/-- Whether two declarations are the same, except for where they are written. -/
def Item.same [BEq ν] : Item ν → Item ν → Bool
  | .data a,.data b => a == b
  | .fn a,.fn b => a == b
  | .use _ x,.use _ y => x == y
  | _,_ => false
end

/-- The term before the colon in a Spec header. A single name when only
one component is needed, otherwise an implementation and its evidence.
A named hole in the evidence retains its leading question mark. -/
structure Adoption where
  pos : Pos
  first : String
  evidence : Option String := none
  deriving Inhabited, Repr

structure Module (ν : Type := String) where
  pos : Pos
  role : Role
  name : String
  of : Option String := none
  via : Option String := none
  items : List (Item ν)
  adoption : Option Adoption := none
  deriving Inhabited

/-- Whether two modules say the same, wherever they are written. -/
def Module.same (m n : Module) : Bool :=
  m.role == n.role && m.name == n.name && m.of == n.of && m.via == n.via &&
    m.adoption.map (fun a => (a.first,a.evidence)) == n.adoption.map (fun a => (a.first,a.evidence)) &&
    m.items.length == n.items.length && (m.items.zip n.items).all fun (i,j) => i.same j

/-- A name written in digits. -/
def isNumeral (x : String) : Bool := x.front.isDigit

/-- The name without the module in front of it. -/
def lastName (x : String) : String := if x.toList.contains '.' then ((x.splitOn ".").getLast?).getD x else x

/-- What `x` is called inside the module `m`. Every declaration has two names,
`next` and `Talk.next`: the second one is the first one in `Talk` and nothing in
any other module. Where one of them is enough, the second is gone before this is
asked (`Yuta/Surface/Resolve.lean`). -/
def bare (m x : String) : String :=
  if x.contains '.' && (m ++ ".").toList.isPrefixOf x.toList then String.ofList (x.toList.drop (m ++ ".").toList.length) else x

theorem bare_or (m x : String) : x = bare m x ∨ x = m ++ "." ++ bare m x := by
  unfold bare
  split
  · rename_i h
    simp only [Bool.and_eq_true,List.isPrefixOf_iff_prefix] at h
    obtain ⟨r,e⟩ := h.2
    refine .inr (String.toList_inj.mp ?_)
    rw [← e,List.drop_left]
    simp only [String.toList_append,String.toList_ofList]
  · exact .inl rfl

/-- The name of a type or of a constructor. A constructor may be a number. -/
def isUpper (x : String) : Bool := (lastName x).front.isUpper || isNumeral (lastName x)

/-- The smallest number that a constructor writes. A name that is a number says it. -/
def Ctor.least (c : Ctor) : Option Nat := c.adds <|> if isNumeral c.name then c.name.toNat? else none

def Pat.bindingSites : Pat → List (Pos × String)
  | .wild _ => []
  | .var p x => [(p,x)]
  | .ctor _ _ args => (args.attach.map fun ⟨a,_⟩ => a.bindingSites).flatten
  | .tuple _ a b => a.bindingSites ++ b.bindingSites

def Pat.binds (q : Pat) : List String := q.bindingSites.map Prod.snd

/-- **The variable that a name means.** Only a declaration takes type arguments,
so a name with some is never a variable. -/
def local_ (vars : List (String × α)) (x : String) (ts : List Syn) : Option α :=
  if ts.isEmpty then vars.lookup x else none

/-- A name where it is used. `bound` are the variables introduced around it
inside the expression, not the surrounding parameters: recursion must tell them
apart. A constructor in a pattern is a reference, but cannot be a recursive call. -/
structure Occurrence where
  name : String
  /-- Whether it names a type. Types and values do not hide each other. -/
  type : Bool
  targs : List Syn
  bound : List String
  args : Option (List Syn)

/-- Whether the variables `bound` leave the name alone. -/
def Occurrence.outside (bound : List String) (o : Occurrence) : Bool :=
  o.type || o.args.isNone || !(o.targs.isEmpty && bound.contains o.name)

/-- A parameter (after expanding the fn shorthand), or a pattern and its
optional match equation. Only an omitted equation has no binding. In
particular a variable pattern with an empty name still binds that name. -/
inductive BindingSite where
  | param (p : Param)
  | pattern (p : Pat) (eq : String := "")

def boundNames : BindingSite → List String
  | .param p => [p.name]
  | .pattern p eq => (if eq == "" then [] else [eq]) ++ p.binds

def Syn.free.pat (bound : List String) : Pat → List Occurrence
  | .ctor _ c xs => ⟨c,false,[],bound,none⟩ ::
      xs.attach.flatMap fun ⟨a,_⟩ => pat bound a
  | .tuple _ a b => pat bound a ++ pat bound b
  | _ => []

mutual
/-- A label in a pair binds only in a type. The argument list is recorded
only at a directly applied name, even for nested applications. -/
def Syn.freeAt (type : Bool) (bound : List String) (args : List Syn) (e : Syn) : List Occurrence :=
  match e with
  | .known _ | .hole .. => []
  | .name _ x ts =>
    [⟨x,type,ts,bound,some args⟩].filter (·.outside bound) ++
      ts.attach.flatMap fun ⟨t,_⟩ => t.freeAt true bound []
  | .call _ f xs => f.freeAt type bound xs ++
      xs.attach.flatMap fun ⟨x,_⟩ => x.freeAt false bound []
  | .same _ a b => a.freeAt false bound [] ++ b.freeAt false bound []
  | .rewrite _ _ a b => a.freeAt false bound [] ++ b.freeAt type bound []
  | .arrow _ _ ps t => Syn.free.tel true bound ps t
  | .lam _ ps t => Syn.free.tel false bound ps t
  | .tuple _ (.mk p u x ty) b =>
    (match ty with | some a => a.freeAt type bound [] | none => []) ++
      b.freeAt type (if type then boundNames (.param (.mk p u x ty)) ++ bound else bound) []
  | .cases _ x eq alts => x.freeAt false bound [] ++ alts.attach.flatMap fun ⟨(p,b),_⟩ =>
      Syn.free.pat bound p ++ b.freeAt type (boundNames (.pattern p eq) ++ bound) []
  | .bind _ _ p t x b =>
    (match t with | some a => a.freeAt true bound [] | none => []) ++ x.freeAt false bound [] ++
      Syn.free.pat bound p ++ b.freeAt type (boundNames (.pattern p) ++ bound) []
termination_by sizeOf e
decreasing_by
  all_goals simp_wf
  all_goals first | omega |
    (rename_i h; have := List.sizeOf_lt_of_mem h; (try simp at this); omega)

def Syn.free.tel (type : Bool) (bound : List String) (ps : List Param) (t : Syn) : List Occurrence :=
  match ps with
  | [] => t.freeAt type bound []
  | .mk p u x ty :: rest =>
    (match ty with | some a => a.freeAt true bound [] | none => []) ++
      Syn.free.tel type (boundNames (.param (.mk p u x ty)) ++ bound) rest t
termination_by sizeOf ps + sizeOf t
decreasing_by all_goals simp_wf; all_goals omega
end

namespace Syn.Free

/- Build each occurrence directly in front of its successors. The same
traversal can charge for visits and for the cells emitted at a node. -/
variable {α : Type} (push : List Occurrence → α → α)

mutual
def visit (type : Bool) (bs : List String) (args : List Syn) : Syn → α → α
  | .known _,z | .hole ..,z => push [] z
  | .name _ x ts,z =>
    push ([⟨x,type,ts,bs,some args⟩].filter (·.outside bs)) (many true bs ts z)
  | .call _ f xs,z => push [] (visit type bs xs f (many false bs xs z))
  | .same _ a b,z => push [] (visit false bs [] a (visit false bs [] b z))
  | .rewrite _ _ a b,z => push [] (visit false bs [] a (visit type bs [] b z))
  | .arrow _ _ ps t,z => push [] (params bs ps fun ys => visit true ys [] t z)
  | .lam _ ps t,z => push [] (params bs ps fun ys => visit false ys [] t z)
  | .tuple _ a@(.mk _ _ _ ty) b,z =>
    push [] (opt type bs ty (visit type (if type then boundNames (.param a) ++ bs else bs) [] b z))
  | .cases _ x eq alts,z => push [] (visit false bs [] x (arms type bs eq alts z))
  | .bind _ _ p t x b,z =>
    opt true bs t (visit false bs [] x
      (push (free.pat bs p) (visit type (boundNames (.pattern p) ++ bs) [] b z)))
def opt (type : Bool) (bs : List String) : Option Syn → α → α
  | none,z => z
  | some t,z => visit type bs [] t z
def many (type : Bool) (bs : List String) : List Syn → α → α
  | [],z => z
  | x::xs,z => visit type bs [] x (many type bs xs z)
def arms (type : Bool) (bs : List String) (eq : String) : List (Pat × Syn) → α → α
  | [],z => z
  | (p,b)::xs,z => push (free.pat bs p)
      (visit type (boundNames (.pattern p eq) ++ bs) [] b (arms type bs eq xs z))
def params (bs : List String) : List Param → (List String → α) → α
  | [],k => k bs
  | a@(.mk _ _ _ ty)::as,k => push [] (opt true bs ty (params (boundNames (.param a) ++ bs) as k))
end

variable (out : α → List Occurrence)
  (law : ∀ xs z, out (push xs z) = xs ++ out z)
include law in
theorem visit_eq (t : Syn) (type bs args z) :
    out (visit push type bs args t z) = t.freeAt type bs args ++ out z := by
  let option := fun (a : Option Syn) => ∀ type bs z,
    out (opt push type bs a z) = (a.toList.flatMap fun x => x.freeAt type bs []) ++ out z
  let branch := fun (type : Bool) bs eq (a : Pat × Syn) =>
    free.pat bs a.1 ++ a.2.freeAt type (boundNames (.pattern a.1 eq) ++ bs) []
  revert type bs args z
  apply Syn.rec (motive_1 := fun t => ∀ type bs args z,
      out (visit push type bs args t z) = t.freeAt type bs args ++ out z)
    (motive_2 := fun a => option a.ty)
    (motive_3 := fun xs => ∀ type bs z, out (many push type bs xs z) =
      (xs.flatMap fun x => x.freeAt type bs []) ++ out z)
    (motive_4 := fun ps => ∀ type bs (t : Syn) z (k : List String → α), (∀ ys, out (k ys) = t.freeAt type ys [] ++ out z) →
      out (params push bs ps k) = free.tel type bs ps t ++ out z)
    (motive_5 := fun xs => ∀ type bs eq z, out (arms push type bs eq xs z) =
      xs.flatMap (branch type bs eq) ++ out z)
    (motive_6 := option)
    (motive_7 := fun a => ∀ type bs args z,
      out (visit push type bs args a.2 z) = a.2.freeAt type bs args ++ out z)
    (t := t) <;> intros
  all_goals try dsimp only [option,branch] at * <;> try assumption
  all_goals try cases ‹Param›
  all_goals try simp only [Param.ty] at *
  all_goals simp [visit,opt,arms,params,many,freeAt,free.tel, *,List.append_assoc]
  case arrow | lam => apply_assumption <;> intro <;> apply_assumption
  case cases =>
    rename_i p x eq alts _ _ type bs args z
    simpa only [List.unattach_attach] using
      (List.flatMap_subtype (l := alts.attach) (g := branch type bs eq)
        (f := fun x => branch type bs eq x.val) (fun _ _ => rfl)).symm
  all_goals cases ‹Option Syn› <;> simp [freeAt,free.tel,List.append_assoc]
  all_goals apply_assumption <;> assumption

def fast (type bs args t) := visit List.append type bs args t []

@[csimp] theorem freeAt_eq : @freeAt = @fast := by
  funext type bs args t
  simpa [fast] using (visit_eq List.append id (fun _ _ => rfl) t type bs args []).symm

def telescope (type bs ps t) := params List.append bs ps fun ys => fast type ys [] t

@[csimp] theorem tel_eq : @free.tel = @telescope := by
  funext type bs ps t
  cases type
  · simpa [freeAt,fast,telescope,visit] using
      congrFun (congrFun (congrFun (congrFun freeAt_eq false) bs) []) (.lam {} ps t)
  · simpa [freeAt,fast,telescope,visit] using
      congrFun (congrFun (congrFun (congrFun freeAt_eq true) bs) []) (.arrow {} false ps t)

end Syn.Free

def Syn.free (type : Bool) (bound : List String) (t : Syn) := t.freeAt type bound []

/-- Parameters of the surrounding function mask free uses without becoming
inner binders themselves. Constructor patterns do not look up variables. -/
def Syn.external (bound : List String) (t : Syn) : List Occurrence :=
  (t.free false []).filter (·.outside bound)

/-- The names that a value uses. -/
def Syn.refs (bound : List String) (t : Syn) : List String :=
  (t.external bound).map Occurrence.name

/-- Whether a type depends on the variable `x`. -/
def Syn.dependsOn (t : Syn) (x : String) : Bool := (t.free true []).any fun o => o.name == x && !o.outside [x]

def Syn.callsOf (f : String) (params : List String) (t : Syn) : List (List Syn × List String) :=
  (t.external params).filterMap fun o => if o.name == f && !o.type then o.args.map (·,o.bound) else none

theorem Syn.call_iff {f : String} {params : List String} {t : Syn} {xs bs} :
    (xs,bs) ∈ t.callsOf f params ↔ ∃ ts, (ts.isEmpty && params.contains f) = false ∧ ⟨f,false,ts,bs,some xs⟩ ∈ t.free false [] := by
  constructor
  · intro h
    obtain ⟨⟨x,y,ts,b,a⟩,mem,e⟩ := List.mem_filterMap.mp h
    obtain ⟨mem,k⟩ := List.mem_filter.mp mem
    cases a <;> cases y <;> simp at e
    obtain ⟨rfl,rfl,rfl⟩ := e
    exact ⟨ts,by simpa only [Occurrence.outside,Option.isNone_some,Bool.false_or,Bool.not_eq_true'] using k,mem⟩
  · rintro ⟨ts,h,mem⟩
    exact List.mem_filterMap.mpr ⟨⟨f,false,ts,bs,some xs⟩,List.mem_filter.mpr ⟨mem,by simp only [Occurrence.outside,h]; rfl⟩,by simp⟩

theorem Syn.call_is_free {f : String} {params : List String} {t : Syn} {xs bs}
    (h : (xs,bs) ∈ t.callsOf f params) : f ∈ t.refs params := by
  obtain ⟨ts,notBound,mem⟩ := call_iff.mp h
  exact List.mem_map.mpr ⟨⟨f,false,ts,bs,some xs⟩,List.mem_filter.mpr ⟨mem,by simp only [Occurrence.outside,notBound]; rfl⟩,rfl⟩

/-- Whether a part of the body is still to be written. -/
partial def Syn.open_ : Syn → Bool
  | .hole .. => true
  | .call _ f xs => f.open_ || xs.any open_
  | .same _ a b | .rewrite _ _ a b | .bind _ _ _ _ a b => a.open_ || b.open_
  | .tuple _ a b => (a.ty.map open_).getD false || b.open_
  | .lam _ _ b => b.open_
  | .cases _ x _ arms => x.open_ || arms.any (·.2.open_)
  | _ => false

/-- The names used in a declaration with the type parameters `ts` and the parameters `ps`. -/
def telescopeRefs (ts : List String) (ps : List Param) (type : Bool) (t : Option Syn) : List String :=
  ((Syn.free.tel type [] ps (t.getD (.known default))).filter fun o => !(o.type && ts.contains o.name)).map Occurrence.name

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

def Item.refs : Item → List String
  | .use .. => []
  | .data d => telescopeRefs d.tparams d.indices true none ++
      (d.ctors.getD []).flatMap fun c => telescopeRefs d.tparams c.fields true c.result
  | .fn f => telescopeRefs f.tparams f.params true f.out ++ telescopeRefs f.tparams f.params false f.body

end Surface
