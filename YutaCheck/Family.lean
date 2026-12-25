import YutaCheck.Check
import YutaCore.Family

namespace YutaCheck.Family
open YutaCore YutaUsage YutaCore.Family

inductive Error where
  | core (cause : Issue)
  | emptyFamily | family | constructor | arity | origin
  deriving DecidableEq, Repr

abbrev Checked := Except Error
private def liftCore (x : Result α) : Checked α := x.mapError .core

private def each {F : Fin n → Type} (f : (i : Fin n) → Checked (F i)) :
    Checked ((i : Fin n) → F i) :=
  match n with
  | 0 => .ok fun i => Fin.elim0 i
  | _+1 => do
    let x ← f 0
    let xs ← each fun i => f i.succ
    return Fin.cases x xs

private def atType (fuel : Nat) (g : Ctx n) (x a : Term n) :
    Checked (PLift (AtType g x a)) := do
  let ⟨u,h⟩ ← liftCore (infer fuel g x)
  let j ← liftCore (convert fuel u a)
  return ⟨u,h,j.down⟩

private def small (fuel : Nat) : {n : Nat} → (f : Fields p n) → Checked (PLift f.Small)
  | _, .base => return ⟨trivial⟩
  | _, .snoc f _ a => do
    let h ← small fuel f
    let u ← atType fuel f.ctx a (.univ 0)
    return ⟨h.down,u.down⟩

private def form (fuel : Nat) (d : Decl) (c : Constructor d.parameters d.indices) :
    Checked (PLift (Formed d c)) := do
  let g := c.fields.ctx
  let h ← liftCore (context fuel g)
  let u ← small fuel c.fields
  let ix ← each fun i => do
    let a := ren c.fields.embedding (d.domain i)
    let ty ← liftCore (formation fuel g a)
    let w ← atType fuel g (c.result i) a
    let v ← liftCore (validate fuel (c.result i))
    return (ty,w,v)
  return ⟨u.down,h.down.1,h.down.2,
    fun i => ⟨h.down.1,(ix i).1.down,(ix i).2.1.down⟩,fun i => (ix i).2.2.down⟩

def close (fuel : Nat) (d : Decl) : Checked (PLift (Closed d)) := do
  if h : d.constructors = [] then throw .emptyFamily
  else
    let dom ← each fun i => do
      let u ← atType fuel (params d.parameters) (d.domain i) (.univ 0)
      let v ← liftCore (validate fuel (d.domain i))
      return (u,v)
    let cs ← each fun i => form fuel d (d.constructors.get i)
    return ⟨h,fun i => (dom i).1.down,fun i => (dom i).2.down,fun j => (cs j).down⟩

def buildTable (fuel : Nat) (ds : List Decl) : Checked Table := do
  let w ← each fun i => close fuel (ds.get i)
  return ⟨ds,fun i => (w i).down⟩

def resolve (t : Table) (family slot : Nat) : Checked (Tag t) := do
  if h : family < t.entries.length then
    let i : Key t := ⟨family,h⟩
    if e : slot < (decl i).constructors.length then return ⟨i,⟨slot,e⟩⟩
    throw .constructor
  throw .family

variable {t : Table} {m : Nat}
structure Intro (t : Table) (g : Ctx m) where
  tag : Tag t
  args : YutaCore.Sub tag.ctor.arity m
  plans : Plan.Images tag.ctor.arity m
  accepted : Admitted g tag args plans

def Intro.type {g : Ctx m} (x : Intro t g) := target x.tag x.args

private structure Arg (g : Ctx m) (b : Mode) (x a : Term m) where
  typed : AtType g x a
  valid : Valid x
  plan : Plan m
  use : Uses g b.consumes x plan

private def argument (fuel : Nat) (g : Ctx m) (b : Mode) (x a : Term m) :
    Checked (Arg g b x a) := do
  let w ← atType fuel g x a
  let v ← liftCore (validate fuel x)
  match e : b with
  | .index => return ⟨w.down,v.down,.missing,by rw [e]; exact .skip⟩
  | .pass _ =>
    let ⟨p,h⟩ ← liftCore (scan fuel g x)
    return ⟨w.down,v.down,p,by rw [e]; exact h⟩

-- Arguments arrive in declaration order, parameters first. One budget
-- covers all fields, including logical uses of erased arguments.
def introduce (fuel : Nat) (t : Table) (g : Ctx m) (family slot : Nat)
    (args : List (Term m)) : Checked (Intro t g) := do
  let a ← resolve t family slot
  let xs := args.reverse
  if len : xs.length = a.ctor.arity then
    let s : YutaCore.Sub a.ctor.arity m := fun j => xs.get (j.cast len.symm)
    let ctx ← liftCore (context fuel g)
    let c := a.ctor.fields.ctx
    let all ← each fun i => argument fuel g (modes c i) (s i) (sub s (lookup c i))
    let r := fun i => (all i).plan
    if b : Budget g (usage a r) then
      return ⟨a,s,r,⟨a.formed.context,ctx.down.1,fun i => (all i).typed⟩,
        ctx.down.2,fun i => (all i).valid,fun i => (all i).use,
        (Bounds.point_iff _ _).mpr b⟩
    throw (.core (.rejected .budget))
  throw .arity

-- Compare constructor result types. Tag slots may differ, family slots
-- must agree. The enclosing table is fixed before either lookup.
def compare (fuel : Nat) (x y : Target t m) : Checked (PLift (SameType x y)) := by
  cases x with
  | mk i p r =>
    cases y with
    | mk j q u =>
      if h : i = j then
        subst j
        exact do
          let w ← each fun k => liftCore (convert fuel (p k) (q k))
          let v ← each fun k => liftCore (convert fuel (r k) (u k))
          return ⟨.intro (fun k => (w k).down) (fun k => (v k).down)⟩
      else exact .error .origin

end YutaCheck.Family
