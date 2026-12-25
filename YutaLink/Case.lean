import YutaCheck.Case
import YutaLink.Family

namespace ModuleBoundary.Case
open YutaCore YutaUsage YutaCore.Case YutaCore.Family

variable {t : Table} {h : Header t} {M : Motive h} {I : Interface}

def face (e : Elim h M) (j : Slot h) : Interface :=
  ⟨(scope h j).size,(scope h j).ctx,(e.arm j).checked.typed.context,(e.arm j).checked.context⟩

-- A single checked mapping for both payload and captures. Separate
-- certificates could use the same linear input twice.
structure Call (I : Interface) (e : Elim h M) where
  slot : Slot h
  frame : Component I (face e slot)

variable {e : Elim h M}

def Call.output (a : Call I e) := sub a.frame.term (expected h M a.slot)
def Call.body (a : Call I e) := iota e a.slot a.frame.term
def Call.plan (a : Call I e) := (e.arm a.slot).plan.replace a.frame.plan

theorem Call.preserve (a : Call I e) : Accepted I.ctx a.body a.output a.plan :=
  a.frame.fill (e.arm a.slot).checked

theorem Call.noLeak (a : Call I e) (i : Fin I.n) (off : (modes I.ctx i).live = false) :
    a.plan.reads i = false := a.preserve.silent i off

def Call.input (a : Call I e) : Target t I.n :=
  target (tag h a.slot) (sub a.frame.term ∘ (scope h a.slot).input)

theorem Call.index (a : Call I e) (i : Fin (decl h.family).indices) :
    a.input.index i = sub a.frame.term (indices h a.slot i) :=
  (sub_sub _ _ _).symm

def Call.rebind {J : Interface} (a : Call I e) (f : Component J I) : Call J e :=
  ⟨a.slot,chain f a.frame⟩

theorem Call.stages {J : Interface} (a : Call I e) (f : Component J I) :
    sub f.term a.body = (a.rebind f).body ∧ sub f.term a.output = (a.rebind f).output :=
  ⟨iota_subst e a.slot _ _,sub_sub _ _ _⟩

inductive Error where
  | origin | slot | arity | frame (issue : YutaLink.Problem)
  deriving Repr, DecidableEq

-- External term arguments in declaration order. Slot numbers are
-- bounds checked before conversion to Fin, including the family key.
def bind (fuel : Nat) (I : Interface) (e : Elim h M) (family slot : Nat)
    (outer fields : List (Term I.n)) : Except Error (Call I e) := do
  unless family == h.family.val do throw .origin
  if hj : slot < (decl h.family).constructors.length then
    let j : Slot h := ⟨slot,hj⟩
    unless outer.length == h.count do throw .arity
    let xs := (outer ++ fields).reverse
    if len : xs.length = (face e j).n then
      let f ← (certify fuel I (face e j) (fun i => xs.get (i.cast len.symm))).mapError .frame
      return ⟨j,f⟩
    throw .arity
  throw .slot

-- Accept a B2.1 introduction without restating either its parameters
-- or its tag. The receiver still checks the joint substitution.
def bindIntro (fuel : Nat) (I : Interface) (e : Elim h M)
    (x : YutaCheck.Family.Intro t I.ctx) (captures : List (Term I.n)) :
    Except Error (Call I e) :=
  let args := (List.finRange x.tag.ctor.arity).reverse.map x.args
  let n := (decl x.tag.family).parameters
  bind fuel I e x.tag.family.val x.tag.slot.val (args.take n ++ captures) (args.drop n)

def Call.redex (a : Call I e) : Redex h I.n :=
  .ready a.slot (fun i => (e.arm i).body) a.frame.term

theorem Call.iotaStep (a : Call I e) : Reduce a.redex (.term a.body) := .select

theorem Call.subjectReduction (a : Call I e) {v : Term I.n}
    (p : Reduce a.redex (.term v)) : HasType I.ctx v a.output :=
  a.preserve.typed.preserve p.project

end ModuleBoundary.Case
