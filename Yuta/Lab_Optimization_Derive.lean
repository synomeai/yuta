import Yuta.Surface_Closed
import Yuta.Surface_Print

/-! Untrusted first-order proposal, checked by the ordinary yuta reader and kernel.
Run with a Spec, a function and a left-to-right law. -/
open Surface
namespace Proposal
abbrev Sub := List (String × String)

/-- Metavariables stand for names, including function names. -/
partial def unify (vars : List String) (s : Sub) (pat actual : Syn) : Option Sub := do
  match pat, actual with
  | .name _ x [], .name _ y [] =>
    if !vars.contains x then guard (x == y); return s
    if let some old := s.lookup x then guard (old == y); return s
    return (x,y)::s
  | .call _ f xs, .call _ g ys =>
    guard (xs.length == ys.length)
    (xs.zip ys).foldlM (fun a (x,y) => unify vars a x y) (← unify vars s f g)
  | _, _ => none

partial def instantiate (s : Sub) : Syn → Option Syn
  | .name p x [] => some (.name p ((s.lookup x).getD x) [])
  | .call p f xs => do return .call p (← instantiate s f) (← xs.mapM (instantiate s))
  | .lam p ps body => do
    guard (ps.all fun b => b.ty.isNone && !s.any fun (x,y) => b.name == x || b.name == y)
    return .lam p ps (← instantiate s body)
  | _ => none

def checked (src : String) : Err Surface.Spec := do
  let [m] ← parse "library" src | throw "expected one module"
  unless m.of.isNone do throw "expected a Spec"
  let _ ← (release (← certify build [m])).close
  return m

def attempt (m : Surface.Spec) (target rule : String) : Err String := do
  let get := fun k => m.items.findSome? fun | .fn f => if f.name == k then some f else none | _ => none
  let some f := get target | throw "unknown target"
  let some law := get rule | throw "unknown law"
  unless law.law && !f.law && f.tparams.isEmpty && !f.params.isEmpty do throw "expected a law and a monomorphic function"
  let some (.same p lhs rhs) := law.out | throw "expected an equation"
  let some body := f.body | throw "missing body"
  let vars := law.params.map (·.name)
  let some s := unify vars [] lhs body | throw "left side does not match"
  let some replacement := instantiate s rhs | throw "unsupported right side or capture"
  let name := fun x => Syn.name p x []
  let call := fun k xs => Syn.call p (name k) (xs.map name)
  let some args := vars.mapM (s.lookup ·) | throw "unbound law parameter"
  let inputs := f.params.map (·.name)
  let fast := target ++ "Fast"
  let proof := target ++ "Correct"
  unless !(inputs ++ m.items.map Item.name).any (fun x => x == fast || x == proof) &&
      !inputs.contains target && !inputs.contains rule do throw "name collision"
  let impl := {f with name := fast, body := some replacement}
  let equation := Syn.same p (call target inputs) (call fast inputs)
  let cert := {f with name := proof, law := true, out := some equation, body := some (call rule args)}
  let candidate := {m with items := m.items ++ [Item.fn impl,Item.fn cert]}
  let result := candidate.text
  unless candidate.same (← checked result) do throw "print/read disagreement"
  return result

/-- A single step, no saturation. Declaration order breaks ties; this orders
proposals, it does not estimate their running time. -/
def derive (src target rule : String) : Err String := do
  let m ← checked src
  if rule != "auto" then return ← attempt m target rule
  for item in m.items do
    if let .fn law := item then
      if law.law then
        if let .ok result := attempt m target law.name then return result
  throw "no checked exchange found"
end Proposal

def main (args : List String) : IO UInt32 := do
  let [path,target,rule] := args | IO.eprintln "expected FILE FUNCTION LAW"; return 2
  match Proposal.derive (← IO.FS.readFile path) target rule with
  | .ok src => IO.println src; return 0
  | .error why => IO.eprintln why; return 1
