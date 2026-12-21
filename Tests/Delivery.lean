import K11.Delivery

namespace Yuta.K11.Delivery.Tests
open Lean

def base := include_str "../Examples/Link/Identity.yuta"
def impl := "Impl { fn keep : Id = lam many index A:U0. lam once linear x:A. x; }"
def proof := "Proof { fn same : Same(keep) = lam many index A:U0. lam many index x:A.
  lam once index P:pi many index z:A. U0. lam once linear h:P(x). h; }"
def policy : Policy := ⟨base,"keep",[("Same","keep")]⟩

def transfer {α : Type} [ToJson α] [FromJson α] (x : α) : Except String α := do
  fromJson? (← Json.parse (toJson x).compress)

def test : Except String Unit := do
  let s ← transfer (← pack "base" base [])
  let i ← transfer (← pack "id" impl [s])
  let p ← transfer (← pack "proof" proof [s,i])
  let parts := [s,i,p]
  let image ← transfer (← issue policy parts)
  let a ← receive policy parts image
  let some f := K7.run 32 [] a.code | throw "bad closure"
  let some (.atom 73) := K7.run 32 [f,.atom 73] (.app (.var 0) (.var 1))
    | throw "bad received result"
  let i' ← pack "id" (impl.replace "x:A. x" "y:A. y") [s]
  let p' ← pack "proof" proof [s,i']
  let changed := [s,i',p']
  let fresh ← issue policy changed
  unless fresh.code = image.code do throw "expected identical code after binder rename"
  let _ ← receive policy changed fresh
  -- Reconstruct the proof package as if it had never imported the implementation.
  -- The assembled application has the name, but its isolated context does not.
  let hidden := {p with inputs := [s.body], body := {p.body with needs := ["base"]}}
  let badTerm := {p with body := {p.body with source := proof.replace "h;" "P;"}}
  let missingParent := {p with inputs := [i.body], body := {p.body with needs := ["id"]}}
  let trap := {p with body := {p.body with source := "Spec { fn Weaken : U1 = Id; }"}}
  let self := {i with body := {i.body with needs := ["base","id"]}}
  for (name,ps) in [("missing", [s,i]),("swapped",[s,p,i]),("duplicate",[s,i,i,p]),
      ("stale",[s,i',p]),("hidden",[s,i,hidden]),("bad proof",[s,i,badTerm]),
      ("closure",[s,i,missingParent]),("new spec",[s,i,trap]),("cycle",[s,self,p]),
      ("format",[s,i,{p with format := "unknown"}])] do
    if (issue policy ps).toOption.isSome then throw s!"issued {name}"
  for (name,im) in [("old image",image),("code",{fresh with code := .slot 123}),
      ("policy",{fresh with required := []}),("entry",{fresh with entry := "same"}),
      ("format",{fresh with format := "wrong"}),("dependencies",{fresh with nodes := []})] do
    if (receive policy changed im).toOption.isSome then throw s!"received {name}"
  if (receive {policy with foundation := base ++ " "} parts image).toOption.isSome then
    throw "ignored pinned base"
  if (receive {policy with required := []} parts image).toOption.isSome then
    throw "ignored empty obligations"
  if (pack "proof" proof [s]).toOption.isSome then throw "unbound reference"

#guard test.toOption.isSome
end Yuta.K11.Delivery.Tests
