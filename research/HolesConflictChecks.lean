import Yuta.Surface.Conflict

/-! Executable checks for the boundary between an accepted law and a live term.
The examples use the same names as the generated proof and have no helpers. -/
namespace HoleConflict.Checks
open OneContext UK2

def resource := include_str "scripts/holes-conflict/Resource.yuta"
def single := "Spec S { data B { T; F; } type R { Mk; } law bad(once r: R): T == F; }"
def plain := "Spec S { data B { T; F; } law bad: T == F; }"

/-- Replay the exact older entries with the *enlarged* table. This keeps the
generated empty family available and excludes the law itself. -/
def inspectLaw (src : String) : Option (YutaUsage.Mode × Bool × Bool × Bool) := do
  let ms ← (Surface.parse "Spec" src).toOption
  let some c ← (Surface.contradiction ms).toOption | none
  let [_, goal, proof] := c.program | none
  let again ← (Surface.parse "Proof" (goal.text ++ "\n" ++ proof.text)).toOption
  let checked ← (Surface.certify (Surface.build) (ms ++ again)).toOption
  let d := checked.val.world.env.kernel
  let some ⟨_⟩ := d.emptyLaw? "Contradiction.no" | none
  let original := c.checked.world.env.kernel
  let entries := fun (k : Surface.Kernel) => k.module.items.map (fun x => (x.mode, x.ty, x.body))
  guard (entries d == entries original && d.fams.sig.fams == original.fams.sig.fams)
  let pos ← d.level.get? "Contradiction.no"
  let n := d.module.items.length - 1 - pos
  let i :: older := d.module.items.drop n | none
  guard (d.level.get? "Contradiction.no" == some older.length)
  let some t := i.body | none
  let .fam key [] := i.ty | none
  guard (d.entry (.fam "Refutation.Never" []) == i.ty)
  let g ← d.fams.sig.find key
  guard g.shape.rows.isEmpty
  let bare := (← (Surface.accept ms).toOption).world.env.kernel
  guard (bare.fams.sig.find key).isNone
  guard ((entries d).drop (d.module.items.length - bare.module.items.length) == entries bare)
  let ready := d.log.tabled.table.2.ready
  let pre ← older.reverse.foldlM (fun (m : Module d.fams) x => m.push ready x) Module.empty
  guard (@decide _ (itemR ready pre.known i))
  guard (@decide _ (typeR ready pre.known i.ty))
  guard (@decide _ (typeR ready d.module.known i.ty))
  let bodyOK := @decide _ (termR ready pre.known t i.ty)
  let nameOK := @decide _ (termR ready d.module.known (.var n) i.ty)
  let countOK := @decide _ (itemR ready pre.known {i with mode := .pass .reuse})
  return (i.mode, bodyOK, nameOK, countOK)

#guard inspectLaw plain == some (.index, false, false, false)
#guard inspectLaw single == some (.index, false, false, false)
#guard inspectLaw resource == some (.index, false, false, false)

/-- Exercise an actual link over a larger table. All the premises of
`Linked.conflict` except completion hold, and completion is impossible. -/
def openLink (src : String) : Option (PLift (∃ (D : Fams) (is : List Item)
    (key : String) (g : Param.Decl) (xs : List Expr) (t : Expr) (l : Linked D is),
    Table D ∧ Param.Declared D.sig ∧ D.sig.find key = some g ∧ g.shape.rows = [] ∧
    Param.Types D.sig (scope is).ctx t (.fam key xs) ∧ ¬ Whole l.out.items)) := do
  let ms ← (Surface.parse "Spec" src).toOption
  let some c ← (Surface.contradiction ms).toOption | none
  let p := c.checked.world.env.kernel
  let extra ← (Surface.parse "Spec" "Spec Support { data Extra { K; } }").toOption
  let d := (← (Surface.accept extra).toOption).world.env.kernel
  let u ← union d.log p.log
  guard (p.fams.sig.fams.length < u.fams.sig.fams.length)
  let T := u.log.tabled.table
  let out := d.module.larger u.right d.log.tabled.table.1.known T.1.tidy
  let l ← OneContext.linkAll T.2 out p.module.items
    (p.module.built.grow u.left p.log.tabled.table.1.known T.1.tidy) []
  guard (!l.out.items.all (·.body.isSome))
  return ⟨by
    obtain ⟨key,g,xs,t,found,empty,j⟩ := c.refuted
    exact ⟨u.fams,p.module.items,key,g,xs,t,l,T.2,T.1,u.left.find _ _ found,empty,
      typesGrow u.left p.log.tabled.table.1.known T.1.tidy j,
      c.refuted.notWhole u.log u.left l⟩⟩

#guard (openLink plain).isSome
#guard (openLink single).isSome
#guard (openLink resource).isSome

-- A satisfiable control. With only S and I the open part is skipped.
-- With a client its entries are linked after those of I.
def shape (src : String) : Option (Nat × Nat × Bool × List (Option String)) := do
  let ms ← (Surface.parse "control" src).toOption
  let b ← (Surface.accept ms).toOption
  let d := b.world.env.kernel
  return (d.module.items.length, d.fams.sig.fams.length,
    d.module.items.all (·.body.isSome), b.parts.map (·.part.spec))

def spec := "Spec S { data B { T; F; } fn x: B; fn y: B; } "
def impl := "Impl I : S { data Extra { K; } fn x { helper(y) } fn y { T } fn helper(z: B): B { z } } "
def client := "Spec Client { use S; data Never { } } Proof ByClient : Client { use S; law ok: x == x { refl } } "

#guard shape spec == some (2, 1, false, [])
#guard shape (spec ++ impl) == some (3, 2, true, [some "S"])
#guard shape (spec ++ client) == some (6, 3, false, [some "Client", none])
#guard shape (spec ++ impl ++ client) == some (5, 4, true, [some "S", some "Client"])

-- Separate source files, and a check of the printed proof when one is found.
def verdict (files : List String) : Option (List String) := do
  let ms := (← files.zipIdx.mapM fun (src, i) => (Surface.parse s!"{i}.yuta" src).toOption).flatten
  let _ ← (Surface.build ms).toOption
  let some c ← (Surface.contradiction ms).toOption | return []
  let [goal, proof] := c.program.drop ms.length | none
  let again ← (Surface.parse "Proof" (goal.text ++ "\n" ++ proof.text)).toOption
  let _ ← (Surface.certify (Surface.build) (ms ++ again)).toOption
  return c.laws.eraseDups

def empty := "Spec E { data State; data Never { } fn no(x: State): Never; } "
def emptyImpl := "Impl I : E { data State { } fn no(x) { match x { } } }"
#guard verdict [empty] == some []
#guard (shape (empty ++ emptyImpl)).any (·.2.2.1)

def base := "Spec Base { data B { T; F; } fn f: B; law one: f == T; }"
def extra := "Spec Extra { use Base; law two: f == F; }"
#guard verdict [base, extra] == some ["Base.one", "Extra.two"]
#guard verdict ["Spec S { data B { T; F; } law bad: T == F; fn f: B; }",
  "Impl I : S { fn f { T } }"] == some []

def certificate (src name : String) : Option Bool := do
  let ms ← (Surface.parse "test" src).toOption
  let d := (← (Surface.accept ms).toOption).world.env.kernel
  guard (d.level.contains name)
  return (d.emptyLaw? name).isSome

#guard certificate "Spec S { data Never { } law no: Never; }" "S.no" == some false
#guard certificate (empty ++ emptyImpl) "I.no" == some false

-- Separate acceptance does not guarantee that a new client can use the implementation.
def generic := "Spec S { data B { T; F; } fn b: B; type R { Mk; } fn discard[X](x: X): B; } "
def discard := "Impl I : S { fn discard[X](x) { T } fn b { discard[B](T) } } "
def useR := "Spec Contradiction { use S; data Never { } } Proof ByContradiction : Contradiction { use S; law ok: discard[R](Mk) == discard[R](Mk) { refl } }"
def rejection (src : String) : Option String := do
  let ms ← (Surface.parse "test" src).toOption
  let .error msg := Surface.accept ms | none
  return msg

#guard shape (generic ++ discard) == some (2, 2, true, [some "S"])
#guard (shape (generic ++ useR)).isSome
#guard (rejection (generic ++ discard ++ useR)).any (·.contains "does not use every value as declared")

def direct (spec impl client : String) : Option (Except String Bool) := do
  let w ← (Surface.allAtOnce (← (Surface.parse "client" (spec ++ client)).toOption)).toOption
  let i ← (Surface.accept (← (Surface.parse "impl" (spec ++ impl)).toOption)).toOption
  return (Surface.linkAll w.world i.world).map fun l => l.out.env.kernel.module.items.all (·.body.isSome)

def state := "Spec S { data State; fn start: State; } "
def start := "Impl I : S { data State { Start; } fn start { Start } } "
def useState := "Spec Contradiction { use S; data Never { } } Proof ByContradiction : Contradiction { use S; law ok: start == start { refl } }"
def clash := "Impl Contradiction : S { data Never { K; } data State { Start; } fn start { Start } } "

#guard (direct generic discard useR).any fun
  | .error msg => msg.contains "does not use every value as declared"
  | .ok _ => false
#guard (direct spec impl client).bind Except.toOption == some true
#guard (direct state start useState).bind Except.toOption == some true
#guard shape (state ++ clash) == some (1, 2, true, [some "S"])
#guard (direct state clash useState).any fun
  | .error msg => msg.contains "Contradiction.Never has two different meanings"
  | .ok _ => false
#guard (rejection (state ++ clash ++ useState)).any (·.contains "module Contradiction appears twice")

end HoleConflict.Checks
