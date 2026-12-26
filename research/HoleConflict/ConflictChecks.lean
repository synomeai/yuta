import Yuta.Surface.Conflict

/-! Executable checks for the boundary between an accepted law and a live term.
The examples use the same names as the generated library and have no helpers. -/
namespace HoleConflict.Checks
open OneContext UK2

def resource := include_str "Resource.yuta"
def single := "Spec S { data B { T; F; } type R { Mk; } law bad(once r: R): T == F; }"
def plain := "Spec S { data B { T; F; } law bad: T == F; }"

/-- Replay the exact older entries with the *enlarged* table. This keeps the
generated empty family available and excludes the law itself. -/
def inspectLaw (src : String) : Option (YutaUsage.Mode × Bool × Bool × Bool) := do
  let ms ← (Surface.parse "Spec" src).toOption
  let some c ← (Surface.contradiction ms).toOption | none
  let [_, lib] := c.program | none
  let again ← (Surface.parse "Library" lib.text).toOption
  let checked ← (Surface.certify (Surface.built true) (ms ++ again)).toOption
  let d := checked.val.world.env.kernel
  let original := c.checked.world.env.kernel
  let entries := fun (k : Surface.Kernel) => k.module.items.map (fun x => (x.mode, x.ty, x.body))
  guard (entries d == entries original && d.fams.sig.fams == original.fams.sig.fams)
  let i :: older := d.module.items | none
  guard (d.level.get? "Contradiction.no" == some older.length)
  let some t := i.body | none
  let .fam key [] := i.ty | none
  guard (d.entry (.fam "Contradiction.Never" []) == i.ty)
  let g ← d.fams.sig.find key
  guard g.shape.rows.isEmpty
  let bare := (← (Surface.accept ms).toOption).world.env.kernel
  guard (bare.fams.sig.find key).isNone
  guard ((entries d).tail == entries bare)
  let ready := d.log.tabled.table.2.ready
  let pre ← older.reverse.foldlM (fun (m : Module d.fams) x => m.push ready x) Module.empty
  guard (@decide _ (itemR ready pre.known i))
  guard (@decide _ (typeR ready pre.known i.ty))
  guard (@decide _ (typeR ready d.module.known i.ty))
  let bodyOK := @decide _ (termR ready pre.known t i.ty)
  let nameOK := @decide _ (termR ready d.module.known (.var 0) i.ty)
  let countOK := @decide _ (itemR ready pre.known {i with mode := .pass .reuse})
  return (i.mode, bodyOK, nameOK, countOK)

#guard inspectLaw plain == some (.pass .reuse, true, true, true)
#guard inspectLaw single == some (.index, false, false, false)
#guard inspectLaw resource == some (.index, false, false, false)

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
def client := "Library Client { use S; data Never { } law ok: x == x { refl } } "

#guard shape spec == some (2, 1, false, [])
#guard shape (spec ++ impl) == some (3, 2, true, [some "S"])
#guard shape (spec ++ client) == some (3, 3, false, [])
#guard shape (spec ++ impl ++ client) == some (6, 4, true, [some "S", none])

-- Separate source files, and a check of the printed library when one is found.
def verdict (files : List String) : Option (List String) := do
  let ms := (← files.zipIdx.mapM fun (src, i) => (Surface.parse s!"{i}.yuta" src).toOption).flatten
  let _ ← (Surface.build ms).toOption
  let some c ← (Surface.contradiction ms).toOption | return []
  let [lib] := c.program.drop ms.length | none
  let again ← (Surface.parse "Library" lib.text).toOption
  let _ ← (Surface.certify (Surface.built true) (ms ++ again)).toOption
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

end HoleConflict.Checks
