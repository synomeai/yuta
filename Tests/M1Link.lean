import research.M1.LinkAgreement

namespace M1.LinkTests
open UK2 UK2.Expr External
-- Frozen reference from ba66320, before structural recursion was exposed.
partial def legacy (fams : List (String × String)) (globals : List (String × Expr)) (t : Expr) : Expr :=
  let go := legacy fams globals
  let key := fun k => (fams.lookup k).getD k
  match t with
  | .global k => (globals.lookup k).getD t
  | .pi k b a t => .pi k b (go a) (go t)
  | .lam k b a t => .lam k b (go a) (go t)
  | .app f x => .app (go f) (go x)
  | .sigma b c a t => .sigma b c (go a) (go t)
  | .pack s x y => .pack (go s) (go x) (go y)
  | .split x m t => .split (go x) (go m) (go t)
  | .fam k xs => .fam (key k) (xs.map go)
  | .intro k j xs => .intro (key k) j (xs.map go)
  | .elim k r m bs x => .elim (key k) r (go m) (bs.map go) (go x)
  | t => t


def samples : List Expr :=
  let x := Expr.global "x"
  let y := Expr.global "y"
  let a := fam "A" [x,y]
  let b := Expr.var 0
  [x,y,b,.univ 0,.global "unknown",a,.intro "A" 1 [x,b,y],
    .lam .many .index x (.app b y),.pi .many .index a x,.app x y,
    .sigma lin lin x y,.pack a x y,.split x y (.app x (.var 2)),
    .elim "A" [[true]] a [b,x] y]

def tables : List Table :=
  [[],[("x",.global "y"),("y",.univ 0)],
    [("x",.univ 0),("x",.var 0)],[("x",.var 0)],[("y",.var 1)],
    [("x",.lam .many .index (.univ 0) (.var 0)),("y",.fam "A" [])]]

#eval show IO Unit from do
  let mut count := 0
  let mut gaps := 0
  for f in [[],[("A","B")],[("A","B"),("A","C")]] do
    for xs in tables do
      for t in samples ++ samples.map (lam .many .index (.univ 0)) do
        let r := Surface.rename f xs t
        unless r == legacy f xs t && r == guarded f xs t do
          throw (IO.userError s!"rename changed {repr t}")
        unless r == viaSlots f xs t do gaps := gaps + 1
        count := count + 1
  unless count == 504 && gaps > 0 do throw (IO.userError "missing controls")
  IO.println s!"M1-K4e: {count} agree, {gaps} differ without guard"
end M1.LinkTests

namespace M1.RealLinks
open Surface UK2 External
def auditCase (folder : String) (names : List String) : IO Nat := do
  let mut ms := []
  for n in names do
    let path := s!"Examples/One/{folder}/{n}.yuta"
    ms := ms ++ (← IO.ofExcept (Surface.parse path (← IO.FS.readFile path)))
  let ps ← IO.ofExcept (splitParts ms)
  let sorted ← IO.ofExcept (order (ps.filterMap (·.spec)) (ps.length+1) ps [])
  let (w,placed) ← IO.ofExcept (link sorted)
  let mut hits := 0
  let mut count := 0
  for l in placed do
    unless l.globals.all (fun g => fixedAt 0 g.2) do
      throw (IO.userError s!"open provider in {folder}")
    count := count + l.globals.length
    for e in l.part.world.env.globals do
      let .definition t := e.source | continue
      for body in [e.binding.ty,t] do
        let got := Surface.rename l.fams l.globals body
        unless got == viaSlots l.fams l.globals body do throw (IO.userError e.name)
        if got != Surface.rename l.fams [] body then hits := hits+1
  IO.ofExcept w.audit
  IO.println s!"{folder}/{names}: {count} bindings, {hits} changed terms"
  return hits

def main : IO Unit := do
  let mut hits := 0
  for p in ["Direct","Routed"] do
    hits := hits + (← auditCase "Frame" ["Spec",p])
  for p in ["Chain","Tagged"] do
    hits := hits + (← auditCase "Queue" ["Spec",p,"Client"])
  for p in ["Slots","Slips"] do
    hits := hits + (← auditCase "Lending" ["Spec","Promise",p])
  hits := hits + (← auditCase "Ring" ["Spec","Rotation","Proof"])
  unless hits > 0 do throw (IO.userError "no global actually replaced")

#eval main
end M1.RealLinks
