import research.UK2.Bridge

/-! Change translated terms and require the comparison to notice. The type
checker alone accepts many of the changed terms: those are exactly the
translation errors that no kernel can report. -/
namespace UK2.CorrespondTests
open YutaLang.Rows

-- Every term obtained by one local change: exchange two arguments of a
-- constructor or two methods, take another constructor, drop a successor,
-- skip a call, move a variable, or flip a route.
private partial def changes : Expr → List Expr
  | .var i => (if i > 0 then [.var (i-1)] else []) ++ [.var (i+1)]
  | .lam k b a e => (changes e).map (.lam k b a)
  | .app f x => x :: (changes f).map (.app · x) ++ (changes x).map (.app f)
  | .intro id j xs =>
    xs ++ [.intro id (j+1) xs] ++ (if j > 0 then [.intro id (j-1) xs] else []) ++
      swaps xs (.intro id j) ++ inside xs (.intro id j)
  | .elim id bits m bs x =>
    swaps bs (.elim id bits m · x) ++ inside bs (.elim id bits m · x) ++
      (changes x).map (.elim id bits m bs) ++
      (List.range bits.length).map fun i => .elim id (bits.modify i (·.map Bool.not)) m bs x
  | _ => []
where
  swaps (xs : List Expr) (k : List Expr → Expr) : List Expr :=
    (List.range (xs.length-1)).filterMap fun i => do
      let a ← xs[i]?
      let b ← xs[i+1]?
      return k ((xs.set i b).set (i+1) a)
  inside (xs : List Expr) (k : List Expr → Expr) : List Expr :=
    xs.zipIdx.flatMap fun (x,i) => (changes x).map fun y => k (xs.set i y)

structure Count where
  changed : Nat := 0
  welltyped : Nat := 0
  missed : List String := []
  deriving Repr

def examine (f : File) : E Count := do
  let cs := (← elaborate 256 f).constructions
  let (t,_) ← Bridge.translate cs
  let mut n : Count := {}
  for c in cs do
    let some e := t.env.globals.find? (·.name == c.name) | throw "missing global"
    let .definition body := e.source | throw "missing definition"
    let (_,leaves) ← Bridge.body t.env cs c c.body [.var 0] [] []
    for x in changes body do
      if x == body then continue
      n := {n with changed := n.changed+1}
      -- Earlier definitions only, as when the term was installed.
      let known := {t.env with globals := t.env.globals.filter fun g => c.dependencies.contains g.name}
      if (do same (← infer known 256 true [] x).ty e.binding.ty).isOk then
        n := {n with welltyped := n.welltyped+1}
      if (Bridge.compare cs c x leaves).isOk then
        n := {n with missed := s!"{c.name}: {reprStr x}" :: n.missed}
  return n

def samples : List (String × String) :=
  [("Nat",include_str "../../Examples/Data/Nat.yuta"),("List",include_str "../../Examples/Data/List.yuta"),
   ("Tree",include_str "../../Examples/Data/Tree.yuta"),("Ring",include_str "../../Examples/B63/Ring.yuta")]

def run : E (List (String × Count)) := samples.mapM fun (name,src) => do
  return (name,← examine (← parseRows src))

#eval run
#guard (run.toOption.getD []).length == samples.length &&
  (run.toOption.getD []).all fun (_,n) => n.missed.isEmpty && n.welltyped > 0

#print axioms Bridge.compare
end UK2.CorrespondTests
