import research.Right.Check

namespace Right.Seeds
open Surface Surface.Reread

/-- Keep the parser and builder outside the logical argument, as in
Tests.Certified. The data given to the proof-producing checks are the
actual sources and placements, including the base library. -/
structure Loaded where
  kernel : Kernel
  ps : List Placing
  srcs : List Module

def loadText (text : String) : Option Loaded := do
  let ms ← (parse "program" text).toOption
  let b ← (build ms).toOption
  guard b.owed.isEmpty
  guard (b.world.env.kernel.module.items.all (·.body.isSome))
  let () ← (everything ms b).toOption
  let full ← (b.world.written ms).toOption
  let ps := placedOf full b
  return ⟨b.world.env.kernel,ps,Placing.sources full ps⟩

def load (i : Nat) : Option Loaded := seeds[i]?.bind fun s => loadText s.2

def Loaded.proof? (l : Loaded) (extra : Bool) :=
  Check.certify? extra l.kernel l.ps l.srcs

/-- A successful result packages the exact seed load, all premises,
the lookup of the selected name, its evaluation and the all-K conclusion
for the linked entry. The partial parser is run only by the tests. -/
def witness (i : Nat) (x : String) :
    Option {r : Loaded × Meaning.Val // load i = some r.1 ∧
      Check.Checked true r.1.kernel.fams.sig r.1.srcs (r.1.ps.map (·.piece)) ∧
      Check.Answer r.1.kernel r.1.srcs (r.1.ps.map (·.piece)) 60 "M" x r.2} :=
  match load i with
  | none => none
  | some l => do
    let ⟨h⟩ ← l.proof? true
    let ⟨a,p⟩ ← Check.answer? (l := l.kernel) h 60 "M" x
    return ⟨(l,a),rfl,h,p⟩

def exampleOK (i : Nat) (x : String) : Bool :=
  match witness i x with
  | some ⟨(_,.fn "M" [] (_::_) body),_⟩ => !noFn body
  | _ => false

#print axioms witness
#guard exampleOK 1 "inc"
#guard exampleOK 2 "either"
#guard exampleOK 3 "lower"
#guard exampleOK 4 "first"
#guard exampleOK 6 "here"
#guard exampleOK 7 "keep"
#guard exampleOK 8 "both"

#eval show IO Unit from do
  for ((title,_),i) in seeds.zipIdx do
    let some l := load i | IO.println s!"{i} {title}: rejected"; continue
    IO.println s!"{i} {title}: Compared {(l.proof? false).isSome}, route check {(l.proof? true).isSome}"

/-- The current search misses a waiting lambda in second position. -/
def second := lib "fn laterArg(a: N, f: N -> N): N { f(a) }
  fn last(a: N): N { laterArg(a, fn(x) { match x { Z => a; S(k) => k; } }) }"
#guard (loadText second).map (fun l => ((l.proof? false).isSome,(l.proof? true).isSome)) == some (true,false)

def bad := "Library M { data N { Z; S; } data E {}
  fn force(f: N -> E): E { f(Z) }
  fn bad(): N { rewrite match force(fn(x) { match x { Z => Z; S => Z; } }) {}; S } }"
def nestedBad := "Library M { data N { Z; S; } data E {}
  fn force(f: N -> E): E { f(Z) }
  fn bad(): N -> N { fn(u) { rewrite match force(fn(x) { match x { Z => Z; S => Z; } }) {}; S } } }"

def refusedByBuild (text : String) : Bool :=
  match parse "program" text with
  | .error _ => false
  | .ok ms => (build ms).isOk == false

#guard refusedByBuild bad
#guard refusedByBuild nestedBad
end Right.Seeds
