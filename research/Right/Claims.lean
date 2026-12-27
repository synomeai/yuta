import Yuta.Surface.Certify
import Tests.SourceSearch

/-! The two open claims about the translation, as statements, with programs that
meet or do not meet the known premises. Nothing here is proved. Put this file
at `research/Right/Claims.lean`, or run `lake env lean Claims.lean`. -/
namespace Right
open Surface UK2 UK3 Reread
open _root_.Param (Sig Declared)
open Meaning (evalAt)

/-! ### Claim 1: what the comparison accepts meets the premises -/

/-- The parts of a program that was built, as `certify` reads them. This is
`Reread.placedParts` for a `Built`, with the short forms written out as
`Reread.everything` writes them. `full` is `b.world.written all`. -/
def placedOf (full : List Module) (b : Built) : List Placing :=
  if b.parts.isEmpty then wholeOf full b.world else
  let among := fun (ms : List Module) => full.filter fun m => ms.any (·.name == m.name)
  let parts := b.parts.map (·.part)
  let made := fun k => parts.any fun p => p.world.fns.any fun (x,e) => x == k && (e.state matches .done _)
  let late := parts.filter fun p => p.spec.any fun s => b.parts.any fun q => q.names.consts.toList.any fun (k,x) =>
    k != x && k.contains '[' && k.startsWith (s ++ ".") && !made x
  (b.parts.map fun p => placing (among p.part.modules) p.part.world b.world.env.kernel p.names) ++
    late.map fun p => placing (among p.modules) b.world b.world.env.kernel {}

def Meets (full : List Module) (b : Built) : Prop :=
  let ps := placedOf full b
  Certified b.world.env.kernel.fams.sig (Placing.sources full ps) (ps.map (·.piece))
/-- `Meets`, decided for one program. `false` can also mean that the search failed. -/
def meets? (full : List Module) (b : Built) : Bool :=
  let ps := placedOf full b
  (certify b.world.env.kernel ps (Placing.sources full ps)).isSome

/-- No function or law has a `fn(...)` in its body. -/
def plainBodies (all : List Module) : Bool := all.all fun m => m.items.all fun
  | .fn d => d.body.all noFn
  | _ => true

/-- What is known of a program that `yuta` accepts. `build` and `parse` are
`partial`, so this only says that they returned something. -/
structure Accepted (text : String) (all full : List Module) (b : Built) : Prop where
  parsed : parse "program" text = .ok all
  built : build all = .ok b
  owed : b.owed = []
  /-- Something fills every hole of the linked kernel. -/
  whole : b.world.env.kernel.module.items.all (·.body.isSome) = true
  written : b.world.written all = .ok full
  read : everything all b = .ok ()

/-- **Claim 1.** -/
def EveryProgram : Prop := ∀ text all full b, Accepted text all full b → plainBodies full = true → Meets full b

/-- Claim 1 without `parse` and `build`: a condition `Sound` on what was built,
which the kernel or a check establishes. To find `Sound` is part of the work. It
must not be `Meets` again. With `Sound := fun _ _ => True` this is expected to be false. -/
def EveryBuilt (Sound : List Module → Built → Prop) : Prop :=
  ∀ all full b, Sound all b → b.owed = [] → b.world.env.kernel.module.items.all (·.body.isSome) = true →
    b.world.written all = .ok full → everything all b = .ok () → plainBodies full = true → Meets full b

/-! ### Claim 2: bodies with `fn(...)` -/

/-- `Reread.Program` without its last clause (`Rests`), which leaves out bodies
in which a `fn(...)` still waits for its argument. -/
structure Compared (s : Sig) (M : Marks) (all : List Module) (views : Views₀) : Prop where
  here : ∀ {θ c m v}, views θ c m v → c.waiting = [] ∧ v.vars = [] ∧ Here s M Plain θ v c
  names : ∀ {θ c m v x f}, views θ c m v → Names v x f → (x == "refl") = false ∧ isUpper x = false
  told : ∀ {θ c m v x f m' d b}, views θ c m v → Names v x f → Meaning.body all m x = some (m',d) → d.body = some b →
    (∃ p, b = .name p "refl" [] ∧ "refl" ∉ d.params.map nameOf ∧ Ends s M d.params.length (θ.act f.ty)) ∨
    ∃ θ' c' own a whole, views θ' c' m' own ∧ IsTy s (One θ') Plain a ∧ OneContext.Moves.Ev (θ.act f.ty) (θ'.act a) ∧ In Plain 0 whole ∧
      OneContext.Moves.Ev (θ.act (.global f.key)) (θ'.act whole) ∧
      ∃ p name u r, Here s M Plain θ' u c' ∧ enter p name own b (d.params.map nameOf) a whole [] u c' = .ok r

/-- **Claim 2.** The conclusion is the one of `Program.right`, for all bodies. -/
def WithFunctions : Prop := ∀ {s : Sig} {M : Marks} {all : List Module} {views : Views₀}, Declared s → s.holes = [] →
  Compared s M all views → ∀ {θ c m v x f p ts N w}, views θ c m v → Names v x f →
    evalAt all N m [] (.name p x ts) = some w → ∀ K, At s M all K w (θ.act (.global f.key)) (θ.act f.ty)

/-- Every premise of claim 2 is one of `Program`, so the claim covers what is proved now. -/
theorem compared_of {s M all views} (P : Program s M all views) : Compared s M all views where
  here := P.here
  names := P.names
  told := fun a b c d => by
    rcases P.told a b c d with h | ⟨θ',c',own,w,whole,h1,h2,h3,h4,h5,p,name,u,r,h6,h7,_⟩
    · exact .inl h
    · exact .inr ⟨θ',c',own,w,whole,h1,h2,h3,h4,h5,p,name,u,r,h6,h7⟩

/-! ### Programs -/

structure Seen where
  accepted : Bool
  meets : Bool
  calls : Nat := 0
  wrong : Nat := 0
  why : String := ""
def look (text : String) : Seen := match (do
    let all ← parse "program" text
    let b ← build all
    everything all b
    return (all,← b.world.written all,b) : Err _) with
  | .error e => {accepted := false, meets := false, why := e}
  | .ok (_,full,b) =>
    let t := Tests.SourceMeaning.suite full b.world 8 4
    {accepted := true, meets := meets? full b, calls := t.same, wrong := t.wrong.length}

def base : String := "data N { Z; S(N); } data B { No; Yes; } data L { Nil; Cons(N, L); }
  fn add(a: N, b: N): N { match a { Z => b; S(k) => S(add(k, b)); } }
  fn map(reuse f: (reuse x: N) -> N, l: L): L { match l { Nil => Nil; Cons(x, r) => Cons(f(x), map(f, r)); } }
  fn call(f: N -> N, a: N): N { f(a) } "
def lib (rest : String) : String := "Library M { " ++ base ++ rest ++ " }"

def seeds : List (String × String) := [
  ("no function", lib "fn two(): N { add(S(Z), S(Z)) }"),
  ("function, no match", lib "fn inc(l: L): L { map(fn(x) { S(x) }, l) }"),
  ("result is a function", lib "fn either(a: N): (N, B) -> N { fn(x, b) { match b { No => a; Yes => x; } } }"),
  ("match on the argument, recursive callee", lib "fn lower(a: N, l: L): L { map(fn(x) { match x { Z => a; S(k) => k; } }, l) }"),
  ("let, then unfolded", lib "fn first(a: N): N { let f: N -> N = fn(x) { match x { Z => a; S(k) => k; } }; call(f, a) }"),
  ("match on the result of a waiting call", lib "fn peek(a: N): N { match call(fn(x) { match x { Z => a; S(k) => k; } }, a) { Z => a; S(k) => k; } }"),
  ("function in an index", lib "data At(index f: N -> N) { Here(index g: N -> N, N): At(g); } fn here(n: N): At(fn(x) { S(x) }) { Here(fn(x) { S(x) }, n) }"),
  ("function in a field", lib "data F { F(N -> N); } fn keep(a: N): F { F(fn(x) { match x { Z => a; S(k) => k; } }) } fn run(g: F, a: N): N { match g { F(f) => f(a); } }"),
  ("nested, no match", lib "fn both(a: N, l: L): L { map(fn(x) { add(call(fn(y) { add(y, x) }, x), a) }, l) }"),
  ("nested, match inside", lib "fn both(a: N, l: L): L { map(fn(x) { add(call(fn(y) { match y { Z => x; S(k) => k; } }, x), a) }, l) }")]

#eval show IO Unit from do
  for (name,text) in seeds do
    let r := look text
    IO.println s!"{name}: accepted {r.accepted}, premises {r.meets}, calls {r.calls}, wrong {r.wrong} {r.why.take 160}"
/-- Random programs with holes and type parameters, and how many meet the premises. -/
def random (from_ n : Nat) : IO Unit := do
  let mut plain := 0
  let mut met := 0
  let mut local_ := 0
  let mut localMet := 0
  for i in List.range n do
    let src := (Tests.SourceSearch.trial (from_+i) true).1
    let r := look src
    unless r.accepted do throw (.userError s!"{from_+i} was refused: {r.why}")
    if (src.splitOn "fn(").length > 1 then
      local_ := local_ + 1
      if r.meets then localMet := localMet + 1
    else
      plain := plain + 1
      if r.meets then met := met + 1 else IO.println s!"claim 1 fails for the seed {from_+i}:\n{src}"
  IO.println s!"without fn(...): the premises hold for {met} of {plain}; with it: for {localMet} of {local_}"
#eval random 0 12
end Right
