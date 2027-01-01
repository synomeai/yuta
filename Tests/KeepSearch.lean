import Yuta.Kernel_ReductionRequest

/-! UK-H28: what may stay of a field beside the recursive result made from it?
First every use a field can have, then random recursions over families whose
fields have each available value grant. A recursion that the kernel accepts has to
be accepted after every step it runs, by the same context: a value that may be
used once is then not used twice. -/
namespace Tests.KeepSearch
open Yuta.Term Yuta.Term.Expr YutaUsage

def modes : List Grant := [.index,.linear,.erased,.reuse,.ghostReuse,.mixed]

/-- `keep b` is the most that costs nothing beside the result: any other use
`c` that costs nothing weighs no more than it does. -/
theorem most (b c : Grant) (uniform : b ≠ .mixed) (free : c.weight + b.weight = b.weight) (i : Fin 2) :
    rank (c.weight.get i) ≤ rank ((keep b).weight.get i) := by
  have free : c.weight.get i + b.weight.get i = b.weight.get i := congrArg (·.get i) free
  revert free
  rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl <;>
    rcases b.cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      rcases c.cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | contradiction | decide

-- A mixed field can leave a hidden use even though keep drops the field.
example : Grant.erased.weight + Grant.mixed.weight = Grant.mixed.weight ∧
    (keep .mixed).weight.get 0 = 0 := ⟨by apply Grade.ext; intro i; match i with | 0 | 1 => rfl,rfl⟩

/-! ### Random recursions -/

abbrev Gen := StateM StdGen
def pick (n : Nat) : Gen Nat := do
  let (x,g) := randNat (← get) 0 (n-1)
  set g
  return x

/-- `T i`: a leaf, one part, or two parts, all of use `modes[i]`. -/
def name (i : Nat) := s!"T{i}"
def env : E Env := (List.range 5).foldlM (init := {}) fun d i =>
  let part := Field.child (modes[i]?.getD .index) []
  let f : Family := ⟨[],[⟨[],[]⟩,⟨[part],[]⟩,⟨[part,part],[]⟩]⟩
  if i < 3 then declare d (name i) f else declareData d (name i) f

/-- Whether variable `v` is a value of `T i`. A result has the motive's type. -/
def isTree (g : Ctx) (i v : Nat) : Bool := match g[v]? with
  | some b => (match b.ty with | .app (.lam _ _ _ t) x => subst [x] t | t => t) == fam (name i) []
  | none => false

partial def term (g : Ctx) (i fuel : Nat) : Gen Expr := do
  let here := (List.range g.length).filter (isTree g i)
  if !here.isEmpty && (fuel == 0 || (← pick 3) != 0) then return .var (here[← pick here.length]?.getD 0)
  if fuel == 0 then return .intro (name i) 0 []
  match ← pick 3 with
  | 0 => return .intro (name i) 0 []
  | 1 => return .intro (name i) 1 [← term g i (fuel-1)]
  | _ => return .intro (name i) 2 [← term g i (fuel-1),← term g i (fuel-1)]

/-- A tree that has each of the values once. -/
partial def gather (i : Nat) : List Expr → Expr
  | [] => .intro (name i) 0 []
  | [x] => x
  | x::xs => .intro (name i) 2 [x,gather i xs]

/-- Most bodies use each of the first `n` variables that must be used once, and
sometimes one that need not be. The rest are random. -/
def body (g : Ctx) (n i : Nat) : Gen Expr := do
  if (← pick 5) == 0 then return ← term g i 2
  let mut xs := []
  for v in List.range g.length do
    if isTree g i v then
      let must := v < n && !(g[v]?.any (unrestricted ·.mode))
      let rare := if (g[v]?.any (·.mode == .index)) then 8 else 2
      if must || (← pick rare) == 0 then xs := .var v :: xs
  return gather i xs

def subject (i : Nat) : Gen Expr := do
  match ← pick 3 with
  | 0 => return .intro (name i) 1 [.var 0]
  | 1 => return .intro (name i) 2 [.var 0,.intro (name i) 0 []]
  | _ => return .intro (name i) 2 [.intro (name i) 0 [],.intro (name i) 1 [.var 0]]

def sample (d : Env) : Gen (Request × Expr) := do
  let i ← pick 5
  let out ← if (← pick 4) != 0 then pure i else pick 5
  -- The value to match, and one more of the same type.
  let own := modes[i]?.getD .index
  let first ← if (← pick 4) != 0 then pure own else (fun n => modes[n]?.getD .index) <$> pick 5
  let other := if (← pick 2) == 0 then .index else modes[out]?.getD .index
  let g : Ctx := [⟨first,fam (name i) []⟩,⟨other,fam (name out) []⟩]
  let motive := Expr.lam .many .index (fam (name i) []) (fam (name out) [])
  let some f := (d.families.lookup (name i)).map (·.2) | return (⟨[],.univ 0⟩,.univ 0)
  let mut arms := []
  let mut routes := []
  for row in f.rows do
    let bits ← row.fields.mapM fun _ => return (← pick 4) != 0
    let .ok s := branchScope (name i) row bits motive | return (⟨[],.univ 0⟩,.univ 0)
    arms := arms ++ [s.abstractBody (← body (s.ctx ++ g) s.ctx.length out)]
    routes := routes ++ [bits]
  return (⟨g,fam (name out) []⟩,.elim (name i) routes motive arms (← subject i))

/-- Whether an arm uses a part and the result made from it. -/
def beside : Expr → Bool
  | .elim _ routes _ bs _ => (routes.zip bs).any fun (bits,b) =>
    let width := (bits.map fun r => if r then 2 else 1).sum
    let rec strip : Nat → Expr → Expr
      | n+1,.lam _ _ _ t => strip n t
      | _,t => t
    let t := strip width b
    let used := fun i => mapVars (fun d j => if j == i then .global "used" else .var (j+d)) 0 t != t
    let rec at_ : Nat → List Bool → Bool
      | _,[] => false
      | n,true::bits => (used (n-1) && used (n-2)) || at_ (n-2) bits
      | n,false::bits => at_ (n-1) bits
    at_ width bits
  | _ => false

def run : Expr → Option Expr
  | .app f x => step (.app f x) <|> (run f).map (.app · x)
  | t => step t

/-- Every step at the head, checked again with the same request. -/
def follow (d : Env) (q : Request) : Nat → Expr → Except (Expr × String) Nat
  | 0,_ => .ok 0
  | n+1,t => match run t with
    | none => .ok 0
    | some u => match q.check d u with
      | .error m => .error (u,m)
      | .ok () => (· + 1) <$> follow d q n u

def main (args : List String) : IO UInt32 := do
  let count := (args.head?.bind (·.toNat?)).getD 200000
  let d ← IO.ofExcept env
  let mut gen := mkStdGen 28
  let mut accepted := 0
  let mut both := 0
  let mut steps := 0
  let mut bad := 0
  for _ in List.range count do
    let ((q,t),next) := (sample d).run gen
    gen := next
    if (q.check d t).isOk then
      accepted := accepted + 1
      match follow d q 12 t with
      | .ok n =>
        steps := steps + n
        if beside t then both := both + 1
      | .error (u,m) =>
        if bad == 0 then IO.println s!"counterexample: {repr q.ctx} ⊢ {repr q.expected}\n{repr t}\nbecomes\n{repr u}\n{m}"
        bad := bad + 1
  IO.println s!"{count} recursions, {accepted} accepted, {both} of them with a part beside its result, {steps} steps, {bad} counterexamples"
  return if bad == 0 then 0 else 1
end Tests.KeepSearch
def main := Tests.KeepSearch.main
