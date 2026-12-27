import Yuta.Surface.Reread

open Surface UK2 Surface.Reread

namespace Fuel

def runR (v : View) (c : Case) (x : R α) : IO (α × Case) :=
  match x v c with
  | .ok z => pure z
  | .error (.wrong m) => throw (IO.userError m)
  | .error _ => throw (IO.userError "unexpected stop")

def varAt (i : Nat) := Expr.global (freshName i)

-- Count occurrences in a constructor tree, including repeated subtrees.
def tree : Nat → Expr → Nat × Nat
  | 0,_ => (0,0)
  | n+1,.intro _ _ xs =>
    (xs.map (tree n)).foldl (fun (s,d) (a,b) => (s+a,max d (b+1))) (1,1)
  | n+1,.app _ x => let (s,d) := tree n x; (s+1,d+1)
  | _,_ => (1,1)

def bench (v : View) (width n : Nat) : IO Unit := do
  let start ← IO.monoNanosNow
  let mut c : Case := {env := v.w.env}
  for i in [:n] do
    let t := Expr.intro "Tree" width (List.replicate width (varAt (i+1)))
    let (true,d) ← runR v c (agree deep (varAt i) t) | throw (IO.userError "clash")
    c := d
  let (out,_) ← runR v c (settle (varAt 0))
  let us := ((← IO.monoNanosNow) - start)/1000
  let (nodes,depth) := tree (n+2) out
  unless nodes == (if width == 1 then n+1 else 2^(n+1)-1) && depth == n+1 do
    throw (IO.userError "unexpected tree")
  IO.println s!"width={width} facts={c.facts.length} depth={depth} nodes={nodes} us={us}"

-- A real row for equality, followed by the Z row of N. Use the index
-- terms from the checked signature, substituting fresh names as enter does.
def replay (v : View) (binary := false) : IO Unit := do
  let some g := v.w.env.globals.find? (·.name == "M.test") | throw (IO.userError "test")
  let .pi _ _ ft rest := g.binding.ty | throw (IO.userError "f")
  let .pi _ _ nt body := subst [varAt 0] rest | throw (IO.userError "a")
  let .pi _ _ et _ := subst [varAt 1] body | throw (IO.userError "e")
  let (_,c) ← runR v {env := v.w.env} (do discard (fresh ft); discard (fresh nt); fresh et)
  let ([eq],_) ← runR v c (shapes (varAt 2) et) | throw (IO.userError "refl")
  let (_,d) ← runR v c eq
  let (zero::_,_) ← runR v d (shapes (varAt 1) nt) | throw (IO.userError "Z")
  let (_,r) ← runR v d zero
  let z := Expr.intro "M.N" 0 []
  let call := Expr.app (varAt 0) z
  for (x,y) in r.facts do IO.println s!"{v.w.print [] x} -> {v.w.print [] y}"
  let mut t := call
  let rounds := if binary then 10 else 64
  for i in [1:rounds+1] do
    t ← IO.ofExcept (compute (r.facts.foldl (fun u (x,y) => replace x y 0 u) t))
    let (size,depth) := tree 256 t
    if binary then
      unless size == 5 * 2^i - 3 do throw (IO.userError s!"unexpected size {size}")
    unless depth == 2*i+2 do throw (IO.userError "unexpected depth")
    if [1,2,4,8,10,16,32,64].contains i then IO.println s!"round={i} depth={depth} nodes={size}"
  for n in (if binary then [1,8,10] else [1,8,64,128]) do
    let .error "the equations of a case do not settle" := settleAt r.facts n call
      | throw (IO.userError "unexpected settleAt result")

def check : IO Unit := do
  let file := "research/Equation/Fuel.yuta"
  let src ← IO.FS.readFile file
  let ms ← IO.ofExcept (parse file src)
  let b ← IO.ofExcept (Surface.build ms)
  let answer ← IO.ofExcept (b.world.run "M.run" [])
  unless answer == "Z" do throw (IO.userError answer)
  let .error msg := everything ms b | throw (IO.userError "expected refusal")
  unless msg.contains "the equations of a case do not settle" do throw (IO.userError msg)
  IO.println s!"kernel={answer}, reader={msg}"
  let v : View := {w := b.world, all := ms, mods := ["M"]}
  replay v
  let swapped := src.replace "match e { refl => match a { Z => Z; S(k) => Z; }; }"
    "match a { Z => match e { refl => Z; }; S(k) => match e { refl => Z; }; }"
  let other ← IO.ofExcept (parse file swapped)
  let alt ← IO.ofExcept (Surface.build other)
  IO.ofExcept (everything other alt)
  let again ← IO.ofExcept (alt.world.run "M.run" [])
  unless answer == again do throw (IO.userError "reversed order")
  IO.println s!"reversed order checked, kernel={again}"
  -- Running all 64 rounds on this second program would expand a
  -- binary tree. Stop after a measured prefix of exactly the same steps.
  let binary := "Library M {
    data N { Z; F(N,N); }
    fn test(f:N -> N, a:N, e:f(a) == F(f(f(Z)),f(f(Z)))):N {
      match e { refl => match a { Z => Z; F(l,r) => Z; }; }
    }
    fn flip(n:N):N { match n { Z => F(Z,Z); F(l,r) => Z; } }
    fn run():N { test(flip,Z,refl) }
  }"
  let bs ← IO.ofExcept (parse "binary" binary)
  let bb ← IO.ofExcept (Surface.build bs)
  unless (← IO.ofExcept (bb.world.run "M.run" [])) == "Z" do throw (IO.userError "binary")
  replay {w := bb.world, all := bs, mods := ["M"]} true
  for n in [4,8,16,32,64] do bench v 1 n
  for n in [4,6,8,10,12,14] do bench v 2 n

end Fuel
def main := Fuel.check
