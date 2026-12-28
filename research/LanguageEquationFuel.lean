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

-- origin/main 0f47e5f, Reread.settleAt. Its agree appends the same
-- pairs on this acyclic chain (fresh variables, no previous occurrences).
def mainSettle (facts : List (Expr × Expr)) : Nat → Expr → E Expr
  | 0,_ => throw "the equations of a case do not settle"
  | n+1,t => do
    let next ← compute (facts.foldl (fun t (x,y) => replace x y 0 t) t)
    if next == t then return t else mainSettle facts n next

-- The automaton returns a single class name. Observe the whole finite
-- tree one constructor at a time, as repeated pattern matching does.
def observe (table : Equations) : Nat → Expr → E Expr
  | 0,t => return t
  | n+1,t => do
    match ← settleAt table t with
    | .intro k i xs => return .intro k i (← xs.mapM (observe table n))
    | u => return u

def bench (v : View) (width n : Nat) : IO Unit := do
  let start ← IO.monoNanosNow
  let mut c : Case := {env := v.w.env}
  for i in [:n] do
    let t := Expr.intro "Tree" width (List.replicate width (varAt (i+1)))
    let (true,d) ← runR v c (agree deep (varAt i) t) | throw (IO.userError "clash")
    c := d
  let (root,_) ← runR v c (settle (varAt 0))
  let out ← IO.ofExcept (observe c.facts (n+1) root)
  let us := ((← IO.monoNanosNow) - start)/1000
  let (nodes,depth) := tree (n+2) out
  unless nodes == (if width == 1 then n+1 else 2^(n+1)-1) && depth == n+1 do
    throw (IO.userError "unexpected tree")
  let stored := c.equations.foldl (fun total (x,y) =>
    total + (tree (n+2) x).1 + (tree (n+2) y).1) 0
  unless stored == (width+2)*n do throw (IO.userError "nonlinear storage")
  let mainFacts := (List.range n).map fun i =>
    (varAt i, Expr.intro "Tree" width (List.replicate width (varAt (i+1))))
  let old ← IO.ofExcept (mainSettle mainFacts 64 (varAt 0))
  unless old == out do throw (IO.userError "different from main")
  IO.println s!"width={width} facts={c.equations.length} transitions={c.facts.length} stored={stored} depth={depth} nodes={nodes} main={(tree (n+2) old).1} us={us}"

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
  let original := Expr.app (varAt 0) (varAt 1)
  let rhs := Expr.intro "M.N" 1 (List.replicate (if binary then 2 else 1) (.app (varAt 0) call))
  let point := Expr.global (partName 0)
  -- main has no equality match. Supply its append-only solver the same
  -- index and Z equations. The proof itself is absent from both queries.
  let mainFacts := [(original, point),(point, rhs),(varAt 1,z)]
  for t in [original,call,rhs] do
    let u ← IO.ofExcept (settleAt r.facts t)
    let (size,depth) := tree 256 u
    let old ← IO.ofExcept (mainSettle mainFacts 64 t)
    IO.println s!"binary={binary} {v.w.print [] t} => {v.w.print [] u}, depth={depth} nodes={size} main={(tree 256 old).1}"
    unless u == rhs && size == (if binary then 7 else 4) do throw (IO.userError "lost common representative")
    unless (← IO.ofExcept (settleAt r.facts u)) == u do throw (IO.userError "unstable result")
  -- A hypothesis that already contains its own left side still has force.
  let (true,self) ← runR v c (agree deep call rhs) | throw (IO.userError "self clash")
  let (true,_) ← runR v self (equal deep rhs call) | throw (IO.userError "lost self equation")

-- Purely syntactic stress test. A self equation can be used more than
-- 64 times in one query. A key shared after specialization keeps both values.
def stress (v : View) : IO Unit := do
  let c : Case := {env := v.w.env}
  let x := varAt 1
  let y := varAt 2
  let z := Expr.intro "M.N" 0 []
  let succ := fun a => Expr.intro "M.N" 1 [a]
  let f := Expr.app (varAt 0)
  let (true,s) ← runR v c (agree deep x (succ x)) | throw (IO.userError "self")
  let nested := (List.range 128).foldl (fun t _ => succ t) x
  let (true,_) ← runR v s (equal deep nested x) | throw (IO.userError "128 contractions")
  let (true,d) ← runR v c (agree deep (f x) y) | throw (IO.userError "first key")
  let (true,d) ← runR v d (agree deep (f z) (succ z)) | throw (IO.userError "second key")
  let (true,d) ← runR v d (agree deep x z) | throw (IO.userError "same argument")
  for t in [f x,f z,y] do
    let (true,_) ← runR v d (equal deep t (succ z)) | throw (IO.userError "lost collision")
  let (false,_) ← runR v d (agree deep y z) | throw (IO.userError "lost clash")
  IO.println "128 contractions, common key and clash checked"

-- A chain of congruence merges. The equations refer only to the tips.
def cascade (n : Nat) : IO Unit := do
  let f := Expr.app (varAt 0)
  let iter := fun x => (List.range n).foldl (fun t _ => f t) x
  let fs := [(varAt 1,varAt 2),(iter (varAt 1),varAt 3),(iter (varAt 2),varAt 4)]
  let start ← IO.monoNanosNow
  let .ok table := Ground.solve fs | throw (IO.userError "closure")
  let us := ((← IO.monoNanosNow) - start)/1000
  unless canon table (varAt 3) == canon table (varAt 4) do throw (IO.userError "missing transitivity")
  let ts := Ground.pool fs
  IO.println s!"cascade n={n} pool={ts.length} transitions={table.length} solve_us={us}"

def boundary : IO Unit := do
  let f := varAt 0
  let b := varAt 1
  let n := Expr.fam "M.N" []
  let z := Expr.intro "M.N" 0 []
  let idN := Expr.lam .many (.pass .reuse) n (.var 0)
  let app := Expr.app f z
  let .ok table := Ground.solve [(f,idN),(app,b)] | throw (IO.userError "beta")
  let raw ← IO.ofExcept (compute (.app idN z))
  let left ← IO.ofExcept (settleAt table b)
  let right ← IO.ofExcept (settleAt table raw)
  unless raw == z && canon table app == canon table (.app idN z) do
    throw (IO.userError "ground congruence")
  IO.println s!"mixed beta: g=id, g(Z)=b, kernel id(Z)=Z, reader b=Z: {left == right}"
  let .ok r := Ground.solve [(.app f app,z)] | throw (IO.userError "nested")
  let lifted := fun t => Expr.lam .many (.pass .reuse) n (.app (.app (varAt 2) (.var 0)) t)
  unless canon r (lifted (.app f (.app f app))) == canon r (lifted app) do
    throw (IO.userError "nested under binder")

def check : IO Unit := do
  let file := "research/scripts/language-equation/Fuel.yuta"
  let src ← IO.FS.readFile file
  let ms ← IO.ofExcept (parse file src)
  let b ← IO.ofExcept (Surface.build ms)
  let answer ← IO.ofExcept (b.world.run "M.run" [])
  unless answer == "Z" do throw (IO.userError answer)
  IO.ofExcept (everything ms b)
  IO.println s!"kernel={answer}, reader=ok"
  let v : View := {w := b.world, all := ms, mods := ["M"]}
  replay v
  stress v
  boundary
  for n in [4,8,16,32] do cascade n
  let swapped := src.replace "match e { refl => match a { Z => Z; S(k) => Z; }; }"
    "match a { Z => match e { refl => Z; }; S(k) => match e { refl => Z; }; }"
  if swapped == src then throw (IO.userError "missing swap")
  let other ← IO.ofExcept (parse file swapped)
  let alt ← IO.ofExcept (Surface.build other)
  IO.ofExcept (everything other alt)
  let again ← IO.ofExcept (alt.world.run "M.run" [])
  unless answer == again do throw (IO.userError "reversed order")
  IO.println s!"reversed order checked, kernel={again}"
  let binary := "Library M {
    data N { Z; F(N,N); }
    fn test(f:N -> N, a:N, e:f(a) == F(f(f(Z)),f(f(Z)))):N {
      match e { refl => match a { Z => Z; F(l,r) => Z; }; }
    }
    fn flip(n:N):N { match n { Z => F(Z,Z); F(l,r) => Z; } }
    fn run:N { test(flip,Z,refl) }
  }"
  let bs ← IO.ofExcept (parse "binary" binary)
  let bb ← IO.ofExcept (Surface.build bs)
  unless (← IO.ofExcept (bb.world.run "M.run" [])) == "Z" do throw (IO.userError "binary")
  IO.ofExcept (everything bs bb)
  IO.println "binary kernel=Z, reader=ok"
  replay {w := bb.world, all := bs, mods := ["M"]} true
  for n in [4,8,16,32,64] do bench v 1 n
  for n in [4,6,8,10,12,14] do bench v 2 n

end Fuel
def main := Fuel.check
