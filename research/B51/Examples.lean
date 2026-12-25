import research.B51.Run

namespace B51.Examples
def table := [Shape.unary,.unit,.chain,.binary,.binary]
def U : Key := ⟨1,.unit⟩
def L : Key := ⟨2,.chain⟩
def T : Key := ⟨3,.binary⟩
def other : Key := ⟨4,.binary⟩
def N : Term n := .ref natK
def zero : Term n := .base natK
def succ (x : Term n) : Term n := .node natK zero x zero
def num : Nat → Term n | 0 => zero | i+1 => succ (num i)
def cons (x l : Term n) : Term n := .node L x l (.base L)
def node (l x r : Term n) : Term n := .node T x l r
def constM (k : Key) (A : Term n) := Term.lam .many .index (.ref k) (wk A)
def ident (A : Term n) := Term.lam .many lin A (.var 0)

def natStep : Term n := .lam .many .index N (.lam .once lin N (succ (.var 0)))
-- Only the base consumes the outer linear argument.
def plus : Term n :=
  .lam .many lin N (.lam .once lin N (.elim natK (constM natK N) (.var 0) natStep (.var 1)))

def mark : Term n :=
  .lam .many lin (.ref L) (.elim L (constM L (.ref L)) (.base L)
    (.lam .many lin N (.lam .once .index (.ref L) (.lam .once lin (.ref L)
      (cons (num 1) (cons (.var 2) (.var 0)))))) (.var 0))

def joinTy : Term n := .pi .many lin N (.pi .once lin (.ref T) (.pi .once lin (.ref T) (.ref T)))
def joiner (extra : Bool) : Term n :=
  let t : Term (n+3) := node (.var 0) (.var 2) (.var 1)
  .lam .many lin N (.lam .once lin (.ref T) (.lam .once lin (.ref T)
    (if extra then .app (ident (.ref T)) t else t)))

-- Step scope in order of increasing de Bruijn index:
-- right result, left result, right index, left index, label, tree, join.
def branch (body : Term (n+5)) : Term n :=
  .lam .many lin N (.lam .once .index (.ref T) (.lam .once .index (.ref T)
    (.lam .once lin (.ref T) (.lam .once lin (.ref T) body))))
def useJoin (left : Fin 7 := 1) : Term 7 :=
  .app (.app (.app (.var 6) (.var 4)) (.var left)) (.var 0)
def client (body : Term 7) : Term 0 :=
  .lam .many many joinTy (.lam .many lin (.ref T)
    (.elim T (constM T (.ref T)) (.base T) (branch body) (.var 0)))
def mirror (extra : Bool) : Term 0 := .app (client (useJoin 1)) (joiner extra)

-- Vector A n specialized to A = Nat. Compute a sequence of linear Sigma
-- cells ending in Unit. This is a dependent family, not a primitive Vec.
def vec (x : Term n) : Term n :=
  .elim natK (constM natK (.univ 0)) (.ref U)
    (.lam .many .index N (.lam .once lin (.univ 0) (.sigma lin lin N (.var 1)))) x

def replicate (mode : YutaUsage.Mode) : Term 0 :=
  .lam .many mode N (.lam .once lin N
    (.elim natK (.lam .many .index N (vec (.var 0))) (.base U)
      (.lam .many .index N (.lam .once lin (vec (.var 0))
        (.pack (vec (succ (.var 1))) (.var 3) (.var 0)))) (.var 0)))

def empty : Scope 0 := ⟨Fin.elim0,Fin.elim0⟩
def checked (t : Term 0) := infer table true empty t

-- Check type before/after logical computation, and erased execution.
def expect (t A v : Term 0) : E Unit := do
  let p ← checked t
  same p.ty A
  let logical := reduce 80 t
  same logical v
  same (← checked logical).ty A
  let actual ← quoteData (← run 256 [] p.code)
  unless actual == v do throw "runtime mismatch"

def tuples (x : Nat) : Nat → Term 0
  | 0 => .base U
  | n+1 => .pack (.univ 0) (num x) (tuples x n)

def vectorTest (n : Nat) : E Unit := do
  let t := Term.app (.app (replicate many) (num 2)) (num n)
  let p ← checked t
  same p.ty (vec (num n))
  let logical := reduce 80 t
  same (← checked logical).ty (vec (num n))
  let expected := tuples 2 n
  let v ← quoteData (← run 256 [] p.code)
  let w ← quoteData (← run 256 [] (← checked logical).code)
  unless v == expected && w == expected do throw "vector contents"

def reject (t : Term 0) (reason : String) : E Unit := do
  match checked t with
  | .ok _ => throw s!"unexpected acceptance: {reason}"
  | .error msg => unless msg == reason do throw s!"{reason}: got {msg}"

def checks : E Unit := do
  for n in List.range 7 do
    for m in List.range 7 do expect (.app (.app plus (num n)) (num m)) N (num (n+m))
    expect (.app mark (cons (num n) (.base L))) (.ref L) (cons (num 1) (cons (num n) (.base L)))
    vectorTest n
  let e := Term.base (n := 0) T
  let t := node (node e zero e) (num 2) e
  let target := node e (num 2) (node e zero e)
  for a in [false,true] do
    expect (.app (mirror a) t) (.ref T) target
    for b in [false,true] do
      expect (.app (mirror b) (.app (mirror a) t)) (.ref T) t
  -- Under an open binder: a type-level successor exposes exactly one cell.
  same (vec (succ (.var 0 : Term 1))) (.sigma lin lin N (wk (vec (.var 0))))
  let _ ← infer table false (empty.push .index N) (vec (.var 0))
  let _ ← checked (Term.pi .many lin N (vec (.var 0)))
  reject (.app (mirror false) (.base other)) "no common reduct within budget"
  reject (.ref ⟨3,.chain⟩) "unknown family"
  reject (.node natK (num 1) zero zero) "noncanonical padding"
  -- Predecessor cannot be expressed by pretending its raw predecessor
  -- index is a live child. The shallow route must stay available.
  reject (.elim natK (constM natK N) zero
    (.lam .many .index N (.lam .once lin N (.var 1))) (num 3)) "binder usage"
  reject (client (useJoin 0)) "binder usage"
  reject (client (useJoin 3)) "binder usage"
  reject (replicate lin) "repeated capture"
  reject (.lam .many many (.pi .once lin N N) (.var 0)) "no sharing evidence"
  -- The length is usable as a type index and consumed once by the term.
  let depTy := Term.pi (n := 0) .many many N (.pi .once lin N (vec (.var 0)))
  same (← checked (replicate many)).ty depTy
  let erased (x : Term 0) := Term.app (.lam .many .index N zero) x
  unless (← checked (erased zero)).code == (← checked (erased (num 4))).code do throw "index leak"
  let pairTy : Term 0 := .sigma lin lin N N
  expect (.split (.pack pairTy (num 1) (num 2)) N (.app (.app plus (.var 1)) (.var 0))) N (num 3)
  reject (.lam .many .index N (.var 0)) "binder usage"
  reject (.lam .many (.pass .erased) N (.var 0)) "binder usage"
  reject (.lam .many lin (.ref T)
    (.elim T (constM T (.ref T)) (.var 0)
      (branch (node (.var 1) (.var 4) (.var 0))) (.base T))) "repeated capture"
  reject (.pack (vec (num 2)) zero (.base U)) "no common reduct within budget"
  -- A raw successor in another family never triggers the Nat recursor.
  unless sweep (.elim natK (constM natK N) zero natStep (.base other) : Term 0)
    == .elim natK (constM natK N) zero natStep (.base other) do throw "foreign iota"
-- A failing result must fail the build.
#guard checks.isOk
end B51.Examples
