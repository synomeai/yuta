import research.B51.Examples
import research.B50Replay

/- Differential fixture. Exact module header, monomorphic Bit encoded by
   0/1, Give as nested Sigma. Only the branch RHSs vary in this experiment. -/
namespace B51.Bridge
open Examples
open YutaLang.Rows (parseRows compileProject)
def src := include_str "../../Examples/B51/Mirror.yuta"

def pairTy : Term n := .sigma lin lin N (.ref T)
def argsTy : Term n := .sigma lin lin (.ref T) pairTy
def triple (l x r : Term n) : Term n := .pack argsTy l (.pack pairTy x r)
def opTy : Term n := .pi .many lin argsTy (.ref T)

-- One translator for both branches. The payload domain remains fixed.
def rhs (env : String → Option (Term n)) : Nat → YutaLang.Rows.Node → E (Term n)
  | 0,_ => .error "depth"
  | _+1,.call name [] => match env name with | some t => .ok t | none => .error "unknown variable"
  | d+1,.call "Node" [a,b,c] => do return node (← rhs env d a) (← rhs env d b) (← rhs env d c)
  | d+1,.call "Give" [a,b,c] => do return triple (← rhs env d a) (← rhs env d b) (← rhs env d c)
  | d+1,.call name [x] => do
    let some f := env name | throw "unknown operation"
    return .app f (← rhs env d x)
  | _,_ => .error "unsupported expression"

def localEnv : String → Option (Term 5)
  | "l" => some (.var 3) | "x" => some (.var 1) | "r" => some (.var 0) | _ => none
def clientEnv : String → Option (Term 7)
  | "l" => some (.var 1) | "x" => some (.var 4) | "r" => some (.var 0)
  | "join" => some (.var 6) | _ => none

def provider (body : Term (n+5)) : Term n :=
  .lam .many lin argsTy (.split (.var 0) (.ref T) (.split (.var 0) (.ref T) body))

private def build (file : String) : E (Term 0) := do
  let f ← parseRows file
  let [⟨"join","args",.branches .inspect [a]⟩,
       ⟨"mirror","t",.branches .fold [z,b]⟩] := f.definitions | throw "unexpected declarations"
  -- This adapter assumes the fixed declaration above. Reject drift in the branch
  -- or binder side instead of silently interpreting another layout.
  unless a.name == "Give" && b.name == "Node" && a.vars == ["l","x","r"] &&
      b.vars == a.vars && z.name == "Empty" && z.body == .call "Empty" [] do throw "layout"
  let op := provider (← rhs localEnv 32 a.body)
  let body ← rhs clientEnv 32 b.body
  let client : Term 0 := .lam .many many opTy (.lam .many lin (.ref T)
    (.elim T (constM T (.ref T)) (.base T) (branch body) (.var 0)))
  let program := Term.app client op
  let _ ← checked program
  -- Local equation on arbitrary fields. A correct type alone is insufficient.
  let openOp : Term 3 := ren Fin.elim0 op
  same (.app openOp (triple (.var 2) (.var 1) (.var 0)))
    (node (.var 0) (.var 1) (.var 2))
  -- Keep every field and index open. Only the declared provider is supplied.
  let lifted : Term 7 := ren Fin.elim0 op
  let env : Sub 7 7 := fun i => if i.val == 6 then lifted else .var i
  same (sub env body) (node (.var 0) (.var 4) (.var 1))
  return program

def tree : B50Replay.Tree → Term 0
  | .empty => .base T
  | .node l x r => node (tree l) (num x.toNat) (tree r)

def test : E Unit := do
  let f ← parseRows src
  -- Since B6.1b the product must accept and run the same call.
  let project ← compileProject 256 f
  let y ← YutaLang.Rows.invoke 256 128 project "mirror" "Node(Node(Empty, On, Empty), Off, Empty)"
  unless y == "Node(Empty, Off, Node(Empty, On, Empty))" do throw "product mirror"
  let via ← build src
  let direct ← build (src.replace "join(Give(l, x, r))" "Node(r, x, l)")
  -- Compare the functions themselves, not only their finite input tables.
  same via direct
  let wrong := src.replace "Node(r, x, l)" "Node(l, x, r)"
  unless (match build wrong with | .error msg => msg == "no common reduct within budget" | _ => false) do throw "lost law check"
  let dup := src.replace "join(Give(l, x, r))" "join(Give(r, x, r))"
  unless (match build dup with | .error msg => msg == "binder usage" | _ => false) do throw "lost linearity check"
  for t in (List.range 4).flatMap B50Replay.all do
    let x := tree t
    let y := tree (B50Replay.expected t)
    for a in [via,direct] do
      expect (.app a x) (.ref T) y
      for b in [via,direct] do
        expect (.app b (.app a x)) (.ref T) x
#guard test.isOk
end B51.Bridge
