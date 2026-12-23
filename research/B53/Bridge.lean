import research.B53.Examples
import research.B50Replay

/- Differential fixture. Exact module header, monomorphic Bit encoded by
   0/1, Give as nested Sigma. Only the branch RHSs vary in this experiment. -/
namespace B53.Bridge
open Examples (N num constM)
open YutaLang.Rows (parseRows compileProject)
def src := include_str "../../Examples/B51/Mirror.yuta"

def D : YutaRun.Direct.Decl := ⟨⟨true,[[],[.child,.param,.child]]⟩,rfl⟩
def T : Key := ⟨1,D⟩
def ds := [natK.decl,D]
def routes : Routes := [[],[true,false,true]]
def base : Term n := .node T ⟨0,by decide⟩ Fin.elim0
def node (l x r : Term n) : Term n :=
  .node T ⟨1,by decide⟩ (fun i => if i.val = 0 then l else if i.val = 1 then x else r)

def close (body : Term m) : Nat → Term n → E (Term n)
  | 0,_ => .error "depth"
  | a+1,.pi c b A B => do return .lam c b A (← close body a B)
  | _+1,_ => if h : m = n then .ok (h ▸ body) else .error "scope"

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
  | "l" => some (.var 3) | "x" => some (.var 2) | "r" => some (.var 0)
  | "join" => some (.var 6) | _ => none

def provider (body : Term (n+5)) : Term n :=
  .lam .many lin argsTy (.split (.var 0) (.ref T) (.split (.var 0) (.ref T) body))

def build (file : String) : E (Term 0) := do
  let f ← parseRows file
  let [⟨"join","args",.branches .inspect [a]⟩,
       ⟨"mirror","t",.branches .fold [z,b]⟩] := f.definitions | throw "unexpected declarations"
  -- This adapter assumes the fixed declaration above. Reject drift in the branch
  -- or binder side instead of silently interpreting another layout.
  unless a.name == "Give" && b.name == "Node" && a.vars == ["l","x","r"] &&
      b.vars == a.vars && z.name == "Empty" && z.body == .call "Empty" [] do throw "layout"
  let [_,dt,_] := f.types | throw "expected header"
  unless (← YutaLang.Rows.declare dt).decl == D do throw "unexpected tree"
  let op : Term 0 := provider (← rhs localEnv 32 a.body)
  let body ← rhs clientEnv 32 b.body
  let M : Term 2 := constM T (.ref T)
  let branch ← close body 8 (methodTy T routes M ⟨1,by decide⟩)
  let client : Term 0 := .lam .many many opTy (.lam .many lin (.ref T)
    (.elim T routes M (fun j => if j.val = 0 then base else branch) (.var 0)))
  let program := Term.app client op
  let _ ← Examples.checked ds program
  -- Local equation on arbitrary fields. A correct type alone is insufficient.
  let openOp : Term 3 := ren Fin.elim0 op
  same (.app openOp (triple (.var 2) (.var 1) (.var 0)))
    (node (.var 0) (.var 1) (.var 2))
  -- Keep every field and index open. Only the declared provider is supplied.
  let lifted : Term 7 := ren Fin.elim0 op
  let env : Sub 7 7 := fun i => if i.val == 6 then lifted else .var i
  same (sub env body) (node (.var 0) (.var 2) (.var 3))
  return program

def tree : B50Replay.Tree → Term 0
  | .empty => base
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
      Examples.expect ds (.app a x) (.ref T) y
      for b in [via,direct] do
        Examples.expect ds (.app b (.app a x)) (.ref T) x
#eval test
#guard test.isOk
end B53.Bridge
