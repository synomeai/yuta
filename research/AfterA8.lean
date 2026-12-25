import YutaLang.Resolve
import YutaRun.Machine

/- A disposable consumer fixture. The three raw expressions below exercise
   the existing parser; they are NOT proposed new top-level syntax. -/
namespace AfterA8
open YutaLang YutaCore YutaUsage

def api := "Spec Flip {
  fn Pair(index A: U0): U0 = sig linear linear l: A. A;
  fn reuse flip(many index A: U0, linear pair: Pair(A)): Pair(A);
  fn ghost law(many index A: U0, index x: A, index y: A,
               index P: pi index pair: Pair(A). U0,
               linear h: P(pack(Pair(A),y,x))): P(flip(A,pack(Pair(A),x,y)));
}"

def result := "sig reuse erase run: (pi many index A: U0. pi linear input: Pair(A). Pair(A)).
  pi index A: U0. pi index x: A. pi index y: A.
  pi index P: (pi index pair: Pair(A). U0).
  pi linear h: P(pack(Pair(A),x,y)). P(run(A,pack(Pair(A),x,y)))"

def consumer (body : String) :=
  "pack(" ++ result ++ ",
    lam many index A: U0. lam linear input: Pair(A). flip(A,flip(A,input)),
    lam index A: U0. lam index x: A. lam index y: A.
    lam index P: (pi index pair: Pair(A). U0). lam linear h: P(pack(Pair(A),x,y)).
    " ++ body ++ ")"

def proofBody := "law(A,x,y,lam index p: Pair(A). P(flip(A,p)),law(A,y,x,P,h))"

def parseExpr (s : String) := Std.Internal.Parsec.String.Parser.run
  (expr <* Std.Internal.Parsec.eof) s

def prepare (body : String) : E OpenSpec := do
  let [.spec name fs] ← parse api | throw "bad spec"
  let s ← prepareSpec 32 name fs
  let g := s.tel
  let t ← lower s.defs g.names g.n (← parseExpr (consumer body))
  let a ← lower s.defs g.names g.n (← parseExpr result)
  let c ← (YutaLink.prepare 32 g.ctx t a).mapError reprStr
  return {s with client := c}

def direct := "split(pair, w: Pair(A), l, r, pack(Pair(A),r,l))"
def rebuilt := "(lam linear p: Pair(A). split(p, w: Pair(A), l, r, pack(Pair(A),r,l)))
    (split(pair, u: Pair(A), a, b, pack(Pair(A),a,b)))"

def bindProvider (s : OpenSpec) (body : String) : E Output := do
  let [.provider i,.provider p] ← parse ("Impl I : Spec.Flip { fn flip(A,pair) { " ++ body ++ " } }
    Proof H : Spec.Flip for Impl.I { fn law(A,x,y,P,h) { h } }") | throw "bad provider"
  assemble 32 ⟨s,[i,p]⟩ ["Impl.I","Proof.H"]

-- Diagnostic, not an expectation that the current restriction persist.
-- With an executable client, inspect the open body before specialization.
def inspectImport : E String := do
  let src := include_str "AfterA8.yuta"
  let pkg ← load 32 (← parse src) "Share"
  let defs := pkg.spec.defs
  let ty ← lower defs [] 0 (← parseExpr "pi many index P: U0. pi linear h: P. P")
  let ctx := Ctx.bind .nil (.pass .ghostReuse) ty
  let live ← lower defs ["id"] 1 (← parseExpr "lam many index P: U0. lam linear h: P. id(P,h)")
  match YutaCheck.check 32 ctx live (wk ty) with
  | .ok _ => throw "ghost escaped to runtime"
  | .error .unknown => throw "inconclusive live check"
  | .error (.rejected .budget) => pure ()
  | .error e => throw (reprStr e)
  let ok ← load 32 (← parse (src.replace "{ id(P,h) }" "{ h }")) "Share"
  let _ ← assemble 32 ok ["Proof.Both"]
  match assemble 32 pkg ["Proof.Both"] with
  | .error e => return "shared proof reference: " ++ e
  | .ok _ => return "shared proof reference: accepted"

def test : E Unit := do
  let s ← prepare proofBody
  -- A client cannot assume the selected function reduces to a constructor.
  match prepare "h" with
  | .error e => unless e.contains "mismatch" do throw e
  | .ok _ => throw "accepted a proof depending on private reduction"
  match bindProvider s "pair" with
  | .error e => unless e.contains "mismatch" do throw e
  | .ok _ => throw "identity satisfies the round trip but violates the required flip law"
  for body in [direct, rebuilt] do
    let out ← bindProvider s body
    let some (.pair run .absent) := YutaRun.emit out.plan | throw "projection"
    let code := YutaRun.Code.app (.app run .absent) (.slot 0)
    let input := YutaRun.Value.pair (.atom .left 11) (.atom .right 23)
    let .pair (.atom .left 11) (.atom .right 23) ← YutaRun.eval 128 [input] code
      | throw "wrong result"

end AfterA8

def main : IO Unit := do
  match AfterA8.inspectImport with
  | .ok msg => IO.println msg
  | .error e => throw (IO.userError e)
  match AfterA8.test with
  | .ok _ => IO.println "Flip: open client, two providers, projection and two negative checks OK"
  | .error e => throw (IO.userError e)
