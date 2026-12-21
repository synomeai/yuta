import K10.Self
import K10.SelfData

namespace Yuta.K10.Self.Tests
open K7

def a := include_str "../Examples/Self/A.yuta"
def b := include_str "../Examples/Self/B.yuta"
def c := include_str "../Examples/Self/C.yuta"
def d := include_str "../Examples/Self/D.yuta"
def defs := (load (a ++ b ++ c ++ d)).toOption.getD []
#guard defs.length == 33

def rejects (src why : String) : Bool :=
  match load src defs with
  | .error msg => msg == why
  | _ => false
def falseLawSrc := "Proof { fn falseLaw : pi many ghost A:U0. pi many ghost B:U0. Transport(A,B) =
  lam many ghost A:U0. lam many ghost B:U0. reflexive(A); }"
#guard rejects falseLawSrc "falseLaw: signature mismatch"
def reuseTokenSrc := "Impl { fn reuseToken : pi many ghost R:U0. pi once reuse r:R. R =
  lam many ghost R:U0. lam once reuse r:R. r; }"
#guard rejects reuseTokenSrc "reuseToken: contract"
def copySrc := "Impl { fn copy : pi many ghost R:U0. pi once linear r:R. Parts(R,R) =
  lam many ghost R:U0. lam once linear r:R. pack(Parts(R,R),r,r); }"
#guard rejects copySrc "copy: K7 rejected term"
def leakSrc := "Impl { fn leak : pi many ghost R:U0. pi once erase r:R. R =
  lam many ghost R:U0. lam once erase r:R. r; }"
#guard rejects leakSrc "leak: K7 rejected term"
def forgeSrc := "Impl { fn forge : pi many ghost A:U0. pi many ghost R:U0.
    pi once linear t:Lease(A,R). Lease(A,Parts(R,R)) =
  lam many ghost A:U0. lam many ghost R:U0. lam once linear t:Lease(A,R).
    split(t,Lease(A,Parts(R,R)),x,h,pack(Lease(A,Parts(R,R)),x,pack(Parts(R,R),h,h))); }"
#guard rejects forgeSrc "forge: K7 rejected term"
def discardSrc := "Impl { fn discard : pi many ghost A:U0. pi many ghost R:U0.
    pi once linear t:Lease(A,R). A =
  lam many ghost A:U0. lam many ghost R:U0. lam once linear t:Lease(A,R).
    split(t,A,x,h,x); }"
#guard rejects discardSrc "discard: K7 rejected term"
def lieSrc := "Impl { fn lie : pi many ghost A:U0. pi many ghost S:Law(A).
    pi once reuse i:Op(A). pi once reuse j:Op(A). pi once erase h:S(i). Real(A,S) =
  lam many ghost A:U0. lam many ghost S:Law(A). lam once reuse i:Op(A).
    lam once reuse j:Op(A). lam once erase h:S(i). pack(Real(A,S),j,h); }"
#guard rejects lieSrc "lie: K7 rejected term"

def unjustifiedSrc := "Impl { fn unjustified : pi many ghost A:U0. pi many ghost T:Law(A).
    pi once linear p:Real(A,T). Real(A,T) =
  lam many ghost A:U0. lam many ghost T:Law(A). lam once linear p:Real(A,T).
    split(p,Real(A,T),i,h,pack(Real(A,T),double(A,i),h)); }"
#guard rejects unjustifiedSrc "unjustified: K7 rejected term"
def liftedSrc := "Spec { fn lifted : pi many ghost A:U0. pi many ghost T:Law(A). Law(A) =
  lam many ghost A:U0. lam many ghost T:Law(A). lam many ghost i:Op(A).
    T(double(A,i)); }"
#guard rejects liftedSrc "lifted: K7 rejected term"
def constantSrc := "Spec { fn constant : pi many ghost A:U0. Response(A) =
  lam many ghost A:U0. lam many linear c:A. A; }"
#guard rejects constantSrc "constant: K7 rejected term"

-- The specialized and abstract versions agree after beta, including the type.
-- The unreduced explicit type arguments charge c extra logical uses.
def indirect := "Impl { fn indirect : pi many ghost C:U0. pi many ghost R:Response(C).
  pi once linear c:C. Program(C,R,R(c)) =
  lam many ghost C:U0. lam many ghost R:Response(C). lam once linear c:C.
    bind(C,R,R(c),R(c),request(C,R,c),ret(C,R,R(c))); }"
#guard rejects indirect "indirect: K7 rejected term"
def compareForms : Option Bool := do
  let [decl] ← (source.run indirect).toOption | none
  let t ← (lower defs [] 0 decl.body).toOption
  let u ← defs.lookup "direct"
  let v : View := fun x => reduce 64 x
  let i ← inferWith v .nil t
  let j ← inferWith v .nil u
  return contracts v t && (scan v .nil t).isNone && decide (v i = v j) &&
    decide (v t = v u) && (check 64 .nil (v t)).isSome
#guard compareForms == some true

-- These inputs are machine fixtures, not a proof that every external value is typed.
def exec (label : String) (args : List Code) (env : List Value) : Option Value := do
  let t ← defs.lookup label
  let code ← compile 64 .nil t
  run 256 env (args.foldl Code.app code)

def keepsOnlyFirst (label : String) : Bool :=
  match exec label [.pack (some (.var 0)) none] [.atom 12] with
  | some (.pair (some (.atom 12)) none) => true
  | _ => false
#guard keepsOnlyFirst "borrowReturn"
#guard keepsOnlyFirst "move"
#guard keepsOnlyFirst "adapt"
#guard keepsOnlyFirst "reissue"

-- Both the handler and the client here are checked in the same K7 term.
def echo : Bool :=
  match exec "runEcho" [.var 0] [.atom 93] with
  | some (.atom 93) => true
  | _ => false
#guard echo

-- Handler hands the command to the continuation, finish retains both replies.
def twoReplies : Bool :=
  let op := Code.lam (.lam (.app (.var 0) (.var 1)))
  let finish := Code.lam (.lam (.pack (some (.var 1)) (some (.var 0))))
  match exec "twice" [.var 0,.var 1,finish,op,.lam (.var 0)] [.atom 4,.atom 9] with
  | some (.pair (some (.atom 4)) (some (.atom 9))) => true
  | _ => false
#guard twoReplies

-- Check the projected transformation actually performs two applications.
def transformed : Bool := Id.run do
  let wrap := Code.lam (.pack (some (.var 0)) none)
  let some (.pair (some f) none) := exec "transform" [.pack (some wrap) none] [] | return false
  match run 256 [f,.atom 5] (.app (.var 0) (.var 1)) with
  | some (.pair (some (.pair (some (.atom 5)) none)) none) => return true
  | _ => return false
#guard transformed

open SelfData K92
def accepted (t : T) := (K92.check SelfData.env t).toOption.isSome
#guard accepted (involution false) && !accepted (involution true)
#guard accepted inductionProof
#guard [join,unitProof,commProof,assocProof].all accepted
#guard (List.range 3).all fun i => (List.range 3).all fun j =>
  match execute SelfData.env (sumQ (tag i) (tag j)) with
  | .ok (.tag k []) => k == min 2 (i+j)
  | _ => false
#guard !(equal SelfData.env 160 (sumQ (tag 1) (tag 1)) (tag 1)).toOption.isSome
end Yuta.K10.Self.Tests
