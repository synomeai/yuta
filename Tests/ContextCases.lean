import Tests.ContextChecker

/-! One context, cases written out. -/
namespace ContextCases
open OneContextTrial
open Yuta.Term (Expr E lin Binder apps lift)
open Yuta.Term.Expr
open Yuta.Typing (Decl Table)
open YutaUsage (Mode)

def reuse := Mode.pass .reuse
def N := fam "N" []
def z := intro "N" 0 []
def T := fam "T" []
def star := univ 0
def d : Table := [⟨"T",0,none,[],[⟨[],[]⟩]⟩,⟨"N",0,some [],[],[⟨[],[]⟩,⟨[.child lin []],[]⟩]⟩]
def ok (x : E α) : Bool := x.isOk
def no (x : E α) (why : String) : Bool := match x with | .ok _ => false | .error m => (m.splitOn why).length > 1
def check (t : Expr) (g : Tel := []) := infer d {} true g t
def pair (a : Expr) := sigma lin lin a (lift 1 a)

/-! `λ (X^s : Type). λ (x :ʳ X). (x, x)`: without the mark `x` cannot be used twice. -/
def twice (a : Expr) := lam .many .index a (lam .many reuse (.var 0) (pack (pair (.var 1)) (.var 0) (.var 0)))
#guard ok (check (twice (mark 0 star)))
#guard no (check (twice star)) "sharing requires evidence"
#guard ok (check (app (twice (mark 0 star)) N))
#guard no (check (app (twice (mark 0 star)) T)) "cannot be copied"

/-! A type with an argument: `λ (c^s : N → Type). λ (x :ʳ c 0). (x, x)`. -/
def over := lam .many .index (mark 1 (pi .many .index N star)) (lam .many reuse (app (.var 0) z)
  (pack (pair (app (.var 1) z)) (.var 0) (.var 0)))
#guard ok (check over)
#guard ok (check (app over (lam .many .index N N)))
#guard no (check (app over (lam .many .index N T))) "cannot be copied"

/-! `let X : Type := N in λ (x : X). S x`. -/
def visible := app (lam .many .index star (lam .many lin (.var 0) (intro "N" 1 [.var 0]))) N
#guard ok (check visible)
#guard no (infer d {lets := false} true [] visible) "type mismatch"

/-! `start :ʳ State` with a hidden `State` of which nothing is known. It may stand
in the context of a module, where the term that fills it is made at each
mention. It may not stand under `λ`, where one value would be used twice. -/
def module (state : Expr) : E Tel := do
  let s ← assume d {} [] ⟨.index,state⟩ none
  let x ← assume d {} [s] ⟨reuse,.var 0⟩ none
  return [x,s]
def both := pack (pair (.var 1)) (.var 0) (.var 0)
#guard ok (do let g ← module star; check both g)
#guard no (check (lam .many .index star (lam .many reuse (.var 0) (pack (pair (.var 1)) (.var 0) (.var 0))))) "sharing requires evidence"

/-! `data Reach (State : Type) (start : State) (step : State → State) : State → Type`. -/
def Ps := [star,.var 0,pi .many lin (.var 1) (.var 2)]
def par (a : Expr) : Yuta.Term.Field := .stored (.index a)
def reach : Decl := ⟨"Reach",3,none,Ps ++ [.var 2],
  [⟨Ps.map par,[.var 2,.var 1,.var 0,.var 1]⟩,
   ⟨Ps.map par ++ [par (.var 2),.child lin [.var 3,.var 2,.var 1,.var 0]],[.var 4,.var 3,.var 2,app (.var 2) (.var 1)]⟩]⟩
#guard ok (accept d {} reach)
end ContextCases
