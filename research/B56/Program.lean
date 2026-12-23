import research.B55.Cost
namespace B56
open B53 B53.Examples
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

def L : Key := ⟨1,Tests.Direct.listD⟩
def ds := [natK.decl,L.decl]
def emptyList : Term n := .node L Tests.Direct.nilTag Fin.elim0
def cons (h t : Term n) : Term n :=
  .node L Tests.Direct.consTag fun i => if i.val = 0 then h else t
def input : List Nat → Term 0
  | [] => emptyList
  | x::xs => cons (num x) (input xs)

def program (body : Term 4) : Term 0 :=
  .lam .many lin (.ref L) (.elim L [[],[false,true]] (constM L (.ref L))
    (fun j => if j.val = 0 then emptyList else
      .lam .once lin N (.lam .once .index (.ref L) (.lam .once lin (.ref L) body))) (.var 0))
def worker := program (cons (succ (.var 2)) (.var 0))

open YutaRun (Code) in
def resultBody : YutaRun.Code :=
  .pair (B54.selector 2 1) (B54.fields
    [.pair (B54.selector 2 1) (B54.fields [.slot 2]), .slot 0])

def nilBody : YutaRun.Code := .pair (B54.selector 2 0) B54.endFields
def armBody : YutaRun.Code := .split (.slot 0) (.split (.slot 0)
  (.app (.app (.app (.lam true (.lam false (.lam true resultBody))) (.slot 3)) .absent)
    (.app (.app (.slot 8) (.slot 8)) (.slot 1))))
def dispatch : YutaRun.Code := .app (.app (.app (.slot 1) (.lam true nilBody))
    (.lam true armBody)) (.slot 0)
def stepCode : YutaRun.Code := .lam true (.split (.slot 0) dispatch)
def loopCode : YutaRun.Code := .app
  (.app (.lam true (.app (.slot 0) (.slot 0))) (.lam true stepCode)) (.slot 0)
def binary := YutaRun.Code.lam true loopCode

theorem size : B55.nodes binary = 62 := by rfl
-- Reduce the closed check in stages, discharging term equalities between stages.
theorem compiled : B54.compile ds worker = .ok binary := by
  repeat' first | rfl | (cbv <;> simp)

def rejected (t : Term 4) := match B54.compile ds (program t) with
  | .error "binder usage" => true
  | _ => false
#guard rejected (cons (.var 2) (cons (.var 2) (.var 0)))
#guard rejected (cons (.var 2) (.var 1))
#guard rejected (cons (.var 2) emptyList)
#guard rejected (cons (.var 2) (cons (.var 2) (.var 1)))
end B56
