import Tests.K2Typing

namespace Yuta.K2.Tests.Resources
open Mixed

-- The polymorphic identity consumes x, but uses A only as a type.
#guard check .nil poly == some idTy
#guard check args (.app (.app (polyIn 2) (.var 1)) (.var 0)) == some (.var 1)

-- A is abstract: a client cannot assume Share A.
#guard check types (.lam .many .reuse (.var 0) (.var 0)) == none
#guard check more (.var 1) == none
#guard check .nil (.lam .many .linear (.univ 0) (.univ 0)) == none

-- f : A ⊸ A is itself linear. Capture it in λx. f x.
def env : Ctx 2 := .bind types .linear (.pi .once .linear (.var 0) (.var 1))
def closure (k : Calls) : Term 2 :=
  .lam k .linear (.var 1) (.app (.var 1) (.var 0))
def arrow (k : Calls) : Term 2 := .pi k .linear (.var 1) (.var 2)
#guard checkType env (closure .many) == some (arrow .many)
#guard check env (closure .many) == none
#guard check env (closure .once) == some (arrow .once)
#guard check env (.lam .once .linear (.var 1) (.var 0)) == none
#guard check env (.lam .once .linear (.var 1)
  (.app (.var 1) (.app (.var 1) (.var 0)))) == none

-- Replace the captured function with a reusable one.
def shared : Ctx 2 := .bind types .reuse (.pi .many .linear (.var 0) (.var 1))
#guard check shared (closure .many) == some (arrow .many)
#guard check shared (.lam .many .linear (.var 1)
  (.app (.var 1) (.app (.var 1) (.var 0)))) == some (arrow .many)

-- A fresh, closed one-shot identity has no free demand, but its function
-- type does not allow the caller to duplicate an acquired value.
def idOnce : Term 0 := .lam .once .linear (.univ 0) (.var 0)
def onceTy : Term 0 := .pi .once .linear (.univ 0) (.univ 0)
def promote : Term 0 := .app (.lam .many .reuse onceTy (.var 0)) idOnce
#guard check .nil idOnce == some onceTy
#guard checkType .nil promote == some onceTy
#guard check .nil promote == none

-- consume : Π (erased h : A). A → A. A ghost ticket contributes (1,0).
def sink : Ctx 2 := .bind types .reuse
  (.pi .many .erased (.var 0) (.pi .many .linear (.var 1) (.var 2)))
def ticket : Ctx 3 := .bind sink .erased (.var 1)
def send : Term 3 := .app (.var 1) (.var 0)
#guard check ticket send == some (.pi .many .linear (.var 2) (.var 3))
#guard check ticket (.var 0) == none
#guard check ticket (.univ 0) == none
def capturedTicket (k : Calls) : Term 3 :=
  .lam k .linear (.var 2) (.app (.app (.var 2) (.var 1)) (.var 0))
#guard checkType ticket (capturedTicket .many) |>.isSome
#guard check ticket (capturedTicket .many) == none
#guard check ticket (capturedTicket .once) |>.isSome
def twice : Term 3 := .lam .once .linear (.var 2)
  (.app (.app (.var 2) (.var 1)) (.app (.app (.var 2) (.var 1)) (.var 0)))
#guard checkType ticket twice |>.isSome
#guard check ticket twice == none

-- A linear universe argument appears twice in an annotation and once as
-- a runtime variable. Annotation references alone cannot discharge it.
def typeSlot : Ctx 1 := .bind .nil .linear (.univ 0)
def mentions : Term 1 := .pi .many .linear (.var 0) (.var 1)
#guard checkType typeSlot mentions |>.isSome
#guard check typeSlot mentions == none
#guard check typeSlot (.lam .once .reuse mentions (.var 1)) |>.isSome

-- A reusable parameter is budgeted for all clients even when this
-- particular body returns it just once. Both endpoints remain accepted.
def liveTypes : Ctx 1 := .bind .nil .reuse (.univ 0)
def pass : Term 1 := .app (.lam .many .reuse (.univ 0) (.var 0)) (.var 0)
example : Step pass (.var 0) := .beta
#guard check liveTypes pass == some (.univ 0)
#guard check liveTypes (.var 0) == some (.univ 0)
example : measure liveTypes pass ≠ measure liveTypes (.var 0) := by
  intro e
  have bad : K1.Q.many = 1 := congrArg
    (fun r : Option (Demand 1) => ((r.getD (fun _ => 0)) 0).get 0) e
  contradiction
-- A caller cannot depend on that one-use implementation detail.
#guard check typeSlot pass == none

end Yuta.K2.Tests.Resources
