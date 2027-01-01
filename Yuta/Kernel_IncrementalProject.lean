import Yuta.Kernel_InterfaceReuse
import Yuta.Kernel_EnvironmentNormalization
import Yuta.Kernel_ResourceReduction

namespace Yuta.ProjectChecking.Incremental
open Yuta.Term Yuta.Metatheory

-- Ordered, independent closed requests. The provider, laws and concrete
-- assignment are invalidation inputs, never evidence of successful linking.
local instance : DecidableEq Expr := fun x y => decidable_of_iff (x == y) (Expr.eqb_iff x y)
structure Job where
  name : String
  expected : Expr
  term : Expr
  fuel : Nat
  provider : String
  revision : Nat
  laws : List Expr
  allocation : List (Nat × Nat)
  deriving DecidableEq

abbrev Code (d : Env) (j : Job) := Artifact d j.expected j.term j.fuel
variable {d e : Env} {j : Job}

def build (d : Env) (j : Job) : E (Code d j) :=
  match src : Request.check ⟨[],j.expected⟩ d j.term with
  | .error msg => .error msg
  | .ok _ => emit (d := d) (a := j.expected) ⟨j.term,src⟩ j.fuel

def image : E (Code d j) → E Dynamic.Block
  | .ok a => .ok a.block
  | .error msg => .error msg

theorem buildEq (d : Env) (j : Job) :
    image (build d j) = Dynamic.compile d j.expected j.term j.fuel := by
  unfold build Dynamic.compile
  split
  · rename_i h
    rw [h]
    rfl
  · rename_i h
    conv => rhs; rw [h]
    unfold emit
    simp only [Bind.bind,Except.bind]
    split <;> rename_i h' <;> (conv => rhs; rw [h']) <;> rfl

structure Row (d : Env) where
  job : Job
  result : E (Code d job)
  reused : Bool

def Row.outcome (r : Row d) := (r.job.name,image r.result)

-- Require exact positional identity before testing dependencies. This also
-- handles duplicate labels without resolving one client's job against another.
def lookup (e : Env) (r : Option (Row d)) (j : Job) : Option (Code d j) := do
  let some r := r | none
  if eq : r.job = j then
    guard (current d e j.expected && j.laws.all (current d e))
    let .ok a := r.result | none
    some (eq ▸ a)
  else none

def refresh (e : Env) (r : Option (Row d)) (j : Job) : Row e :=
  match lookup e r j with
  | none => ⟨j,build e j,false⟩
  | some a =>
    match a.hit e with
    | some b => ⟨j,.ok b,true⟩
    | none => ⟨j,build e j,false⟩

theorem refreshEq (e : Env) (r : Option (Row d)) (j : Job) :
    (refresh e r j).outcome = (j.name,Dynamic.compile e j.expected j.term j.fuel) := by
  unfold refresh
  split
  · exact congrArg (Prod.mk j.name) (buildEq e j)
  · rename_i a _
    have h := cleanEq a e
    unfold incremental at h
    split
    · rename_i b hit
      rw [hit] at h
      exact congrArg (Prod.mk j.name) h
    · exact congrArg (Prod.mk j.name) (buildEq e j)

def update (e : Env) : List (Row d) → List Job → List (Row e)
  | _,[] => []
  | old,j::js => refresh e old.head? j :: update e old.tail js

def clean (e : Env) (jobs : List Job) :=
  jobs.map fun j => (j.name,Dynamic.compile e j.expected j.term j.fuel)

theorem exactBuild (e : Env) (old : List (Row d)) (jobs : List Job) :
    (update e old jobs).map Row.outcome = clean e jobs := by
  induction jobs generalizing old with
  | nil => rfl
  | cons j js ih => rw [update,List.map_cons,refreshEq,ih]; rfl

-- An untrusted candidate has no source or generator proof. Compare both
-- code and evaluation depth with a fresh build before issuing any witness.
structure Saved where
  job : Job
  code : YutaRun.Code
  depth : Nat

def restore (d : Env) (j : Job) (s : Saved) : Option (Code d j) := do
  guard (s.job = j)
  let .ok a := build d j | none
  guard (a.block.code = s.code ∧ a.block.depth = s.depth)
  return a

theorem restored {s a} (h : restore d j s = some a) :
    s.job = j ∧ Dynamic.compile d j.expected j.term j.fuel = .ok ⟨s.code,s.depth⟩ := by
  unfold restore at h
  by_cases eq : s.job = j
  · refine ⟨eq,?_⟩
    cases b : build d j with
    | error => simp [guard,eq,b] at h
    | ok code =>
      by_cases valid : code.block.code = s.code ∧ code.block.depth = s.depth
      · rw [← valid.1,← valid.2]
        exact code.full
      · simp [guard,eq,b,valid] at h; contradiction
  · simp [guard,eq] at h; contradiction

#print axioms buildEq
#print axioms exactBuild
#print axioms restored

-- Linking is a receiver decision. Invoke it on the current request before
-- looking in the cache. The theorem is independent of the receiver's error type.
def afterLink {d : Env} {ε α : Type} (check : Unit → Except ε α)
    (old : List (Row d)) (e : Env) (jobs : List Job) : Except ε (List (Row e)) := do
  discard (check ())
  return update e old jobs

theorem afterLinkEq {d : Env} {ε α : Type} (check : Unit → Except ε α)
    (old : List (Row d)) (e : Env) (jobs : List Job) :
    (afterLink check old e jobs).map (List.map Row.outcome) =
      (check ()).map (fun _ => clean e jobs) := by
  unfold afterLink
  cases h : check () with
  | error => rfl
  | ok => exact congrArg Except.ok (exactBuild e old jobs)

#print axioms afterLinkEq
end Yuta.ProjectChecking.Incremental

namespace Yuta.ProjectChecking.Incremental.Tests
open Yuta.Term Yuta.Metatheory

private def bit := Expr.fam "Bit" []
private def value (i : Nat) := Expr.intro "Bit" i []
private def entry (name : String) (t : Expr) : Entry :=
  ⟨name,⟨.reuse,bit⟩,.definition t⟩

private def table (i : Nat) : E Env := do
  let d ← declareData {} "Bit" ⟨[],[⟨[],[]⟩,⟨[],[]⟩]⟩
  let d ← d.extend (entry "helper" (value i))
  let d ← d.extend (entry "client" (.global "helper"))
  d.extend (entry "other" (value 0))

private def client : Job := ⟨"a",bit,.global "client",16,"owner",7,[value 0],[(0,3)]⟩
private def other : Job := {client with name := "b", term := .global "other"}
private def observer : Job := {other with name := "c", laws := [.global "client"]}

private def hits {d} (rs : List (Row d)) := rs.map (·.reused)

private def check : E Unit := do
  let d ← table 0
  let e ← table 1
  let js := [client,other,observer]
  let cold := update d ([] : List (Row d)) js
  let warm := update d cold js
  let changed := update e warm js
  unless hits cold == [false,false,false] && hits warm == [true,true,true] &&
      hits changed == [false,true,false] do throw "wrong dependency tracking"
  let some x := changed.head? | throw "missing edited row"
  let .ok code := x.result | throw "unexpected edit failure"
  unless (← Dynamic.execute code.block 16) == .node "Bit" 1 [] do throw "old result"
  unless hits (update e changed js) == [true,true,true] do throw "cache not refreshed"
  unless hits (update d warm [other,client]) == [false,false] do throw "wrong name/order"
  unless hits (update d warm [client,other]) == [true,true] do throw "wrong deletion"
  for edit in [{client with provider := "alternative"}, {client with revision := 8},
      {client with allocation := [(1,3)]}, {client with laws := [value 1]},
      {client with term := value 0}, {client with fuel := 0}, {client with expected := .univ 0}] do
    unless hits (update d warm [edit,other]) == [false,true] do throw "stale request"
  let failed := refresh d warm.head? {client with fuel := 0}
  let .error "compilation budget" := failed.result | throw "diagnostic lost"
  let failed := refresh d warm.head? {client with expected := .univ 0}
  if failed.result.isOk then throw "stale type"
  let saved : Saved := ⟨x.job,code.block.code,code.block.depth⟩
  unless (restore e x.job saved).isSome do throw "rejected valid input"
  if (restore e x.job {saved with depth := saved.depth + 1}).isSome ||
      (restore e x.job {saved with code := .absent}).isSome ||
      (restore e other saved).isSome || (restore d x.job saved).isSome then
    throw "accepted corrupt or stale saved block"

#eval check
#guard check.isOk
end Yuta.ProjectChecking.Incremental.Tests
