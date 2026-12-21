import K10.Buffer
import K10.Parser
import research.K70Borrow

namespace Yuta.K10.Buffer
open Std.Internal.Parsec Std.Internal.Parsec.String
open Research.K70 Research.K70.Rights

structure Client where
  n : Nat
  i : Fin n
  j : Fin n

private def number := digits <* ws

private def single (x : String) : Parser Unit := do
  unless (← argsOf name) == [x] do fail "wrong or stale owner"

private def access (x : String) (n : Nat) : Parser (Fin n) := do
  kw "read"; sym "("
  unless (← name) == x do fail "expected current reader"
  sym ","; let i ← number; sym ")"; sym ";"
  if h : i < n then return ⟨i,h⟩ else fail "index out of bounds"

-- The same two slots are used by the erasure check and by the host protocol.
def validReturn (firstLeft secondLeft : Bool) :=
  let slot := fun l => if l then K7.Term.var (n := 5) 1 else .var 0
  let term : K7.Term 3 := .split (.var 0) (K7.wk (K7.wk Borrow.sides))
    (.pack (K7.wk (K7.wk (K7.wk Borrow.sides))) (slot firstLeft) (slot secondLeft))
  (K7.compile 16 Borrow.receipts term).isSome

theorem exactSlots (l r : Bool) : validReturn l r = true ↔ l = true ∧ r = false := by
  cases l <;> cases r <;> decide

private def resolve (l r x : String) : Parser Bool := do
  if x == l then return true
  if x == r then return false
  fail "unknown loan"

def parse : Parser Client := do
  ws; kw "Impl"; let _ ← name; sym "{"
  kw "fn"; kw "sample"; sym "("; sym ")"; sym "{"
  kw "acquire"; sym "("; let n ← number; sym ")"; kw "as"; let o ← name; sym ";"
  kw "borrow"; single o; kw "as"
  let [l,r] ← argsOf name | fail "two readers required"
  unless [o,l,r].eraseDups.length == 3 do fail "aliased binding"
  sym ";"
  let i ← access l n
  let j ← access r n
  kw "return"
  let [a,b] ← argsOf name | fail "both readers required"
  unless validReturn (← resolve l r a) (← resolve l r b) do fail "invalid linear return"
  kw "as"; let t ← name; sym ";"
  if [o,l,r].contains t then fail "fresh owner required"
  kw "release"; single t; sym ";"; sym "}"; sym "}"; eof
  return ⟨n,i,j⟩

def select (names : List String) : Except String Reader := do
  let choices ← names.eraseDups.mapM fun s => match s with
    | "indexed" => pure indexed
    | "sequential" => pure sequential
    | _ => throw "unknown reader"
  match choices with
  | [x] => return x
  | [] => throw "missing reader"
  | _ => throw "ambiguous readers"

def supply (n : Nat) (xs : List Nat) : Except String (Vector Nat n) :=
  if h : xs.length = n then .ok ⟨xs.toArray,by simpa using h⟩
  else .error "length mismatch"

theorem supplied {n : Nat} {xs : List Nat} {v : Vector Nat n}
    (ok : supply n xs = .ok v) : xs.length = n ∧ v.toArray.toList = xs := by
  unfold supply at ok
  split at ok
  · cases ok
    simp [*]
  · contradiction

def initial : Key := ⟨3,42,5,0⟩

def demo (src : String) (args : List String) : Except String String := do
  let c ← parse.run src
  let cmd :: rest := args | throw "missing command"
  let names := rest.takeWhile (· != "--")
  let provider ← select names
  match cmd, rest.drop names.length with
  | "check",[] => return s!"length={c.n} pending=buffer"
  | "run","--" :: data =>
    let xs ← data.mapM fun x => match x.toNat? with
      | some k => pure k
      | none => throw "expected natural"
    let v ← supply c.n xs
    let some ((x,y),.vacant k) := execute provider v c.i c.j (.vacant initial)
      | throw "loan protocol failed"
    return s!"read={x},{y} released={k.address} next-generation={k.generation}"
  | _,_ => throw "expected check FILE READER or run FILE READER -- VALUES"

end Yuta.K10.Buffer
