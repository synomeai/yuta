import Yuta.Surface.Reread

/-! Differential check. All the hypotheses have a common closed witness:
a = b = Z, c = S(Z), f = flip. Never use the reader to select a program. -/
open Surface

namespace Orders

def permutations : List Nat → List (List Nat)
  | [] => [[]]
  | i::is => (permutations is).flatMap fun p =>
    (List.range (p.length+1)).map fun j => p.take j ++ [i] ++ p.drop j

def pick (n : Nat) : StateM Nat Nat := do
  let k := (1664525 * (← get) + 1013904223) % 4294967296
  set k
  return (k / 256) % n

def term : Nat → Nat → StateM Nat String
  | 0,v => do
    if v == 1 then return "c"
    return #["a","b","Z"][← pick 3]!
  | n+1,v => do
    match ← pick 4 with
    | 0 => term 0 v
    | 1 => if v == 1 then return "S(" ++ (← term n 0) ++ ")" else term 0 v
    | _ => return "f(" ++ (← term n (1-v)) ++ ")"

def sample (n : Nat) : StateM Nat (List String × String) := do
  let mut es := []
  for _ in [:n] do
    let v ← pick 2
    let x ← term 3 v
    let y ← term 3 v
    es := (x ++ " == " ++ y)::es
  let body ← term 3 (← pick 2)
  return (es,body)

-- g is xor on the two witness values, so both inputs matter.
def binary (v : Nat) : StateM Nat String := do
  let bit ← pick 2
  return "g(" ++ (← term 2 bit) ++ "," ++ (← term 2 ((v+bit)%2)) ++ ")"

def wider : StateM Nat (List String × String) := do
  let x ← binary 0
  let y ← binary 1
  let z ← term 2 0
  let body ← binary (← pick 2)
  return (["c == S(a)", "a == f(c)", "S(g(a,f(c))) == c", x ++ " == " ++ z, y ++ " == c"],body)

def source (es : List String) (body : String) (order : List Nat) (wide : Bool) : String :=
  let args := String.join (es.zipIdx.map fun (e,i) => s!",e{i}:" ++ e)
  let t := order.foldr (fun i b => s!"match e{i}" ++ " { refl => " ++ b ++ "; }") body
  let ty := if wide then ",g:(N,N) -> N" else ""
  let extra := if wide then "fn xor(x:N,y:N):N { match x { Z => y; S(k) => flip(y); } }" else ""
  let value := if wide then ",xor" else ""
  "Library M { data N { Z; S(N); } fn test(f:N -> N,a:N,b:N,c:N" ++ ty ++ args ++ "):N { " ++ t ++
  " } fn flip(x:N):N { match x { Z => S(Z); S(y) => Z; } }" ++ extra ++ " fn run():N { test(flip,Z,Z,S(Z)" ++ value ++
  String.join (es.map fun _ => ",refl") ++ ") } }"

def check (count seed : Nat) (branch : Bool) : IO Unit := do
  let mut state := seed
  let mut missed := 0
  let mut rejected := 0
  for n in [2:6] do
    let mut total := 0
    let mut ok := 0
    let mut read := 0
    let orders := permutations (List.range n)
    unless orders.length == #[1,1,2,6,24,120][n]! && orders.eraseDups == orders do throw (IO.userError "orders")
    for i in [:(if n == 5 then 1 else count+3)] do
      let (trial,next) := (if n == 5 then wider else sample n).run state
      state := next
      let (es,body) := if n == 5 then trial else match i with
        | 0 => (["f(a) == S(f(f(Z)))","a == Z"] ++ trial.1.drop 2,"f(a)")
        | 1 => (["a == f(c)","c == f(a)"] ++ trial.1.drop 2,"c")
        | 2 => (["f(a) == S(b)","f(b) == c","a == b","b == Z"] |>.take n,"f(b)")
        | _ => trial
      let body := if branch then "match " ++ body ++ " { Z => c; S(t) => t; }" else body
      for p in orders do
        total := total+1
        let src := source es body p (n == 5)
        let ms ← IO.ofExcept (parse "orders" src)
        match Surface.build ms with
        | .error e =>
          if rejected < 3 then IO.println s!"before reread: {e}\n{src}"
          rejected := rejected+1
        | .ok b =>
          unless b.owed.isEmpty do throw (IO.userError "hole")
          let ans ← IO.ofExcept (b.world.run "M.run" [])
          ok := ok+1
          match Reread.everything ms b with
          | .ok _ => read := read+1
          | .error msg =>
            if missed < 20 then IO.println s!"mismatch kernel={ans} {msg}\n{src}"
            missed := missed+1
    IO.println s!"n={n} total={total} build+run={ok} reread={read}"
  unless missed == 0 && rejected == 0 do
    throw (IO.userError s!"{missed} mismatches, {rejected} not built")

end Orders

def main (args : List String) : IO Unit :=
  Orders.check ((args[0]?.bind String.toNat?).getD 20) ((args[1]?.bind String.toNat?).getD 12345)
    (args[2]? == some "branch")
