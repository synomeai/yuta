import K10
import K10.Zero.Check

namespace Yuta.K10.Compare

-- Preserve every annotation. Only the explicitly marked experiment uses index.
def lift : {n : Nat} → K7.Term n → Z.Term n
  | _,.univ i => .univ i
  | _,.var i => .var i
  | _,.lam c m a t => .lam c (.pass m) (lift a) (lift t)
  | _,.pi c m a t => .pi c (.pass m) (lift a) (lift t)
  | _,.sigma a b x y => .sigma (.pass a) (.pass b) (lift x) (lift y)
  | _,.pack s x y => .pack (lift s) (lift x) (lift y)
  | _,.app f x => .app (lift f) (lift x)
  | _,.split x a b => .split (lift x) (lift a) (lift b)

deriving instance BEq for K7.Code

def nodes : K7.Code → Nat
  | .var _ => 1
  | .lam b => 1 + nodes b
  | .app a b | .split a b => 1 + nodes a + nodes b
  | .pack x y => 1 + (match x with | none => 0 | some a => nodes a)
                    + (match y with | none => 0 | some b => nodes b)

abbrev Batch := List (String × K7.Term 0)

-- Inspect the actual source body, reference and witness. Keep proof terms
-- internal to the experiment, including when a projection exists.
def extract (s : String) : Except String Batch := do
  let d := (← verify s).decl
  let (a,t) ← lowerClosed d d.args d.body
  let body := [(d.impl,t)]
  let some law := d.law | return body
  let (_,y) ← lowerClosed d law.args law.rhs
  let some (ty,_) := Z.check (lift (reflexivity a t)) | throw "witness rejected"
  unless Z.norm ty == Z.norm (lift (equality a t y)) do throw "law mismatch"
  return body ++ [("reference",y),("proof",reflexivity a t)]

def inspect (ds : Batch) (zs : Z.Defs) (sameType := true) : Except String (Nat × Nat) := do
  unless ds.map Prod.fst == zs.map Prod.fst do throw "declarations differ"
  let mut emitted := 0
  let mut size := 0
  for (name,t) in ds, (_,u) in zs do
    let some (a,p) := K7.check 64 .nil t | throw s!"{name}: K7"
    let some (b,q) := Z.check u | throw s!"{name}: Zero"
    if sameType && (lift a != b || lift t != u) then throw s!"{name}: type or term"
    let code := K7.emit (K7.layout .nil) p
    unless code == K7.emit (K7.layout .nil) q do throw s!"{name}: projection"
    if let some c := code then
      emitted := emitted + 1
      size := size + nodes c
  return (emitted,size)

def translated (ds : Batch) : Z.Defs := ds.map fun (x,t) => (x,lift t)

-- Nested calls under a dependent binder. Each link is the same linear id.
def chain (depth : Nat) : K7.Term 0 :=
  let f : K7.Term 2 := .lam .once .linear (.var 1) (.var 0)
  let body := (List.range depth).foldl (fun t _ => K7.Term.app f t) (.var 0)
  .lam .many .ghostReuse (.univ 0) (.lam .once .linear (.var 0) body)
end Yuta.K10.Compare

namespace Yuta.K10.Compare

-- One public operation per level. Both calls are necessary. Keep each
-- imported implementation opaque in the alternative, parameterized case.
def level (i : Nat) : String :=
  let body := if i == 0 then "x" else s!"f{i-1}(A,f{i-1}(A,x))"
  "Impl { fn f" ++ toString i ++ " : pi many ghost A:U0. pi many linear x:A. A = " ++
  "lam many ghost A:U0. lam many linear x:A. " ++ body ++ "; }\n"

def repeated (depth : Nat) := String.join ((List.range (depth+1)).map level)

def parameterized := "Impl { fn twice : pi many ghost A:U0.
  pi once reuse f:pi many linear u:A. A. pi many linear x:A. A =
  lam many ghost A:U0. lam once reuse f:pi many linear u:A. A.
  lam many linear x:A. f(f(x)); }"

def factored (depth : Nat) := parameterized ++ level 0 ++
  String.join ((List.range depth).map fun i =>
    "Impl { fn f" ++ toString (i+1) ++ " : pi many ghost A:U0. pi many linear x:A. A = " ++
    "lam many ghost A:U0. twice(A,f" ++ toString i ++ "(A)); }\n")

def smoke (ds : Batch) (depth : Nat) (input : Nat) : Bool := Id.run do
  let some t := ds.lookup s!"f{depth}" | return false
  let some c := K7.compile 64 .nil t | return false
  let some (.atom result) := K7.run 256 [.atom input] (.app c (.var 0)) | return false
  return result == input

end Yuta.K10.Compare
