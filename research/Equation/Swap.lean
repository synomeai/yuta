import Yuta.Surface.Reread

/-! Replace one expanded body, preserving the source, type, environment and all
other declarations. Compute the two closed applications in UK2 independently. -/
open Surface UK2 UK2.Expr
namespace Swap

def readSource (s : String) := IO.ofExcept (parse "swap" ("Library M { data N { Z; S(N); } " ++ s ++ " }"))

def load (s : String) : IO (List Module × Built) := do
  let ms ← readSource s
  let b ← IO.ofExcept (build ms)
  IO.ofExcept (Reread.everything ms b)
  return (ms,b)

def term (b : Built) : IO Expr := do
  let some t := b.world.defs.lookup "M.test" | throw (IO.userError "missing test")
  return t

def replaceBody (b : Built) (t : Expr) : Built :=
  {b with world := {b.world with defs := b.world.defs.map fun (k,u) => (k,if k == "M.test" then t else u)}}

def result (b : Built) (args : List String) : IO Expr := do
  let w := b.world
  let some (e : FnEntry) := w.fns.lookup "M.test" | throw (IO.userError "entry")
  let .done f := e.state | throw (IO.userError "type")
  let t ← term b
  let ((xs,out),_) ← IO.ofExcept (w.step do
    args.foldlM (fun (xs,ty) src => do
      let .pi _ _ a body ← normal ty | throw (.said "arity")
      let x ← full (← check {mods := e.scope} (← parseTerm src) a)
      return (xs ++ [x],subst [x] body)) (([] : List Expr),f.ty))
  let call := apps t xs
  unless w.env.kernel.accepts call out do throw (IO.userError "ill-typed call")
  IO.ofExcept (compute call)

def trial (label sig l r : String) (args : List String) (diff := true) : IO Unit := do
  let (ms,b) ← load (sig ++ " { " ++ l ++ " }")
  let (_,donor) ← load (sig ++ " { " ++ r ++ " }")
  let alt := replaceBody b (← term donor)
  let x ← result b args
  let y ← result alt args
  let verdict := Reread.everything ms alt
  IO.println s!"{label}: {b.world.print [] x} / {b.world.print [] y}, changed term={(← term b) != (← term donor)}, accepted={verdict.isOk}"
  unless (x != y) == diff && (!diff || !verdict.isOk) do throw (IO.userError label)

def hints : IO Unit := do
  let fn := fun x => "fn test(a:N,b:N,c:N): (a == b) -> N { fn(e) { match e { refl => " ++ x ++ "; } } }"
  let (ms,b) ← load (fn "a")
  let (_,other) ← load (fn "c")
  let alt := replaceBody b (← term other)
  let args := ["Z","Z","S(Z)","refl"]
  let x ← result b args
  let y ← result alt args
  unless x != y do throw (IO.userError "bad hint witness")
  IO.println s!"hint witness: {b.world.print [] x} / {b.world.print [] y}"
  let [h] := b.world.hints | throw (IO.userError "expected one hint")
  let [u] := other.world.hints | throw (IO.userError "expected one alternative")
  let test := fun (name : String) (hs : Reread.Hints) (expected : Bool) => do
    let tables := {Reread.Tables.ofBuilt b with linked := hs}
    let original := Reread.everythingWith tables ms b
    let changed := Reread.everythingWith tables ms alt
    IO.println s!"hint {name}: original={original.isOk}, swapped={changed.isOk}"
    unless original.isOk == expected && !changed.isOk do throw (IO.userError name)
  let wrong := {h with term := u.term, slots := u.slots}
  test "original" [h] true
  test "none" [] false
  test "owner" [{h with owner := "M.g"}] false
  let .pi m mode (.fam k [a,b]) out := h.type | throw (IO.userError "expected equation domain")
  test "reversed equation" [{h with type := .pi m mode (.fam k [b,a]) out}] false
  test "reversed captures" [{h with slots := h.slots.reverse}] false
  test "depth" [{h with term := .var (h.slots.length+1)}] false
  test "wrong body" [wrong] false
  test "retry" [wrong,h] true

def wrap (es : List String) (t : String) :=
  es.foldr (fun e s => "match " ++ e ++ " { refl => " ++ s ++ "; }") t

def impossible : IO Unit := do
  let sig := "fn test(a:N,e:a == Z):N "
  let (ms,b) ← load (sig ++ "{ match a { S(k) => match e { }; Z => Z; } }")
  -- A reachable empty match cannot be built. Give its parsed source the
  -- checked body for Z and ask the reader directly.
  for bad in ["match e { }","match a { S(k) => match e { }; }",
              "match a { S(k) => match e { }; Z => match e { }; }"] do
    let parsed ← readSource (sig ++ "{ " ++ bad ++ " }")
    if (Reread.compare parsed b.world).isOk then throw (IO.userError bad)
  IO.ofExcept (Reread.compare ms b.world)
  IO.println "reachable empty: 3 rejected"
  for (name,ty,es) in [
      ("self","a:N,e:a == S(a)",["e"]),
      ("cycle","a:N,b:N,e:a == S(b),h:b == S(a)",["e","h"]),
      ("reverse","a:N,b:N,e:a == S(b),h:b == S(a)",["h","e"])] do
    let make := fun x => "fn test(" ++ ty ++ "): N { " ++ wrap es x ++ " }"
    let (src,orig) ← load (make "Z")
    let (_,alt) ← load (make "S(Z)")
    let res := Reread.everything src (replaceBody orig (← term alt))
    IO.println s!"no closed input {name}, changed body accepted={res.isOk}"

-- The surface has no universe expression. Exercise the row machinery at
-- Type directly, separately from the closed, kernel-checked trials.
def typeEquality : IO Unit := do
  let (ms,b) ← load "data B { T; F; } fn on(): B { T } fn test(): N { Z }"
  let ((k,_),w) ← IO.ofExcept (b.world.step (eqFamily (.univ 0)))
  let n := Expr.fam "M.N" []
  let a := Expr.fam "M.B" []
  let ty := Expr.fam k [a,a]
  let pr := Expr.intro k 0 [a]
  let ok := w.env.kernel.accepts pr ty
  let body ← IO.ofExcept (parseTerm "match e { refl => Z; }")
  let v : Reread.View := {w, all := ms, mods := ["M"], vars := [("e",.global "$0",ty)]}
  let c : Reread.Case := {env := w.env, next := 1}
  let test := fun (t : Expr) => (Reread.everywhere 256 (Reread.sameBody [] {} "test" body n t) v c).isOk
  let z := Expr.intro "M.N" 0 []
  let sz := Expr.intro "M.N" 1 [z]
  unless test z && !test sz do throw (IO.userError "universe comparison")
  IO.println s!"synthetic B == B: kernel accepts refl={ok}, Z accepted, S(Z) refused"

def run : IO Unit := do
  let eq := wrap ["e"]
  let ab := "fn test(a:N,b:N,e:S(a) == S(b)):N"
  trial "sides" ab (eq "a") (eq "b") ["Z","Z","refl"] false
  for x in ["a","b"] do
    trial s!"raw {x}" ab (eq "a") x ["S(Z)","S(Z)","refl"] false
  trial "other value" ab (eq "a") (eq "S(b)") ["Z","Z","refl"]
  trial "one arm" ab (eq "match a { Z => Z; S(k) => S(k); }")
    (eq "match a { Z => Z; S(k) => k; }") ["S(Z)","S(Z)","refl"]
  let rew := "fn test(a:N,b:N,p:Z==Z,e:a==b): (N,a==b)"
  trial "direction" rew (wrap ["p"] "rewrite e; (Z,refl)") (wrap ["p"] "rewrite <- e; (Z,refl)")
    ["Z","Z","refl","refl"] false
  trial "direction and value" rew (wrap ["p"] "rewrite e; (Z,refl)") (wrap ["p"] "rewrite <- e; (S(Z),refl)")
    ["Z","Z","refl","refl"]
  for es in [["e","h"],["h","e"]] do
    trial s!"two {es}" "fn test(a:N,b:N,c:N,e:a==b,h:a==c):N" (wrap es "a") (wrap es "S(c)")
      ["Z","Z","Z","refl","refl"]
    trial s!"calls {es}" "fn id(x:N):N { x } fn test(g:N->N,f:N->N,a:N,b:N,e:a==f(b),h:b==g(a)):N"
      (wrap es "a") (wrap es.reverse "S(b)") ["id","id","Z","Z","refl","refl"]
    trial s!"same key {es}" "fn id(x:N):N { x } fn test(f:N->N,a:N,b:N,u:N,v:N,e:f(a)==S(u),h:f(b)==S(v),p:a==b):N"
      (wrap (es ++ ["p"]) "u") (wrap (es ++ ["p"]) "S(v)")
      ["id","S(Z)","S(Z)","Z","Z","refl","refl","refl"]
  for es in [["e","h","i"],["e","i","h"],["h","i","e"],["h","e","i"],["i","e","h"],["i","h","e"]] do
    trial s!"ring {es}" "fn test(a:N,b:N,c:N,e:a==b,h:b==c,i:c==a):N" (wrap es "a") (wrap es "S(c)")
      ["Z","Z","Z","refl","refl","refl"]
  trial "clash then live" "fn test(a:N,e:a==Z):N" "match a { S(k) => match e { }; Z => Z; }"
    "match a { S(k) => match e { }; Z => S(Z); }" ["Z","refl"]
  trial "only dead arm" "fn test(a:N,e:a==Z):N" "match a { S(k) => match e { }; Z => Z; }"
    "match a { S(k) => S(Z); Z => Z; }" ["Z","refl"] false
  trial "index" "data W(e:Z==Z) { Mk(index h:Z==Z): W(h); } fn test(e:Z==Z,w:W(e)):N"
    "match w { Mk(h) => match e { refl => Z; }; }" "match w { Mk(h) => match e { refl => S(Z); }; }" ["refl","Mk(refl)"]
  trial "indexed carrier" "data W(e:Z==Z) { Mk(index h:Z==Z): W(h); } fn test(e:Z==Z,w:W(e),u:W(e),p:w==u):N"
    (wrap ["p","e"] "Z") (wrap ["p","e"] "S(Z)") ["refl","Mk(refl)","Mk(refl)","refl"]
  trial "proof equality" "fn test(e:Z==Z,h:Z==Z,p:e==h):N" (wrap ["p","e"] "Z") (wrap ["p","e"] "S(Z)")
    ["refl","refl","refl"]
  trial "function" "fn id(x:N):N { x } fn test(f:N -> N,g:N -> N,e:f==g):N"
    (eq "f(Z)") (eq "S(g(Z))") ["id","id","refl"]
  trial "resource" "type R { C(N); } fn test(x:R,y:R,e:x==y): (R,(R,N))"
    (eq "(x,(y,Z))") (eq "(x,(y,S(Z)))") ["C(Z)","C(Z)","refl"]
  for s in ["fn test[A,B](e:A == B):N","fn test(e:N == N):N","fn test(e:(Z == Z) == (Z == Z)):N"] do
    let ms ← readSource (s ++ " { match e { refl => Z; } }")
    let .error m := build ms | throw (IO.userError "unexpected universe")
    IO.println s!"{s}: {m}"
  typeEquality
  impossible
  hints
end Swap
def main := Swap.run
