import Tests.SourceMeaning
import Yuta.Surface.Reread

namespace Right.Shift11
open Surface Surface.Reread UK2

def pre := "Library M {
  data N { Z; S; }
  data At(index f: N -> N -> N) { Here(index g: N -> N -> N, N): At(g); }
  fn ident(x: N): N { x }
  fn generic(x: N -> N): N -> N -> N {
    fn(y,w) { match x(y) { Z => Z; S => S; } }
  }
  fn special(): N -> N -> N {
    fn(y) { match y { Z => fn(w) { Z }; S => fn(w) { S }; } }
  }
  fn left(): At(generic(ident)) { Here(generic(ident), Z) }
  fn right(): At(special()) { Here(special(), S) }
"

def program (e : String) := pre ++ "
  fn test(): N { " ++ e ++ " }
  fn observe(): N { test() }
}"

def indexOf (w : World) (key : String) : IO Expr := do
  let some (ent : FnEntry) := w.fns.lookup key | throw (IO.userError "missing")
  let .done f := ent.state | throw (IO.userError "pending")
  let .fam "M.At" [x] ← IO.ofExcept (compute (expand w.defs f.ty))
    | throw (IO.userError "expected At")
  return x

def test (x : String) := program ("let Here(f,a) = left(); let Here(g,b) = right(); " ++ x)

def run : IO Unit := do
  let src ← IO.ofExcept (parse "Shift11" (test "a"))
  let alt ← IO.ofExcept (parse "Shift11" (test "b"))
  for (ms,other,expected) in [(src,alt,"Z"),(alt,src,"S")] do
    let b ← IO.ofExcept (Surface.build ms)
    IO.ofExcept (everything ms b)
    let w := {b.world with defs := running b.world}
    let l ← indexOf w "M.left"
    let r ← indexOf w "M.right"
    let .lam _ _ _ (.lam _ _ _ (.elim ..)) := l | throw (IO.userError "generic shape")
    let .lam _ _ _ (.elim ..) := r | throw (IO.userError "special shape")
    let v : View := {w,all := ms,mods := ["M"]}
    let .ok (true,c) := agree deep l r v {env := w.env} | throw (IO.userError "index clash")
    unless c.facts == [(l,r)] do throw (IO.userError "expected an equation")
    let kernel ← IO.ofExcept (Surface.run b.world "M.observe" [])
    let source := (Meaning.evalAt ms 400 "M" [] (.name {} "observe" [])).bind Tests.SourceMeaning.text
    let swapped := (everything other b).isOk
    IO.println s!"Shift11: source={source}, kernel={kernel}, swapped={swapped}, facts={c.facts.length}"
    unless kernel == expected && source == some expected && !swapped do throw (IO.userError "mismatch")
  let cast ← IO.ofExcept (parse "Shift11" (pre ++ "
    fn move(a: At(generic(ident))): At(special()) { a }
  }"))
  if let .error msg := Surface.build cast then IO.println msg else throw (IO.userError "unexpected cast")
  let waiting := pre ++ "
    fn guard(index f: N -> N -> N): (f == special()) -> N { fn(p) { Z } }
    fn test(): N {
      let guarded = guard(fn(y,w) { match y { Z => Z; S => S; } });
      Z
    }
    fn observe(): N { test() }
  }"
  let ws ← IO.ofExcept (parse "Shift11" waiting)
  let q ← IO.ofExcept (Surface.build ws)
  IO.ofExcept (everything ws q)
  let w := {q.world with defs := running q.world}
  let some (_,d) := Meaning.body ws "M" "test" | throw (IO.userError "missing test")
  let some (.bind _ _ _ none call _) := d.body | throw (IO.userError "expected let")
  let v : View := {w,all := ws,mods := ["M"]}
  let .ok ((_,a),c) := Reread.term (deep-2) call none v {env := w.env}
    | throw (IO.userError "guard failed")
  IO.println s!"waiting domain {w.print [] a}, slots={c.waiting.length}"
  let .pi _ _ (.fam _ ix) _ := a | throw (IO.userError "expected equality domain")
  unless c.waiting.map (·.name) == [waitName 0] && ix.any (anyGlobal (· == waitName 0)) do
    throw (IO.userError "missing slot in domain")
  let changed ← IO.ofExcept (parse "Shift11" (waiting.replace ";\n      Z" ";\n      S"))
  let actual ← IO.ofExcept (Surface.run q.world "M.observe" [])
  let swapped := (everything changed q).isOk
  IO.println s!"guarded kernel={actual}, swapped={swapped}"
  unless !swapped && actual == "Z" do throw (IO.userError "changed guard")
  for (i,form) in [(0,waiting),(1,waiting.replace "fn(y,w) { match y { Z => Z; S => S; } }"
      "fn(y) { match y { Z => fn(w) { Z }; S => fn(w) { S }; } }")] do
    let use ← IO.ofExcept (parse "Shift11" (form.replace ";\n      Z" ";\n      guarded(refl)"))
    let meaning := (Meaning.evalAt use 400 "M" [] (.name {} "observe" [])).bind Tests.SourceMeaning.text
    match Surface.build use with
    | .error e =>
      unless i == 0 && e.contains "the two sides differ" do throw (IO.userError e)
      IO.println s!"guarded(refl) build: {e}"
    | .ok kernel =>
      let result ← IO.ofExcept (Surface.run kernel.world "M.observe" [])
      IO.println s!"guarded(refl) built, kernel={result}, source={meaning}, own={(everything use kernel).isOk}"
      let .error e := everything use kernel | throw (IO.userError "unexpected acceptance")
      unless i == 1 && result == "Z" && meaning == some "Z" && e.contains "refl between different values" do
        throw (IO.userError e)
      IO.println e
  let eqs := pre ++ "
    fn badDomain(p: generic(ident) == special()): N { Z }
    fn goodDomain(p: special() == special()): N { S }
    fn test(): N { goodDomain(refl) }
    fn observe(): N { test() }
  }"
  let base ← IO.ofExcept (parse "Shift11" eqs)
  let b ← IO.ofExcept (Surface.build base)
  IO.ofExcept (everything base b)
  let wrong ← IO.ofExcept (parse "Shift11" (eqs.replace "goodDomain(refl)" "badDomain(refl)"))
  IO.println s!"equality: swapped={(everything wrong b).isOk}"
  unless !(everything wrong b).isOk do throw (IO.userError "unexpected equality comparison")
  if let .error msg := Surface.build wrong then IO.println msg else throw (IO.userError "unexpected refl")

#eval run
end Right.Shift11
