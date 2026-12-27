import Yuta.Surface.Certificate

/-! The reader must handle all instances and branch copies, even when
the usable candidate comes last. The input world stays unchanged. -/
namespace Tests.LambdaHints
open Surface UK2

def wildcard := "Library M {
  data N { Z; S; T; }
  data B { F; Y; }
  data Box[A](i: N) { Pack(index j: N, A): Box[A](j); }
  fn f[A](a: A, i: N): N -> N -> Box[A](i) {
    match i {
      Z => fn(x,y) { Pack(Z,a) };
      _ => fn(x) { match x {
        Z => fn(y) { match y { Z => Pack(i,a); _ => Pack(i,a); } };
        _ => fn(y) { Pack(i,a) };
      } };
    }
  }
  fn p(): Box[N](S) { f[N](T,S)(Z)(Z) }
  fn q(): Box[B](T) { f[B](F,T)(S)(Z) }
}"


def check : IO Unit := do
  let ms ← IO.ofExcept (parse "wildcard" wildcard)
  let b ← IO.ofExcept (build ms)
  let tables := Reread.Tables.ofBuilt b
  let accepted := fun hs => (Reread.everythingWith {tables with linked := hs} ms b).isOk
  let hs := tables.linked
  unless accepted hs && accepted hs.reverse do throw (IO.userError "valid alternatives rejected")
  if accepted [] then throw (IO.userError "missing hints accepted")
  for key in ["M.f[M.N]", "M.f[M.B]"] do
    let other := hs.filter (·.owner != key)
    let own := hs.filter (·.owner == key)
    if own.isEmpty || accepted other then throw (IO.userError s!"missing instance {key}")
    let less := own.foldr (fun h (xs : List LambdaHint) =>
      if xs.any (fun k => h.pos == k.pos) then xs else h :: xs) []
    if accepted (other ++ less) then throw (IO.userError s!"lost branch for {key}")
  let bad := hs.map fun h => {h with term := .var (h.slots.length + 1)}
  if accepted bad then throw (IO.userError "open candidates accepted")
  unless accepted (bad ++ hs) do throw (IO.userError "failed candidates changed later checks")

  let ex ← IO.ofExcept (parse "swap" "Library M {
    data N { Z; S; }
    fn f(): N -> N { fn(x) { match x { Z => S; S => Z; } } }
  }")
  let built ← IO.ofExcept (build ex)
  let h := Reread.Tables.ofBuilt built
  let swapped := h.linked.map fun k => {k with term := .lam .many reuse (.fam "M.N" []) (.var 0)}
  IO.ofExcept (Reread.everythingWith h ex built)
  if (Reread.everythingWith {h with linked := swapped} ex built).isOk then
    throw (IO.userError "a typed identity was accepted as a flip")
  IO.ofExcept (Reread.everythingWith {h with linked := swapped ++ h.linked} ex built)

  let full ← IO.ofExcept (built.world.written ex)
  let ps := Reread.wholeOf full built.world
  let srcs := Reread.Placing.sources full ps
  let certified := fun hints =>
    (Reread.certifyWith (fun _ => hints) built.world.env.kernel ps srcs).isSome
  unless certified h.linked && certified (swapped ++ h.linked) do
    throw (IO.userError "valid candidate failed certificate")
  if certified [] || certified swapped then throw (IO.userError "unchecked certificate")

#eval check
end Tests.LambdaHints
