import Yuta.Surface.Compile

open Surface Surface.Wasm Surface.Wasm.Rows
namespace Tests.RowsCheck

def source := "Library Mix {
 data Bit { 0; 1; }
 data Byte { B(Bit,Bit,Bit,Bit,Bit,Bit,Bit,Bit) = 0; }
 data Bytes { End; More(Byte, Bytes); }
 type R { Stop; Then(Byte, R); }
 fn drop(a: Bytes): Bytes { match a { End => End; More(x,r) => drop(r); } }
 fn eat(a: R): R { match a { Stop => Stop; Then(x,r) => eat(r); } }
 fn find(a: Bytes): Bytes { match a { End => End; More(x,r) => match x { 1 => a; _ => find(r); }; } }
 fn copy(a: Bytes): Bytes { match a { End => End; More(x,r) => More(x,copy(r)); } }
 fn both(a: Bytes, b: Bytes): Bytes {
   match a { End => b;
     More(x,r) => both(r,b); }
 }
}"

def rows (id : Nat) : Nat → List (List Word)
  | 0 => [[.num 0,.num 0],[.byte ⟨id,⟨#[1,0]⟩⟩ 0,.byte ⟨id,⟨#[1,0]⟩⟩ 2],
      [.byte ⟨id,⟨#[0,1]⟩⟩ 1,.byte ⟨id,⟨#[0,1]⟩⟩ 2],[.byte ⟨id,⟨#[0]⟩⟩ 1,.byte ⟨id,⟨#[0]⟩⟩ 1]]
  | n+1 => rows id 0 ++ (rows id n).flatMap fun t => [0,1,255].map fun x => [.cell (.num x::t),.num 0]

def readRow : Nat → List Word → Option (List Nat)
  | _,[.num 0,.num 0] => some []
  | _,[.byte b i,.byte c j] =>
    if b == c && i ≤ j && j ≤ b.size then some ((b.data.extract i j).toList.map UInt8.toNat) else none
  | n+1,[.cell [.num x,a,e],.num 0] => (x::·) <$> readRow n [a,e]
  | _,_ => none

def test : Except String (Nat × Nat × Nat) := do
  let ms ← parse "Mix.yuta" source
  let w ← Compile.world (release (← certify build ms)).world
  let names := ["Mix.drop","Mix.eat","Mix.find","Mix.copy","Mix.both"]
  let (ex,s) ← ((Compile.exported names).run w).run {}
  let data : Wasm.Tables := ⟨w.dataStart,s.data⟩
  let new := fresh s.infos s.layouts
  let raw := s.fns.mapIdx fun i f => f.tidy i new
  let pre := raw.mapIdx fun i b => checkedBack b (s.infos.getD i {})
  let post := finish s.fns data s.infos s.layouts
  let mut n := 0
  for (name,i) in ex do
    for a in rows 1 2 do
      for b in (if name == "Mix.both" then rows 2 1 else [[]]) do
        let left := readRow 16 (run pre data 200 i (a++b))
        let right := readRow 16 (run post data 200 i (a++b))
        if left.isNone || left != right then throw s!"{name} {left} {right}"
        n := n+1
  return (n,pre.size,((raw.mapIdx fun i b => audit b (s.infos.getD i {})).filter (!·)).size)

#guard test.toOption.any (fun (n,_,bad) => n == 1040 && bad == 0)
-- Same head as the endpoint, including a helper materialized at the end.
def conflict : Body := ⟨1,2,3,[.set 1 (.bin .step (.var 0) (.const 1)),.set 2 (.load8 (.var 0) 0)],
  .call Helper.cons.id [.var 2,.var 1,.var 0]⟩
#guard !audit conflict
#guard (checkedBack conflict).locals == conflict.locals
-- The graph contains A -> B -> A and B -> F. A second implementation
-- of F can add a path to an exclusive row even if the first is harmless.
private def throughCapture (exclusive : Bool) : Bool :=
  let shapes : IR.Shapes := [("A", [[],[.data "B" true]]),
    ("B", [[.data "A" false],[.clo "F"]])]
  let env := fun (ks : List IR.Kind) =>
    ({sig := {role := .closure, args := [.clo "F"], captures := ks}} : IR.Info)
  let produces : IR.Info := {sig := {result := [.data "A" false]}}
  fresh #[produces, env [], env [.beginRow exclusive,.endRow]] shapes 0

#guard throughCapture true
#guard !throughCapture false
#guard reachesExclusive #[] [] (.clo "unknown")
end Tests.RowsCheck
