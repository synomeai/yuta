import Yuta.Surface_Link
/-! UK-H42. Where the time of one step goes, and the same step on
machine values. -/
open Surface Yuta.Term
private abbrev Run := ExceptT String IO
private def lift' (x : Except String α) : Run α := MonadExcept.ofExcept x

def bitText (b : UInt8) (i : Nat) : String := if (b.toNat >>> i) % 2 == 1 then "1" else "0"
def bytesText (b : ByteArray) : String :=
  b.toList.foldr (fun x r => s!"More(B({", ".intercalate ([7,6,5,4,3,2,1,0].map (bitText x))}), {r})") "End"

/-- `World.run`, taken apart. -/
def parts (w : World) (key : String) (inputs : List String) : Run (Array (String × Nat) × Machine.Value) := do
  let some (e : FnEntry) := w.fns.lookup key | throw key
  let .done f := e.state | throw "?"
  let mut ts := #[]
  let mut t0 ← IO.monoNanosNow
  let syns ← lift' (inputs.mapM parseTerm)
  let mut t1 ← IO.monoNanosNow
  ts := ts.push ("parse",t1-t0); t0 := t1
  let mut (world,ty,call) := (w,f.ty,Expr.global f.key)
  for s in syns do
    let .pi _ _ a t ← lift' (compute ty) | throw "arity"
    let (x,w') ← lift' (world.step (do full (← check {mods := e.scope} s a)))
    world := w'; call := .app call x; ty := subst [x] t
  t1 ← IO.monoNanosNow; ts := ts.push ("elaborate",t1-t0); t0 := t1
  let k := world.env.kernel
  let some code := k.compileCall call ty | throw "refused"
  t1 ← IO.monoNanosNow; ts := ts.push ("kernel check",t1-t0); t0 := t1
  let v ← if h : k.module.items.all (·.body.isSome) then
    lift' (k.executeCall (List.all_eq_true.mp h) code)
  else throw "open module"
  let seen ← lift' (Machine.view k.families v)
  t1 ← IO.monoNanosNow; ts := ts.push ("machine",t1-t0); t0 := t1
  let a ← lift' (k.answer call)
  unless seen == (← lift' (Yuta.Observation.payload k.families limit a)) do throw "disagree"
  t1 ← IO.monoNanosNow; ts := ts.push ("kernel compute",t1-t0); t0 := t1
  let s := (({world with readers := some e.scope, shapes := []} : World).print [] (← lift' (k.read a)) : String)
  if s.isEmpty then throw "nothing is shown"
  t1 ← IO.monoNanosNow; ts := ts.push ("print",t1-t0)
  return (ts,v)

/-! The same steps with the functions checked once and kept as machine values. -/

/-- The value of an accepted closed term of the program. -/
def value (w : World) (key : String) : Run (Machine.Value × Expr) := do
  let some (e : FnEntry) := w.fns.lookup key | throw key
  let .done f := e.state | throw "?"
  let k := w.env.kernel
  let some code := k.compileCall (.global f.key) f.ty | throw "refused"
  if h : k.module.items.all (·.body.isSome) then
    return (← lift' (k.executeCall (List.all_eq_true.mp h) code),f.ty)
  else throw "open module"

def apply (f x : Machine.Value) : Run Machine.Value := lift' (Machine.enter (Machine.evalAt Yuta.Term.limit) f x)

/-- How the constructors of `Bytes` look to the machine. -/
structure Shapes where
  bytes : Array Machine.Value
  none : Machine.Value
  more : String × Nat
def Shapes.put (s : Shapes) (b : ByteArray) : Machine.Value :=
  b.data.foldr (fun x r => .node s.more.1 s.more.2 [s.bytes[x.toNat]!,r]) s.none
partial def Shapes.get (s : Shapes) (v : Machine.Value) (out : ByteArray := .empty) : ByteArray :=
  match v with
  | .node _ _ [.node _ _ bits,r] => s.get r (out.push (bits.foldl (fun n b => match b with | .node _ j _ => 2*n + UInt8.ofNat j | _ => n) 0))
  | _ => out

def timed (n : Nat) (name : String) (act : Unit → Run α) : Run α := do
  let t ← IO.monoNanosNow
  let r ← act ()
  let u ← IO.monoNanosNow
  IO.println s!"  {name}: {(u-t)/n} ns a byte"
  return r

def quick (b : World) (n : Nat) : Run Unit := do
  let mut t := #[]
  for i in [0:256] do
    let bits := (List.range 8).reverse.map (bitText (UInt8.ofNat i))
    let (_,v) ← parts b "Work.add" [s!"B({", ".intercalate bits})","B(0, 0, 0, 0, 0, 0, 0, 0)"]
    t := t.push v
  let (_,one) ← parts b "Work.flips" ["More(B(0, 0, 0, 0, 0, 0, 0, 0), End)"]
  let .node k j [_,nil] := one | throw "?"
  let s : Shapes := {bytes := t,none := nil,more := (k,j)}
  let data := ByteArray.mk ((Array.range n).map fun i => UInt8.ofNat (i*37))
  IO.println s!"{n} bytes, as machine values"
  let v ← timed n "in" fun _ => do
    let v := s.put data
    if let .node _ 9 _ := v then throw "?"
    return v
  let back ← timed n "out" fun _ => do
    let r := s.get v
    if r.size != n then throw "?"
    return r
  unless back == data do throw "in and out disagree"
  let (f,_) ← value b "Work.flips"
  let w ← timed n "flips" fun _ => apply f v
  unless s.get w == ByteArray.mk (data.data.map (255 - ·)) do throw "flips is wrong"
  let (g,_) ← value b "Work.sum"
  let w ← timed n "sum" fun _ => apply g v
  unless s.get (.node "" 0 [w,s.none]) == ByteArray.mk #[data.data.foldl (· + ·) 0] do throw "sum is wrong"

def main (files : List String) : IO UInt32 := do
  let go : Run Unit := do
    let all := (← files.mapM fun (p : String) => do lift' (parse p (← IO.FS.readFile p))).flatten
    let b ← lift' (build all)
    for n in [4096,40000] do quick b.core n
    for n in [64,512,4096] do
      let data := ByteArray.mk ((Array.range n).map fun i => UInt8.ofNat (i*37))
      let text := bytesText data
      let (a,_) ← parts b.core "Tool.next" ["start(End)",s!"Got({text})"]
      let (c,_) ← parts b.core "Tool.turn" [s!"next(start(End), Got({text}))"]
      let (d,_) ← parts b.core "Tool.next" [s!"next(start(End), Got({text}))","Done"]
      let sum := (a.toList.zip (c.toList.zip d.toList)).map fun (x,y,z) => (x.1,x.2+y.2+z.2)
      let whole := sum.foldl (· + ·.2) 0
      IO.println s!"{n} bytes: {whole/n} ns a byte. {", ".intercalate (sum.map fun (x,t) => s!"{x} {t*100/whole}%")}"
  match ← go.run with | .ok _ => return 0 | .error e => IO.eprintln e; return 1
