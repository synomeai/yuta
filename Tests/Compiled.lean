import Tests.SourceSearch
import Yuta.Surface.Compile

/-! `compiled COUNT DIRECTORY [holes]`: random programs as WebAssembly, with calls and
their values by `Surface.Meaning`. `Tests/Host/programs.mjs` runs them. -/
namespace Tests.Compiled
open Surface Tests

partial def number (makers : String → Nat → String) (t : Compile.Ty) (v : Meaning.Val) : Compile.M Nat := do
  let (.num i,.con c xs) := (t,v) | throw "not a number"
  let s := (← read).shapes.getD i default
  let some j := (List.range (← Compile.rowsOf s.name)).find? (makers s.name · == c) | throw s!"no {c} in {s.name}"
  let d ← Compile.digitsAt i j
  let ns ← (d.fields.zip xs).mapM fun ((t,size),x) => do return (size,← number makers (.num t) x)
  return d.least + ns.foldl (fun n (size,x) => n*size+x) 0

partial def bytes (makers : String → Nat → String) (t : Compile.Ty) (v : Meaning.Val) : Compile.M (List Nat) := do
  let (.con _ xs,.bytes i) := (v,t) | throw "not bytes"
  let .list _ _ byte there := ((← read).shapes.getD i default).kind | throw "not bytes"
  if xs.isEmpty then return []
  -- As `fields`: the kernel's fields start with the type parameters.
  match Arithmetic.gather (there.drop (there.length-xs.length)) xs with
  | [x,r] => return (← number makers (.num byte) x)::(← bytes makers t r)
  | _ => return []

/-- The number of a constructor, and its fields with their types. Those without words are left out. -/
def fields (makers : String → Nat → String) (k : String) (args : List Compile.Ty) (c : String) (xs : List Meaning.Val) :
    Compile.M (Nat × List (Compile.Ty × Meaning.Val)) := do
  let some j := (List.range (← Compile.rowsOf k)).find? (makers k · == c) | throw s!"no {c} in {k}"
  -- The kernel's fields start with the type parameters.
  let all ← Compile.fieldsOf k args j
  return (j,((all.drop (all.length-xs.length)).zip xs).filterMap fun | (.inl _,_) => none | (.inr t,x) => some (t,x))

/-- A value of the type `t`, for the host. -/
partial def json (makers : String → Nat → String) (t : Compile.Ty) (v : Meaning.Val) : Compile.M String := do
  match t,v with
  | .unit,_ | .only _,_ => return "null"
  | .num .. ,_ => return s!"\"{← number makers t v}\""
  | .bytes _,_ => return s!"[{", ".intercalate ((← bytes makers t v).map toString)}]"
  | .pair a b,.pair x y => return s!"[{← json makers a x}, {← json makers b y}]"
  | .data k args _,.con c xs => do
    let (j,fs) ← fields makers k args c xs
    return s!"[{j}, [{", ".intercalate (← fs.mapM fun (t,x) => json makers t x)}]]"
  | _,_ => throw "a function"

open Surface.Wasm (Word)

/-- The words of a value, as `Wasm.run` has them. -/
partial def words (makers : String → Nat → String) (t : Compile.Ty) (v : Meaning.Val) : Compile.M (List Word) := do
  match t,v with
  | .unit,_ | .only _,_ => return []
  | .num .. ,_ => return [.num (← number makers t v)]
  | .bytes _,_ =>
    let b : ByteArray := ⟨((← bytes makers t v).map UInt8.ofNat).toArray⟩
    return [.byte ⟨0,b⟩ 0,.byte ⟨0,b⟩ b.size]
  | .pair a b,.pair x y => return (← words makers a x) ++ (← words makers b y)
  | .data k args _,.con c xs => do
    let (j,fs) ← fields makers k args c xs
    let ws := (← fs.mapM fun (t,x) => words makers t x).flatten
    if ← Compile.isRecord k args then return ws
    return [if ws.isEmpty then .num j else .cell (.num j::ws)]
  | _,_ => throw "a function"

/-- Each array of the arguments is another one, also with the same bytes. -/
partial def apart : List Word → StateM Nat (List Word)
  | .byte b i::.byte _ j::ws => do
    let id ← modifyGet fun n => (n,n+1)
    return .byte {b with id} i::.byte {b with id} j::(← apart ws)
  | .cell xs::ws => return .cell (← apart xs)::(← apart ws)
  | w::ws => return w::(← apart ws)
  | [] => return []

/-- The bytes from the first word to the second one. -/
partial def listed : List Word → Option (List Nat)
  | [.num 0,.num 0] => some []
  | [.byte b i,.byte c n] => if b == c && i ≤ n && n == b.size then some ((List.range (n-i)).map fun k => (b.get! (i+k)).toNat) else none
  | [.cell [.num n,a,e],.num 0] => (n::·) <$> listed [a,e]
  | _ => none

/-- Whether these words are the value: `Holds` of the claims, where no function is in it. -/
partial def holds (makers : String → Nat → String) (t : Compile.Ty) (ws : List Word) (v : Meaning.Val) : Compile.M Bool := do
  match t,v with
  | .unit,_ | .only _,_ => return ws.isEmpty
  | .num .. ,_ => let n ← number makers t v; return ws matches [.num _] && (ws.all fun | .num m => m == n | _ => false)
  | .bytes _,_ => return listed ws == some (← bytes makers t v)
  | .pair a b,.pair x y => let n ← Compile.words a; return (← holds makers a (ws.take n) x) && (← holds makers b (ws.drop n) y)
  | .data k args _,.con c xs => do
    let (j,fs) ← fields makers k args c xs
    let side := fun (ws : List Word) => do
      let mut (left,ok) := (ws,true)
      for (t,x) in fs do
        let n ← Compile.words t
        ok := ok && (← holds makers t (left.take n) x)
        left := left.drop n
      return ok && left.isEmpty
    if ← Compile.isRecord k args then side ws else
    match ws with
    | [.num i] => return i == j && (← side [])
    | [.cell (.num i::ws)] => return i == j && !ws.isEmpty && (← side ws)
    | _ => return false
  | _,_ => throw "a function"

structure Tally where
  audited : Nat := 0
  rejected : Nat := 0
  programs : Nat := 0
  functions : Nat := 0
  calls : Nat := 0
  /-- Calls where `Wasm.run` gives something else, before `Fn.tidy` or after it. -/
  wrong : List String := []
  /-- What was not compiled, and why. -/
  left : List String := []

def trial (dir : String) (seed : Nat) (holes : Bool) : IO Tally := do
  let src := ((if holes then SourceSearch.parts else SourceSearch.program).run (mkStdGen seed)).1
  let .ok ⟨all,b⟩ := (do let all ← parse "" src; return ⟨all,release (← certify build all)⟩ : Except String ((all : List Module) × CheckedWorld build all)) | return {}
  let makers := fun (k : String) j => ((all.flatMap fun m => m.items.filterMap fun
    | .data d => if (k.takeWhile fun c => c != '#' && c != '[') == m.name ++ "." ++ d.name then (d.ctors.getD [])[j]? else none
    | _ => none).head?.map (·.name)).getD "?"
  let w ← IO.ofExcept (Compile.world b.world)
  let mut (names,cases,left) := (([] : List String),([] : List String),([] : List String))
  let mut calls := 0
  let mut wrong := []
  for m in all do for i in m.items do
    let .fn d := i | continue
    if d.body.isNone || !d.tparams.isEmpty || d.law then continue
    let key := s!"{m.name}.{d.name}"
    let t := Meaning.stated all SourceMeaning.enough m d []
    let some rows := SourceMeaning.calls all 8 4 (SourceMeaning.pis t) t | continue
    match (Compile.exported [key] |>.run w).run {} with
    | .error e => left := s!"{seed} {key}: {e}"::left
    | .ok (ids,s) =>
      let data : Wasm.Tables := ⟨w.dataStart,s.data⟩
      let done := Wasm.Rows.finish s.fns data s.infos s.layouts
      -- Even tiny examples exercise saving, dispatch and resumption.
      let deep ← IO.ofExcept (Wasm.Deep.Check.checked done 0)
      let id := (ids.headD default).2
      let codes := [(s.fns.map Wasm.Fn.plain,id),
        (s.fns.mapIdx (fun i f => Wasm.Fn.tidy i f (Wasm.Rows.fresh s.infos s.layouts)),id),
        (done,id),(deep.bodies,deep.start+id)]
      let some e := (w.names.lookup key).bind (w.entries[·]?) | continue
      let mut here := []
      for (vs,_) in rows do
        let some v := (do Meaning.applyAt all SourceMeaning.enough (← Meaning.evalAt all SourceMeaning.enough m.name [] (.name {} d.name [])) vs) | continue
        let line := do
          let ins ← ((e.ty.domains).zip vs).mapM fun (t,v) => json makers t v
          return s!"[{repr key}, [{", ".intercalate ins}], {← json makers e.ty.result v}]"
        let ran := do
          let ins ← ((e.ty.domains).zip vs).mapM fun (t,v) => words makers t v
          codes.allM fun (code,entry) => do
            holds makers e.ty.result (Wasm.run code data 100000 entry ((apart ins.flatten).run' 1)) v
        unless ((ran.run w).run {}).toOption.any (·.1) do wrong := s!"{seed} {key}: the code gives another value"::wrong
        match (line.run w).run {} with
        | .ok (l,_) => here := l::here
        | .error e => left := s!"{seed} {key}: value: {e}"::left; break
      names := key::names
      cases := here ++ cases
      calls := calls + here.length
  match Compile.compile b makers names with
  | .error e => return {left := s!"{seed}: together: {e}"::left}
  | .ok (code,layout) =>
    let out := s!"{dir}/{seed}"
    IO.FS.writeBinFile (out ++ ".wasm") code
    IO.FS.writeFile (out ++ ".json") layout
    IO.FS.writeFile (out ++ ".cases") s!"[{",\n".intercalate cases}]"
  let (_,s) ← IO.ofExcept (((Compile.exported names).run w).run {})
  let new := Wasm.Rows.fresh s.infos s.layouts
  let checks := s.fns.mapIdx fun i f => Wasm.Rows.audit (f.tidy i new) (s.infos.getD i {})
  return ⟨checks.size,(checks.filter (!·)).size,1,names.length,calls,wrong,left⟩

def main (args : List String) : IO UInt32 := do
  let count::dir::rest := args | do IO.eprintln "compiled COUNT DIRECTORY [holes]"; return 2
  let ts ← (List.range 4).mapM fun k => IO.asTask do
    let mut all : List Tally := []
    for i in List.range (count.toNat! / 4) do all := (← trial dir (4*i+k) (!rest.isEmpty))::all
    return all
  let ts := (← ts.mapM fun t => IO.ofExcept t.get).flatten
  let sum := fun (f : Tally → Nat) => (ts.map f).foldl (·+·) 0
  let left := ts.flatMap (·.left)
  let wrong := ts.flatMap (·.wrong)
  for l in left.take 8 ++ wrong.take 8 do IO.println l
  IO.println s!"{sum (·.programs)} programs with {sum (·.functions)} functions compiled, {left.length} not, {sum (·.calls)} calls, {wrong.length} differ in Lean"
  IO.println s!"Rows.audit: {sum (·.rejected)} rejected / {sum (·.audited)} bodies"
  return if sum (·.rejected) == 0 then 0 else 1

end Tests.Compiled

def main := Tests.Compiled.main
