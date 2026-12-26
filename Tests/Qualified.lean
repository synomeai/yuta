import Tests.SourceSearch
import Yuta.Surface.Print

/-! `A.next` for `next`. In random programs the right module is written in front of
names, and local names get the names of functions that are then called by their
module. Some programs are first made wrong. The answer has to stay the same:
accepted or not, and the same values. -/
namespace Tests.Qualified
open Surface Tests.SourceSearch

/-- The one module that declares `x`, read from the declarations. -/
def owner (all : List Module) (m : Module) (ctor : Bool) (x : String) : Option String :=
  let sight := all.filter fun k => (visible all m).contains k.name
  let has := fun (k : Module) => k.items.any fun
    | .use .. => false
    | .data d => if ctor then (d.ctors.getD []).any (·.name == x) else d.name == x
    | .fn d => !ctor && d.name == x
  let ks := (if !ctor && has m then [m] else sight.filter has).map (·.name)
  -- What fills a Spec declares the same names again.
  match ks.filter (fun k => !all.any fun n => n.of == some k && ks.contains n.name) with
  | [k] => some k
  | _ => none

/-- Which names change, one bit for each that is met. -/
abbrev W := StateM StdGen
def coin (n : Nat) : W Bool := do return (← modifyGet fun g => randNat g 0 9999) % n == 0

variable (all : List Module) (m : Module) (often : Nat)

def long (ctor : Bool) (x : String) : W String := do
  if x == "" || x.contains '.' || x.front.isDigit || !(← coin often) then return x
  return match owner all m ctor x with | some k => k ++ "." ++ x | none => x

mutual
partial def syn (bound : List String) (e : Syn) : W Syn := do
  let go := syn bound
  match e with
  | .known _ | .hole .. => return e
  | .name p x ts =>
    let y ← if bound.contains x then pure x else do
      let y ← long all m often false x
      if y != x then pure y else long all m often true x
    return .name p y (← ts.mapM go)
  | .call p f xs => return .call p (← go f) (← xs.mapM go)
  | .same p a b => return .same p (← go a) (← go b)
  | .rewrite p k a b => return .rewrite p k (← go a) (← go b)
  | .arrow p o ps t => let (ps,bound) ← params bound ps; return .arrow p o ps (← syn bound t)
  | .lam p ps t => let (ps,bound) ← params bound (asNames ps); return .lam p (ps.map plain) (← syn bound t)
  | .tuple p a b => let (ps,bound) ← params bound [a]; return .tuple p (ps.headD a) (← syn bound b)
  | .cases p x n cs => return .cases p (← go x) n (← cs.mapM fun (q,b) => do return (← pat q,← syn (n::q.binds ++ bound) b))
  | .bind p u q t x b => return .bind p u (← pat q) (← t.mapM go) (← go x) (← syn (q.binds ++ bound) b)
partial def params (bound : List String) : List Param → W (List Param × List String)
  | [] => return ([],bound)
  | .mk p u x t::ps => do
    let t ← t.mapM (syn bound)
    let (ps,bound) ← params (x::bound) ps
    return (.mk p u x t::ps,bound)
partial def pat : Pat → W Pat
  | .ctor p c xs => return .ctor p (← long all m often true c) (← xs.mapM pat)
  | .tuple p a b => return .tuple p (← pat a) (← pat b)
  | q => return q
/-- As it is printed: `fn(x)`. -/
partial def plain : Param → Param
  | .mk p u x none => .mk p u "" (some (.name p x []))
  | a => a
end

def item : Item → W Item
  | .use p x => return .use p x
  | .data d => do
    let (ix,_) ← params all m often d.tparams d.indices
    return .data {d with indices := ix, ctors := ← d.ctors.mapM (·.mapM fun c => do
      let (fields,bound) ← params all m often d.tparams c.fields
      return {c with fields := fields, result := ← c.result.mapM (syn all m often bound)})}
  | .fn d => do
    let (ps,bound) ← params all m often d.tparams d.params
    return .fn {d with params := ps, out := ← d.out.mapM (syn all m often bound), body := ← d.body.mapM (syn all m often bound)}

/-- One name of a function in the place of another one, in one declaration. -/
def spoil (all : List Module) : W (List Module) := do
  let names := all.flatMap fun m => m.items.filterMap fun | .fn d => some d.name | _ => none
  if names.length < 2 then return all
  let x := names.getD (← modifyGet fun g => randNat g 0 (names.length-1)) ""
  let y := names.getD (← modifyGet fun g => randNat g 0 (names.length-1)) ""
  all.mapM fun m => do
    return {m with items := ← m.items.mapM fun
      | .fn d => return .fn {d with body := d.body.map (·.map (fun z => if z == x then y else z) .hole)}
      | i => pure i}

/-- A local name of a function gets the name of a function. All names of modules
have to be written with their module before. -/
def hide (all : List Module) : W (List Module) := do
  let names := all.flatMap fun m => m.items.filterMap fun | .fn d => some d.name | _ => none
  all.mapM fun m => do
    return {m with items := ← m.items.mapM fun
      | .fn d => do
        let y := names.getD (← modifyGet fun g => randNat g 0 (names.length-1)) ""
        let words := (d.params.map Param.name).filter (· != "")
        let d := Item.fn d
        let some x := words[← modifyGet fun g => randNat g 0 (words.length-1)]? | return d
        let text := (d.map fun z => if z == y then "?" else z).text
        -- Where the name is still used alone, it would mean something else.
        if (text.splitOn "?").length > (if d.name == y then 2 else 1) then return d
        let new := fun z => if z == x then y else z
        return match d with
          | .fn f => .fn {f with params := f.params.map (·.map new .hole), out := f.out.map (·.map new .hole), body := f.body.map (·.map new .hole)}
          | d => d
      | i => pure i}

/-- A second library with the declarations of the first module, in sight of all
the others. Only the module says now which one is meant. -/
def double (all : List Module) : List Module := match all with
  | m::ms =>
    let use := Item.use {} "Other"
    let own := fun (x : String) => if x.startsWith (m.name ++ ".") then "Other" ++ x.drop m.name.length else x
    {m with role := .library, name := "Other", items := m.items.map (·.map own .hole)}::if ms.isEmpty then [{m with items := use::m.items}]
      else m::ms.map fun n => {n with items := use::n.items}
  | [] => []

/-- What is said of a program: whether it is accepted, and how its functions compute. -/
def verdict (text : String) : Bool × String :=
  let r := do
    let all ← parse "" text
    let b ← build all
    Reread.everything all b
    -- A program means what it says when it is written out.
    let s := SourceMeaning.suite (← b.world.written all) b.world 8 4
    return s!"{s.same} calls, wrong: {s.wrong}"
  match r with | .ok s => (true,s) | .error e => (false,e)

def main (args : List String) : IO UInt32 := do
  let count := (args.head?.bind (·.toNat?)).getD 4000
  let tasks ← (List.range 4).mapM fun k => IO.asTask do
    let mut (good,bad,hidden,twice,wrong) := (0,0,0,0,#[])
    for i in List.range (count/4) do
      let seed := i*4+k
      let src := ((if seed % 2 == 0 then SourceSearch.parts else SourceSearch.program).run (mkStdGen seed)).1
      let .ok all := parse "" src | throw (IO.userError "the program is not one")
      let go : W (String × String × Bool × Bool) := do
        let all ← if seed % 8 < 2 then spoil all else pure all
        let often := if ← coin 2 then 1 else 3
        let full ← all.mapM fun m => do return {m with items := ← m.items.mapM (item all m often)}
        let more ← if often == 1 then hide full else pure full
        let two := often == 1 && (← coin 2)
        let last := if two then double more else more
        let text := fun (ms : List Module) => "\n".intercalate (ms.map Module.text)
        return (text all,text last,text more != text full,two)
      let ((short,long,h,two),_) := go.run (mkStdGen (seed*48271+1000003))
      let (a,b) := (verdict short,verdict long)
      if a.1 then good := good+1 else bad := bad+1
      if h then hidden := hidden+1
      if two then twice := twice+1
      let same := if two then b.2.endsWith "wrong: []" else a.2 == b.2
      if a.1 != b.1 || a.1 && !same then wrong := wrong.push (a.2,b.2,long)
    return (good,bad,hidden,twice,wrong)
  let ts ← tasks.mapM fun t => do IO.ofExcept t.get
  let wrong := ts.flatMap (·.2.2.2.2.toList)
  for (a,b,text) in wrong.take ((args[1]?.bind (·.toNat?)).getD 1) do IO.println s!"{a}\n--- with modules: {b}\n{text}"
  IO.println s!"{(ts.map (·.1)).sum} accepted and {(ts.map (·.2.1)).sum} refused programs, {(ts.map (·.2.2.1)).sum} with hidden names, {(ts.map (·.2.2.2.1)).sum} with every name declared twice: {wrong.length} change"
  return if wrong.isEmpty then 0 else 1

end Tests.Qualified

def main := Tests.Qualified.main
