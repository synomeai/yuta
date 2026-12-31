import research.tests.SignatureSearch
import Yuta.Kernel.Weaving
import research.NormalizationReplay

/-! UK-H21: search for a linked environment that `weave` accepts and a full
check of every declaration rejects. Parts, fillers and wrong fillers are
generated; each mutation leaves out one condition. -/
namespace WeaveSearch
open Yuta.Term Yuta.Metatheory Yuta.Term.Expr SignatureSearch
open YutaUsage (Grant)

inductive Drop where | nothing | hidden | type | data | free | mode
  deriving BEq, Repr

structure Count where
  parts : Nat := 0
  woven : Nat := 0
  holes : Nat := 0
  bodies : Nat := 0
  laws : Nat := 0
  /-- Accepted by both, or rejected by both. -/
  agree : Nat := 0
  /-- Woven, but the full check runs out of its comparison budget. -/
  fuel : Nat := 0
  /-- Woven, and the full check finds a real fault. -/
  bad : Nat := 0
  /-- Refused by a condition that is sufficient but not necessary: a hidden
  type is taken apart though its filler is empty too, or the statement of a law
  that stays folded names a definition. -/
  strict : Nat := 0
  /-- Not woven for any other reason, though a full check passes. -/
  lost : Nat := 0
  deriving Repr

/-- Repeat a proof so that its single-use values are used twice. -/
def twice (d : Env) (t a : Expr) : Option (Expr × Expr) :=
  let b := sigma lin lin a (lift 1 a)
  let t := pack b t t
  match infer d 512 false [] t with
  | .ok p => if (Yuta.Term.same p.ty b).isOk then some (t,b) else none
  | _ => none

/-- The same type, by a proof that uses its values twice. -/
def wasteful (d : Env) (t a : Expr) : Option Expr :=
  (twice d t a).map fun (t,_) => split t (lift 1 a) (.var 0)

/-- A part: unknown globals, definitions that use them, and uncounted laws. -/
def genPart (d : Env) (n : Nat) : G (Env × List String) := do
  let mut d := d
  let mut free := []
  for i in List.range n do
    let what ← pick 5
    let (a,name) ← tries 6 (do
      let a ← if ← chance 10 then pure (univ 0) else genTy d [] 2
      let b ← modeFor d a
      if what < 2 then return (⟨s!"h{i}",⟨b,a⟩,.external⟩,none)
      let t ← gen d [] a 3
      if what == 4 then
        let some (t,a) := twice d t a | failure
        return ((⟨s!"l{i}",⟨if shareShape d.data (← nm a) then reuse else lin,a⟩,.definition t⟩ : Entry),some s!"l{i}")
      return (⟨s!"h{i}",⟨b,a⟩,.definition t⟩,none))
    let free' := name.toList ++ free
    match surveyOne (free'.contains ·) d a with
    | .ok e => d := e; free := free'
    | .error _ => pure ()
  return (d,free)

/-- The old way: infer every moved declaration again. -/
def recheck (free : List String) (e : Env) : E Unit := survey (free.contains ·) e

def attempt (drop : Drop) : G (Count × Option String) := do
  let .ok base := families | failure
  let (d,free) ← genPart base (2+(← pick 4))
  if d.globals.isEmpty then failure
  let f1 ← oneOf ["T","N","B","O","S"]
  let f2 ← if drop == .data then oneOf ["T","B"] else oneOf ["N","D","O"]
  let .ok e := families [.stored ⟨lin,fam f1 []⟩] | failure
  let e ← genGlobals e (← pick 3) "c" true
  let mut free := free
  let own : Reading := {}
  let r : Reading := {
    fam := holeFams f1 f2
    hidden := if drop == .hidden then fun _ => false else fun k => k == "S" || k == "D"
    free := fun _ => false
    folded := fun k => k.length % 2 == 0 && k.startsWith "l"}
  let mut s : Weaving := {env := {e with globals := []}}
  for a in e.globals.reverse do
    let .ok t := weaveOne own s a | failure
    s := t
  let mut c : Count := {parts := 1}
  let rFam := {r with hidden := fun k => k == "S" || k == "D"}
  -- A signature check that fails here must fail in the full check as well.
  if drop != .data && !familiesMatch rFam d s.env then return (c,some "families")
  s := {s with images := []}
  for a in d.globals.reverse do
    let isFree := (free.contains ·)
    let r := {r with free := if drop == Drop.free then fun _ => false else isFree}
    let ty := (place r.fam s.images).act a.binding.ty
    let mut fills := []
    match a.source with
    | .definition _ => c := if isFree a.name then {c with laws := c.laws+1} else {c with bodies := c.bodies+1}
    | _ =>
      c := {c with holes := c.holes+1}
      let key := "i." ++ a.name
      let wrong ← chance 12
      if !wrong then
        let loose ← chance 15
        let made ← (some <$> tries 6 (do
          let t ← gen s.env [] ty 3
          let mode ← if ← chance 5 then modeFor s.env ty else pure a.binding.mode
          if loose then
            let some t := wasteful s.env t ty | failure
            let entry : Entry := ⟨key,⟨mode,ty⟩,.definition t⟩
            let .ok _ := surveyOne (· == key) s.env entry | failure
            let .ok s := weaveOne {free := (· == key)} s entry | failure
            return s
          let entry : Entry := ⟨key,⟨mode,ty⟩,.definition t⟩
          let .ok _ := surveyOne isFree s.env entry | failure
          let .ok s := weaveOne {free := isFree} s entry | failure
          return s)) <|> pure none
        if let some t := made then
          s := {t with images := s.images}
          fills := [(a.name,key)]
          if loose then free := key::free
      if fills.isEmpty then
        if s.env.globals.isEmpty then failure
        fills := [(a.name,(← oneOf (s.env.globals.map (·.name))))]
    let isFree := (free.contains ·)
    match weaveOne {r with fills, free := if drop == Drop.free then fun _ => false else isFree} s a with
    | .ok t => s := t
    | .error m =>
      match fills.head? with
      | some (_,key) =>
        let used := (m.splitOn "used differently").length > 1
        if drop == .type && !used || drop == .mode && used then
          s := {s with images := (a.name,expand s.table (.global key))::s.images}
        else
          -- Is the filler really wrong?
          let ok := match infer s.env 512 a.binding.mode.consumes [] (expand s.table (.global key)) with
            | .ok p => (Yuta.Term.same p.ty ty).isOk | _ => false
          let same := ((s.env.globals.find? (·.name == key)).map (·.binding.mode)) == some a.binding.mode
          if ok && same && (m.splitOn "hidden type").length > 1 then return ({c with strict := 1},none)
          return ({c with lost := if ok && same then 1 else 0, agree := if ok && same then 0 else 1},if ok && same then some s!"lost {m}" else none)
      | none =>
        let t := match a.source with | .definition t => t | _ => .univ 0
        let moved : Entry := ⟨a.name,⟨a.binding.mode,ty⟩,.definition ((place r.fam s.images).act t)⟩
        let ok := (surveyOne isFree s.env moved).isOk
        let known := (m.splitOn "hidden type").length > 1 || (r.folded a.name || isFree a.name) && expand s.table ty != ty
        if ok && known then return ({c with strict := 1},none)
        return ({c with lost := if ok then 1 else 0, agree := if ok then 0 else 1},if ok then some s!"lost body {m}" else none)
  c := {c with woven := 1}
  match recheck free s.env with
  | .ok _ => return ({c with agree := 1},none)
  | .error m =>
    if isFuel m then return ({c with fuel := 1},none)
    return ({c with bad := 1},some s!"{m}\n φ S={f1} D={f2}\n part {d.globals.map fun e => (e.name,repr e.binding,match e.source with | .definition t => repr t | _ => "?")}\n linked {s.env.globals.map fun e => (e.name,repr e.binding,match e.source with | .definition t => repr t | _ => "?")}")

def Count.add (a b : Count) : Count := ⟨a.parts+b.parts,a.woven+b.woven,a.holes+b.holes,a.bodies+b.bodies,a.laws+b.laws,a.agree+b.agree,a.fuel+b.fuel,a.bad+b.bad,a.strict+b.strict,a.lost+b.lost⟩

end WeaveSearch
open WeaveSearch

def main (args : List String) : IO UInt32 := do
  let drop : Drop := match args[0]? with
    | some "hidden" => .hidden | some "type" => .type | some "data" => .data | some "free" => .free | some "mode" => .mode | _ => .nothing
  let num := fun i (x : Nat) => ((args[i]? : Option String).bind String.toNat?).getD x
  let mut g := mkStdGen (num 1 1)
  let mut c : Count := {}
  let mut shown := 0
  for _ in List.range (num 2 1000) do
    let (r,g') := (attempt drop).run g |>.run
    g := g'
    if let some (d,why) := r then
      c := c.add d
      if let some w := why then
        if shown < num 3 1 then
          shown := shown+1
          IO.println s!"--- {repr drop}: {w.take 400}"
  IO.println s!"{repr drop} seed {num 1 1}: parts {c.parts}, woven {c.woven}, holes {c.holes}, bodies {c.bodies}, laws {c.laws}, agree {c.agree}, fuel {c.fuel}, bad {c.bad}, strict {c.strict}, lost {c.lost}"
  return if drop == .nothing && c.bad > 0 then 1 else 0
