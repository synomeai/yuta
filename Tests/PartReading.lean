import Tests.SourceSearch

/-! Reading the parts apart (`Reread.everything`) must notice what reading the
linked world noticed (`linkedOnly`, the way it was done before). The linking or
the source is changed behind the back of the readers, and both are asked. -/
namespace Tests.PartReading
open Surface Yuta.Term Yuta.Term.Expr

/-- The whole program in the linked world, and nothing else. -/
def linkedOnly (all : List Spec) (b : World) : Err Unit := do
  Reread.compare all b.core
  for (names,w) in b.generics do
    let some key := w.genericKey? | throw "missing generic key"
    Reread.compare (all.filter fun m => names.contains m.name) w (some key)

/-- The parts alone, without asking what the linking did. -/
def partsOnly (all : List Spec) (b : World) : Err Unit := Reread.everything all b (joins := false)

/-- `linkAll` with a change to what fills the holes, before the kernel sees it. -/
def linkAll (change : Linking → Linking) (w out : World) : Err Linking := do
  let made := w.env.log.reverse.map (·.1)
  let some kernel := out.env.kernel.adopt ⟨_,w.env.kernel.log⟩ | throw "types"
  let out := {out with env := {out.env with kernel}}
  let l ← made.foldlM (init := {out}) fun l i => match i with
    | .data k share hole f _ => (linkType w ⟨check,synth,demand⟩ l k share hole f).mapError Refusal.show
    | .const k b body => (linkTerm w ⟨check,synth,demand⟩ l k b body).mapError Refusal.show
  let l := change l
  let some kernel := l.out.env.kernel.link w.env.kernel l.fills l.names.name l.names.act | throw "the kernel refuses"
  return {l with out := {l.out with env := {l.out.env with kernel}}}

/-- The program again, with a changed linking of the part `n`. -/
def relink (b : World) (n : Nat) (change : Linking → Linking) (after : World → World := id) : Err World := do
  let mut out : World := {}
  let mut done : List (DerivationStep World) := []
  for ((p,_),i) in b.substitutions.zipIdx do
    let l ← out.substitute p.2.2 (linkAll (if i == n then change else id))
    out := l.out
    done := done ++ [.subst p.1 p.2.1 p.2.2 l.names]
  return World.withGenerics {after {out with fillers := b.fillers} with history := done, holes := b.holes} b.generics

/-- Put `to` in the hole that `k` fills. -/
def refill (k to : String) (names fills : Bool) (l : Linking) : Linking := {l with
  names := if names then {l.names with consts := l.names.consts.fold (fun m x y => m.insert x (if y == k && x != k then to else y)) {}} else l.names
  fills := if fills then l.fills.map fun y => if y == some k then some to else y else l.fills}
def reshape (k to : String) (l : Linking) : Linking :=
  {l with names := {l.names with fams := l.names.fams.fold (fun m x y => m.insert x (if y == k && x != k then to else y)) {}}}

abbrev Change := String × (Unit → Err World)

structure Tally where
  /-- The kernel or the elaborator refused the change. -/
  refused : Nat := 0
  both : Nat := 0
  none_ : List String := []
  /-- Only the linked world shows it. -/
  lost : List String := []
  /-- Calls after a change that nobody saw, and those with another value than the source. -/
  calls : Nat := 0
  wrong : List String := []
  /-- Only the parts show it. -/
  gained : List String := []
  /-- Shown by the linked world, and not by the parts without `joined`. -/
  joined : Nat := 0

def Tally.add (t : Tally) (what : String) (all : List Spec) (b : Err World) : Tally :=
  match b with
  | .error _ => {t with refused := t.refused+1}
  | .ok b =>
    let old := !(linkedOnly all b).isOk
    let new := !(Reread.everything all b).isOk
    let t := if new then t else
      let s := SourceMeaning.suite all b.core 8 4
      {t with calls := t.calls+s.same, wrong := t.wrong ++ s.wrong.map (what ++ ": " ++ ·)}
    let t := if old && (partsOnly all b).isOk then {t with joined := t.joined+1} else t
    if old && new then {t with both := t.both+1}
    else if old then {t with lost := t.lost ++ [what]}
    else if new then {t with gained := t.gained ++ [what]}
    else {t with none_ := t.none_ ++ [what]}

/-- Changes to the linking of a program that both readers accept. -/
def links (all : List Spec) (b : World) (most : Nat) : List Change := Id.run do
  let fns := b.core.fns.filterMap fun (k,(e : FnEntry)) => match e.state with | .done f => some (k,f) | _ => none
  let mut out : List Change := []
  for (((_,_,src),names),n) in b.substitutions.zipIdx do
    let fills := src.destinations names
    let mut here : List Change := []
    for to in fills.filterMap id do
      for (k,_) in fns do
        if k == to then continue
        for (names,fills) in [(true,true),(true,false),(false,true)] do
          here := (s!"part {n}: {k} for {to}, names {names}, fills {fills}",fun _ => relink b n (refill to k names fills))::here
    for i in b.core.insts do
      for j in b.core.insts do
        if i.family != j.family then here := (s!"part {n}: type {j.family} for {i.family}",fun _ => relink b n (reshape i.family j.family))::here
    out := out ++ here
  let world := fun (what : String) (f : World → World) => (what,fun (_ : Unit) => (pure (f b) : Err World))
  for (k,f) in fns do
    out := world s!"{k} is gone" (fun w => {w with fns := w.fns.filter (·.1 != k)})::out
    for (k',g) in fns do
      if k != k' && f.ty == g.ty then
        out := world s!"{k} means {k'}" (fun w => {w with fns := w.fns.map fun (x,(e : FnEntry)) => if x == k then (x,{e with state := .done g}) else (x,e)})::out
    out := world s!"{k} has another type" (fun w => {w with fns := w.fns.map fun (x,(e : FnEntry)) => if x == k then (x,{e with state := .done {f with ty := .univ 0}}) else (x,e)})::out
  for i in b.core.insts do
    out := world s!"{i.family} has other constructors" (fun w => {w with insts := w.insts.map fun j => if j.family == i.family then {j with ctors := (j.ctors.map (·.1)).zip (j.ctors.map (·.2)).reverse} else j})::out
    out := world s!"{i.family} is information or not" (fun w => {w with insts := w.insts.map fun j => if j.family == i.family then {j with info := !j.info} else j})::out
  let step := Nat.max 1 (out.length / most)
  return (out.zipIdx.filter fun (_,i) => i % step == 0).map (·.1)

/-- The text with the `n`th place of `a` changed to `b`. -/
def swapAt (text a b : String) (n : Nat) : Option String :=
  let ps := text.splitOn a
  if ps.length ≤ n+1 then none else some (a.intercalate (ps.take (n+1)) ++ b ++ a.intercalate (ps.drop (n+1)))

/-- The translator makes one program and the readers get another. -/
def sources (text : String) (seed most : Nat) : List Change :=
  let all := [("Z","S(Z)"),("via(","back("),("up(","same("),("same(","up("),("mk(Z)","mk(S(Z))"),("=> n","=> Z"),("P0)","P1(h, P0))"),("P0","P1(mk(Z), P0)"),("S(","S(S("),(" T;"," F;"),(", T)",", F)"),("make(","step("),("read(","mark("),("=> a","=> b"),("=> b","=> a"),("=> O","=> v"),(" O;"," W(z, O);"),("make(Z)","make(S(Z))")].flatMap fun (a,b) =>
    (List.range (text.splitOn a).length).filterMap fun n => (swapAt text a b n).map fun t => (s!"{a} to {b} at {n}",fun (_ : Unit) => do build (← parse "made" t))
  let step := Nat.max 1 (all.length / most)
  (all.zipIdx.filter fun (_,i) => i % step == seed % step).map (·.1)

def program (t : Tally) (seed most : Nat) (text : String) (linked := true) : Err Tally := do
  let all ← parse "source" text
  let b ← build all
  unless (Reread.everything all b).isOk && (!linked || (linkedOnly all b).isOk) do throw "not read"
  let t := (links all b most).foldl (fun t (x,b) => t.add x all (b ())) t
  return (sources text seed most).foldl (fun t (x,b) => t.add x all (b ())) t

def tell (x : String) (t : Tally) : IO Unit := do
  IO.println s!"{x}: {t.refused} refused before reading, {t.both} seen by both ({t.joined} of all only because the linking is asked), {t.none_.length} by none, {t.lost.length} only in the linked world, {t.gained.length} only in the parts"
  IO.println s!"  {t.calls} calls after the changes that the parts accept, {t.wrong.length} with another value"
  for l in t.wrong.take 5 do IO.println s!"  wrong: {l}"
  for l in t.lost.eraseDups.take 12 do IO.println s!"  lost: {l}"
  for l in t.gained.eraseDups.take 6 do IO.println s!"  gained: {l}"


/-- Where the two readings of the same, unchanged program differ. -/
def verdicts (n : Nat) : IO Unit := do
  let mut both := 0
  let mut old := 0
  let mut new := 0
  let mut slow := (0,0)
  for i in List.range n do
    let text := ((SourceSearch.parts).run (mkStdGen i)).1
    let .ok (all,b) := (do let all ← parse "source" text; return (all,← build all) : Err _) | continue
    if b.substitutions.isEmpty then continue
    let t0 ← IO.monoMsNow
    let x := linkedOnly all b
    if x.isOk then old := old+1
    let t1 ← IO.monoMsNow
    let y := Reread.everything all b
    if y.isOk then new := new+1
    let t2 ← IO.monoMsNow
    slow := (slow.1+(t1-t0),slow.2+(t2-t1))
    if x.isOk && y.isOk then both := both+1
    else if x.isOk != y.isOk then
      let why := fun (x : Err Unit) => match x with | .ok _ => "yes" | .error m => m
      IO.println s!"{i}: linked {why x}\n parts {why y}"
  for d in ["Codegen","Parser","Bounded","Loans","Queue","Machine"] do
    let mut text := ""
    for f in ← System.FilePath.readDir s!"Examples/{d}" do
      if f.path.extension == some "yuta" then text := text ++ "\n" ++ (← IO.FS.readFile f.path)
    match (do let all ← parse d text; return (all,← build all) : Err _) with
    | .error m => IO.println s!"{d}: {m.take 100}"
    | .ok (all,b) =>
      let t0 ← IO.monoMsNow
      let x := linkedOnly all b
      if !x.isOk then IO.println s!"{d}: the linked world is refused"
      let t1 ← IO.monoMsNow
      match Reread.everything all b with
      | .ok _ => pure ()
      | .error m => IO.println s!"{d}: {m}"
      let t2 ← IO.monoMsNow
      IO.println s!"{d}: {b.substitutions.length} parts, linked world {t1-t0} ms, parts {t2-t1} ms"
  IO.println s!"{n} programs: accepted by the linked world {old}, by the parts {new}, by both {both}; {slow.1} ms and {slow.2} ms"

def itself : List String := ["fn mk(n) { K(n, P1(K(n, P0), P0)) } fn get(h) { match h { K(n, p) => n; } }","fn mk(n) { match n { Z => K(Z, P0); S(k) => K(S(k), P1(mk(k), P0)); } } fn get(h) { match h { K(n, P0) => n; K(n, P1(a, r)) => n; } }"].map fun impl =>
  "Spec Q { data N { Z; S(N); } data H; fn mk(n: N): H; fn up(h: H): H; fn same(h: H): H; fn get(h: H): N; }
  Spec U { use Q; data P[A] { P0; P1(A, P[A]); } fn len[X](p: P[X]): N { match p { P0 => Z; P1(a, r) => S(len(r)); } }
    fn via(n: N): N { get(up(mk(n))) } fn back(n: N): N { get(same(mk(n))) } fn two: N { len(P1(mk(Z), P1(mk(S(Z)), P0))) } }
  Impl I : Q { use U; data H { K(N, P[H]); } " ++ impl ++ " fn up(h) { match h { K(n, p) => K(S(n), P1(h, p)); } } fn same(h) { h } fn inner(h: H): N { match h { K(n, p) => len(p); } } }
  Spec C { use U; use Q; fn main: N { via(two) } fn other: N { back(S(Z)) } }"

def examples : List (List String) := [["Box/Spec","Box/Twice","Box/Client"],["Frame/Spec","Frame/Direct"],["Queue/Spec","Queue/Chain","Queue/Client"],["Machine/Spec","Machine/Counter"],["Policy/Spec","Policy/Recent"],["Sort/Spec","Sort/Direct"]]

/-- `n` random programs, with at most `most` changes of each kind. -/
def main (args : List String) : IO Unit := do
  if let ["same",n] := args then return ← verdicts (n.toNat?.getD 100)
  let n := (args[0]?.bind (·.toNat?)).getD 8
  let most := (args[1]?.bind (·.toNat?)).getD 60
  let mut all : Tally := {}
  for ps in examples do
    let text := "\n".intercalate (← ps.mapM fun p => IO.FS.readFile s!"Examples/{p}.yuta")
    match program all 0 most text with
    | .ok t => all := t
    | .error m => IO.println s!"{ps}: {m}"
  tell "examples" all
  -- The linked world cannot be read here: `H` and `P[H]` refer to each other.
  let mut own : Tally := {}
  for (text,i) in itself.zipIdx do
    own ← IO.ofExcept (program own i 100000 text false)
  own := {own with lost := []}
  tell "types that refer to each other" own
  unless own.wrong.isEmpty && all.wrong.isEmpty && all.lost.isEmpty do throw (.userError "a change is not seen")
  let mut t : Tally := {}
  for i in List.range n do
    let text := ((SourceSearch.parts).run (mkStdGen i)).1
    if let .ok s := program t i most text then t := s
  tell s!"{n} random programs" t
  unless t.wrong.isEmpty && t.lost.isEmpty do throw (.userError "a change is not seen")
end Tests.PartReading
