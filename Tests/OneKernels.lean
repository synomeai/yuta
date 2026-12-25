import Surface.Link
import research.M1.Batch

/-! UK-H26: do the two checkers decide alike? The production checker is
`UK2.Env.extend`, `UK2.declareData` and `UK3.survey`; the other one is
`M1.Total`. Both see the environments that `yuta` builds, one declaration at a
time, and then the same declarations with one place changed.

`Built` has no unknown constants. To see what a wider `Built` would decide,
`assumed` states the evidence for the older declarations without a proof, so a
hole counts as a constant of its type. This file finds counterexamples; it
proves nothing. -/
namespace OneKernels
open UK2 UK3 M1.Total
open YutaUsage (Mode Calls)

instance : Inhabited Mode := ⟨.index⟩
deriving instance Inhabited for Binder, Field, Row, Family

axiom assumed (d : Env) : Ready d

/-- Where a check stops; `none` when it accepts. -/
abbrev Stop := Option String

def need {p : Prop} (h : Decidable p) (name : String) (next : p → Stop) : Stop :=
  match h with
  | .isTrue x => next x
  | .isFalse _ => some name

/-- As `need`, but a control run leaves out the condition `skip`: the
comparison must then find a difference. -/
def also {p : Prop} (skip : String) (h : Unit → Decidable p) (name : String) (next : Unit → Stop) : Stop :=
  if skip == name then next () else need (h ()) name fun _ => next ()

/-- `globalR`, with unknown constants and with laws that nothing counts. -/
def stepM1 (skip : String) (free : String → Bool) (d : Env) (e : Entry) : Stop :=
  let v := assumed d
  if skip != "name" && d.globals.any (·.name == e.name) then some "name" else
  if skip != "scope" && !fixedAt 0 e.binding.ty then some "scope" else
  need (typeR v e.binding.ty) "type" fun ty =>
  also skip (fun _ => shareR v [] e.binding) "share" fun _ =>
  also skip (fun _ => Real.existsR (allowR v [] false e.binding.ty)) "type use" fun _ =>
  if skip != "free law" && !free e.name && (mentions free e.binding.ty ||
      (match e.source with | .definition t => mentions free t | _ => false)) then some "free law" else
  match e.source with
  | .definition t =>
    also skip (fun _ => against v.toBasis .nil ty (M1.Total.infer v.toBasis v.schema .nil t)) "body type" fun _ =>
    if free e.name || skip == "capture" then need (Real.existsR (allowR v [] (!free e.name) t)) "body use" fun _ => none
    else need (captureR v t) "body use" fun _ => none
  | _ => none

def said : E α → Stop
  | .ok _ => none
  | .error m => some m

def stepUK (free : String → Bool) (d : Env) (e : Entry) : Stop :=
  match surveyOne free d e with
  | .error m => some m
  | .ok _ => if fixedAt 0 e.binding.ty then none else some "unbound declaration variable"

abbrev Fam := String × Bool × Family

def famUK (d : Env) (x : Fam) : Stop :=
  let (k,b,f) := x
  match if b then declareData d k f else declare d k f with
  | .error m => some m
  | .ok _ => if familyScoped k f then none else some "unbound declaration variable"

def famM1 (p : Checked) (x : Fam) : Stop :=
  let (k,b,f) := x
  if (addFamily p k b f).isSome then none else some "family"

/-- `Request.check` without checking the environment again. -/
def askUK (d : Env) (q : Request) (t : Expr) : Stop := said do
  let mut g : Ctx := []
  for b in q.ctx.reverse do
    discard <| sortLevel (← UK2.infer d limit false g b.ty).ty
    b.validate d.data
    g := b::g
  discard <| sortLevel (← UK2.infer d limit false g q.expected).ty
  let p ← UK2.infer d limit true q.ctx t
  UK2.same p.ty q.expected
  let frame := resources d q.ctx
  unless (List.finRange frame.length).all fun i => decide (YutaUsage.Fits (frame.get i).mode (p.use i.val)) do
    throw "binder usage"

def askM1 (skip : String) (d : Env) (q : Request) (t : Expr) : Stop :=
  if skip == "budget" then need (Real.existsR (factorR (assumed d) q.ctx q.expected t)) "request" fun _ => none else
  need (decideRequest (assumed d) q t) "request" fun _ => none

/-! Changing one place. -/

abbrev R := StateM StdGen
def pick (n : Nat) : R Nat := modifyGet fun g => let (x,g) := randNat g 0 (n-1); (x,g)
def oneOf [Inhabited α] (xs : List α) : R α := return xs[← pick xs.length]!

def modes : List Mode := [.index,.pass .linear,.pass .erased,.pass .reuse,.pass .ghostReuse]

partial def size : Expr → Nat
  | .pi _ _ a t | .lam _ _ a t | .sigma _ _ a t | .app a t => 1 + size a + size t
  | .pack a b c | .split a b c => 1 + size a + size b + size c
  | .fam _ xs | .intro _ _ xs => 1 + (xs.map size).sum
  | .elim _ _ m bs x => 1 + size m + (bs.map size).sum + size x
  | _ => 1

partial def subterms (t : Expr) : List Expr :=
  t :: match t with
  | .pi _ _ a t | .lam _ _ a t | .sigma _ _ a t | .app a t => subterms a ++ subterms t
  | .pack a b c | .split a b c => subterms a ++ subterms b ++ subterms c
  | .fam _ xs | .intro _ _ xs => xs.flatMap subterms
  | .elim _ _ m bs x => subterms m ++ bs.flatMap subterms ++ subterms x
  | _ => []

def swapAt (xs : List α) (i j : Nat) : List α :=
  match xs[i]?,xs[j]? with
  | some a,some b => (xs.set i b).set j a
  | _,_ => xs

/-- Change this node, but none below it. `pool` has terms to put here. -/
def bend (pool : Array Expr) (names : List String) (depth : Nat) (t : Expr) : R Expr := do
  let other : R Expr := do
    match ← pick 3 with
    | 0 => return .var (← pick (depth+1))
    | 1 => return pool[← pick pool.size]!
    | _ => if names.isEmpty then return .univ 0 else return .global (← oneOf names)
  if (← pick 4) == 0 then return ← other
  match t with
  | .univ l => return .univ (if (← pick 2) == 0 then l+1 else l-1)
  | .var i => return .var (← oneOf [i+1,i-1,← pick (depth+1)])
  | .pi k b a e => match ← pick 4 with
    | 0 => return .pi (if k matches .once then .many else .once) b a e
    | 1 => return .lam k b a e
    | _ => return .pi k (← oneOf modes) a e
  | .lam k b a e => match ← pick 4 with
    | 0 => return .lam (if k matches .once then .many else .once) b a e
    | 1 => return subst [← other] e
    | _ => return .lam k (← oneOf modes) a e
  | .sigma b c a e => if (← pick 2) == 0 then return .sigma (← oneOf modes) c a e else return .sigma b (← oneOf modes) a e
  | .app f x => match ← pick 4 with
    | 0 => return f
    | 1 => return .app x f
    | 2 => return .app t x
    | _ => return .app f (← other)
  | .pack s x y => match ← pick 4 with
    | 0 => return .pack s y x
    | 1 => return .pack s x x
    | 2 => return .pack s y y
    | _ => return x
  | .split x m e => match ← pick 3 with
    | 0 => return .split x e m
    | 1 => return .split x m (subst [.var 1,.var 0] (lift 2 e))
    | _ => return x
  | .global _ => other
  | .fam k xs => if xs.isEmpty then other else
    match ← pick 3 with
    | 0 => return .fam k (swapAt xs (← pick xs.length) (← pick xs.length))
    | 1 => return .fam k (xs.eraseIdx (← pick xs.length))
    | _ => return .fam k (xs.set (← pick xs.length) (← other))
  | .intro k j xs => match ← pick 5 with
    | 0 => return .intro k (j+1) xs
    | 1 => return .intro k (j-1) xs
    | 2 => return .intro k j (swapAt xs (← pick (xs.length+1)) (← pick (xs.length+1)))
    | 3 => return .intro k j (xs.eraseIdx (← pick (xs.length+1)))
    | _ => return .intro k j (xs.set (← pick (xs.length+1)) (← other))
  | .elim k p m bs x => match ← pick 5 with
    | 0 => return .elim k p m (swapAt bs (← pick (bs.length+1)) (← pick (bs.length+1))) x
    | 1 =>
      let i ← pick (p.length+1)
      let row := p[i]?.getD []
      let j ← pick (row.length+1)
      return .elim k (p.set i (row.set j (!(row[j]?.getD false)))) m bs x
    | 2 => return .elim k p m (bs.eraseIdx (← pick (bs.length+1))) x
    | 3 => return .elim k p m (bs.set (← pick (bs.length+1)) (← other)) x
    | _ => return .elim k p m bs (← other)

/-- Bend the node with number `n`, counting from the root. -/
partial def bendAt (pool : Array Expr) (names : List String) (n depth : Nat) (t : Expr) : R Expr := do
  if n == 0 then return ← bend pool names depth t
  let many := fun (xs : List Expr) (n : Nat) => do
    let mut left := n
    let mut out := []
    let mut done := false
    for x in xs do
      if !done && left < size x then out := out ++ [← bendAt pool names left depth x]; done := true
      else
        out := out ++ [x]
        unless done do left := left - size x
    return out
  let two := fun (a e : Expr) (d : Nat) => do
    if n-1 < size a then return (← bendAt pool names (n-1) depth a,e)
    else return (a,← bendAt pool names (n-1-size a) (depth+d) e)
  match t with
  | .pi k b a e => let (a,e) ← two a e 1; return .pi k b a e
  | .lam k b a e => let (a,e) ← two a e 1; return .lam k b a e
  | .sigma b c a e => let (a,e) ← two a e 1; return .sigma b c a e
  | .app a e => let (a,e) ← two a e 0; return .app a e
  | .pack a x y => match ← many [a,x,y] (n-1) with | [a,x,y] => return .pack a x y | _ => return t
  | .split x m e =>
    if n-1 < size x then return .split (← bendAt pool names (n-1) depth x) m e
    let n := n-1-size x
    if n < size m then return .split x (← bendAt pool names n (depth+1) m) e
    return .split x m (← bendAt pool names (n-size m) (depth+2) e)
  | .fam k xs => return .fam k (← many xs (n-1))
  | .intro k j xs => return .intro k j (← many xs (n-1))
  | .elim k p m bs x => match ← many (m::x::bs) (n-1) with
    | m::x::bs => return .elim k p m bs x
    | _ => return t
  | _ => return t

def change (pool : Array Expr) (names : List String) (depth : Nat) (t : Expr) : R Expr := do
  bendAt pool names (← pick (size t)) depth t

/-- The same new mode or call for the parameter `n` of a type and of its body,
so that the types still agree and only the counting differs. -/
def both (n : Nat) (k : Calls → Calls) (m : Mode) : Expr → Expr → Expr × Expr
  | .pi c b a e,.lam c' b' a' e' => match n with
    | 0 => (.pi (k c) m a e,.lam (k c') m a' e')
    | n+1 => let (e,e') := both n k m e e'; (.pi c b a e,.lam c' b' a' e')
  | a,t => (a,t)

def arity : Expr → Expr → Nat
  | .pi _ _ _ e,.lam _ _ _ e' => arity e e' + 1
  | _,_ => 0

def flip : Calls → Calls | .once => .many | .many => .once

def changeEntry (pool : Array Expr) (names : List String) (e : Entry) : R Entry := do
  let .definition t := e.source | do
    if (← pick 3) == 0 then return {e with binding.mode := ← oneOf modes}
    return {e with binding.ty := ← change pool names 0 e.binding.ty}
  match ← pick 8 with
  | 0 => return {e with binding.mode := ← oneOf modes}
  | 1 => return {e with binding.ty := ← change pool names 0 e.binding.ty}
  | 2 | 3 =>
    let n := arity e.binding.ty t
    if n == 0 then return {e with binding.mode := ← oneOf modes}
    let keep := (← pick 2) == 0
    let (a,t) := both (← pick n) (if keep then id else flip) (← oneOf modes) e.binding.ty t
    return {e with binding.ty := a, source := .definition t}
  | _ => return {e with source := .definition (← change pool names 0 t)}

def changeField (pool : Array Expr) (k : String) (depth : Nat) (f : Field) : R Field := do
  match f with
  | .stored b => match ← pick 4 with
    | 0 => return .stored {b with ty := ← change pool [] depth b.ty}
    | 1 => return .child b.mode []
    | 2 => return .stored {b with ty := .pi .many .index b.ty (.fam k [])}
    | _ => return .stored {b with mode := ← oneOf modes}
  | .child m ix => match ← pick 4 with
    | 0 => return .stored ⟨m,.fam k ix⟩
    | 1 => if ix.isEmpty then return .child m [.var 0] else return .child m (ix.set 0 (← change pool [] depth ix[0]!))
    | _ => return .child (← oneOf modes) ix

def changeFam (pool : Array Expr) (x : Fam) : R Fam := do
  let (k,b,f) := x
  if f.rows.isEmpty then
    if f.indices.isEmpty then return (k,b,{f with indices := [pool[← pick pool.size]!]})
    return (k,b,{f with indices := f.indices.set 0 (← change pool [] 0 f.indices[0]!)})
  let i ← pick f.rows.length
  let r := f.rows[i]!
  let put := fun (r : Row) => (k,b,{f with rows := f.rows.set i r})
  match ← pick 8 with
  | 0 => return (k,!b,f)
  | 1 =>
    if f.indices.isEmpty then return (k,!b,f)
    let j ← pick f.indices.length
    return (k,b,{f with indices := f.indices.set j (← change pool [] j f.indices[j]!)})
  | 2 =>
    if r.result.isEmpty then return put {r with result := [.var 0]}
    let j ← pick r.result.length
    return put {r with result := r.result.set j (← change pool [] r.fields.length r.result[j]!)}
  | 3 => return put {r with fields := swapAt r.fields (← pick (r.fields.length+1)) (← pick (r.fields.length+1))}
  | _ =>
    if r.fields.isEmpty then return put {r with fields := [.stored ⟨← oneOf modes,pool[← pick pool.size]!⟩]}
    let j ← pick r.fields.length
    return put {r with fields := r.fields.set j (← changeField pool k j r.fields[j]!)}

/-- The body of a definition under its first `n` parameters. -/
def peel : Nat → Ctx → Expr → Expr → Request × Expr
  | n+1,g,.pi _ b a e,.lam _ _ _ t => peel n (⟨b,a⟩::g) e t
  | _,g,a,t => (⟨g,a⟩,t)

def changeAsk (pool : Array Expr) (names : List String) (q : Request) (t : Expr) : R (Request × Expr) := do
  let n := q.ctx.length
  match ← pick 6 with
  | 0 | 1 =>
    if n == 0 then return (q,← change pool names n t)
    let i ← pick n
    return ({q with ctx := q.ctx.set i {q.ctx[i]! with mode := ← oneOf modes}},t)
  | 2 =>
    if n == 0 then return ({q with expected := ← change pool names n q.expected},t)
    let i ← pick n
    return ({q with ctx := q.ctx.set i {q.ctx[i]! with ty := ← change pool names (n-1-i) q.ctx[i]!.ty}},t)
  | 3 => return ({q with expected := ← change pool names n q.expected},t)
  | _ => return (q,← change pool names n t)

/-! Counting. -/

structure Tally where
  same : Nat := 0
  accepted : Nat := 0
  timeout : Nat := 0
  split : Nat := 0
  uk : Nat := 0
  m1 : Nat := 0
  why : List ((String × String) × Nat) := []
  deriving Inhabited

def head (s : String) : String :=
  if s.startsWith "type mismatch" then "type mismatch" else if s.startsWith "unknown family" then "unknown family" else s

def Tally.show (t : Tally) : String :=
  s!"same {t.same} (accepted {t.accepted}), timeouts {t.timeout}, split {t.split}, uk {t.uk/1000000}ms, m1 {t.m1/1000000}ms"

abbrev Tallies := List (String × Tally)

def judge (ref : IO.Ref Tallies) (kind : String) (whole : Bool) (uk m1 : Unit → Stop) (what : Unit → String) : IO Bool := do
  let t0 ← IO.monoNanosNow
  let a ← IO.lazyPure uk
  -- Force the answers inside the measurement.
  if a == some "" then IO.println ""
  let t1 ← IO.monoNanosNow
  let b ← IO.lazyPure m1
  if b == some "" then IO.println ""
  let t2 ← IO.monoNanosNow
  let old := ((← ref.get).lookup kind).getD {}
  let mut t := {old with uk := old.uk+(t1-t0), m1 := old.m1+(t2-t1)}
  let out := a == some checkingExhausted || a == some conversionExhausted
  if out then t := {t with timeout := t.timeout+1}
  else if a.isNone == b.isNone then
    t := {t with same := t.same+1, accepted := t.accepted + (if a.isNone then 1 else 0)}
    let key := (head (a.getD "accepted"),b.getD "accepted")
    t := {t with why := (key,(t.why.lookup key).getD 0 + 1)::t.why.filter (·.1 != key)}
  else
    t := {t with split := t.split+1}
    if t.split ≤ 5 || whole then IO.println s!"SPLIT {kind}: uk {(a.map head).getD "accepts"}, m1 {b.getD "accepts"}\n{what ()}"
  if t2-t0 > 5000000000 then IO.println s!"SLOW {kind}: uk {(t1-t0)/1000000}ms m1 {(t2-t1)/1000000}ms"
  ref.modify fun r => (kind,t)::r.filter (·.1 != kind)
  return a.isNone && b.isNone

def showEntry (e : Entry) : String := s!"  {e.name} [{repr e.binding.mode}] : {repr e.binding.ty}\n  := {match e.source with | .definition t => toString (repr t) | _ => "unknown"}"

deriving instance Repr for Field, Row, Family

def spin (gen : IO.Ref StdGen) (x : R α) : IO α := do
  let (a,g) := x.run (← gen.get)
  gen.set g
  return a

/-- Compare on one environment. `n` changed copies are made of each declaration. -/
def compareEnv (skip : String) (ref : IO.Ref Tallies) (gen : IO.Ref StdGen) (label : String) (free : String → Bool) (d : Env) (n : Nat) : IO Unit := do
  let mut p : Checked := M1.Total.empty
  let mut pool : Array Expr := #[.univ 0]
  for f in d.families.reverse do
    let _ ← judge ref "family" true (fun _ => famUK p.val f) (fun _ => famM1 p f) fun _ => s!"{label} {f.1}\n{repr f.2.2}"
    for _ in List.range n do
      let g ← spin gen (changeFam pool f)
      if g != f then
        let _ ← judge ref "family*" false (fun _ => famUK p.val g) (fun _ => famM1 p g) fun _ => s!"{label} {g.1} {g.2.1}\n{repr g.2.2}"
    let some q := addFamily p f.1 f.2.1 f.2.2 | return
    p := q
    if f.2.2.indices.isEmpty then pool := pool.push (.fam f.1 [])
    for (r,j) in f.2.2.rows.zipIdx do if r.fields.isEmpty then pool := pool.push (.intro f.1 j [])
  let mut now := p.val
  for e in d.globals.reverse do
    let base := now
    let names := base.globals.map (·.name)
    let kind := match e.source with
      | .definition _ => if free e.name then "law, uncounted" else "definition"
      | _ => "unknown"
    let ok ← judge ref kind true (fun _ => stepUK free base e) (fun _ => stepM1 skip free base e) fun _ => s!"{label}\n{showEntry e}"
    let parts := match e.source with | .definition t => (subterms t).toArray | _ => #[]
    let terms := pool ++ parts
    let n := if (parts.size) ≤ 400 then n else 0
    for _ in List.range n do
      let g ← spin gen (changeEntry terms names e)
      if g != e then
        let _ ← judge ref (kind ++ "*") false (fun _ => stepUK free base g) (fun _ => stepM1 skip free base g) fun _ => s!"{label}\n{showEntry g}"
    if let .definition t := e.source then
      unless free e.name do
        for i in List.range (arity e.binding.ty t + 1) do
          if n == 0 then break
          let (q,t) := peel i [] e.binding.ty t
          let show_ := fun (q : Request) (t : Expr) => s!"{label} {e.name}\n  ctx {repr q.ctx}\n  ⊢ {repr t}\n  : {repr q.expected}"
          let _ ← judge ref "request" true (fun _ => askUK base q t) (fun _ => askM1 skip base q t) fun _ => show_ q t
          for _ in List.range n do
            let (r,u) ← spin gen (changeAsk terms names q t)
            let _ ← judge ref "request*" false (fun _ => askUK base r u) (fun _ => askM1 skip base r u) fun _ => show_ r u
    unless ok do return
    now := pushGlobal now e
    if n == 0 then continue
    -- Names of older constants, whatever their mode, and twice the same one.
    for m in modes do
      let old := {e with binding.mode := m}
      unless ← judge ref "alias" false (fun _ => stepUK free base old) (fun _ => stepM1 skip free base old) fun _ => s!"{label}\n{showEntry old}" do continue
      let here := pushGlobal base old
      let x := Expr.global e.name
      let a := e.binding.ty
      let two := Expr.sigma m m a (lift 1 a)
      let tries : List (Expr × Expr) := [(a,x),(two,.pack two x x),
        (.pi .many .index (.univ 0) (lift 1 a),.lam .many .index (.univ 0) x),
        (.pi .once .index (.univ 0) (lift 1 a),.lam .once .index (.univ 0) x)]
      for (ty,t) in tries do
        let _ ← judge ref "alias" false (fun _ => askUK here ⟨[],ty⟩ t) (fun _ => askM1 skip here ⟨[],ty⟩ t) fun _ => s!"{label} request\n  {repr t}\n{showEntry old}"
        for k in modes do
          for name in ["it",e.name] do
            let new : Entry := ⟨name,⟨k,ty⟩,.definition t⟩
            let _ ← judge ref "alias" false (fun _ => stepUK free here new) (fun _ => stepM1 skip free here new) fun _ => s!"{label}\n{showEntry new}\n{showEntry old}"

axiom formed (d : Env) (g : Ctx) : Formed d g

/-- What `allowR` asks again although the types are known: at each
application, pair and `split`, the type of the head (`heads`) and whether the
whole context is well formed (`contexts`). Both in nanoseconds. -/
partial def again (d : Env) (heads contexts : IO.Ref Nat) (g : Ctx) (t : Expr) : IO Unit := do
  let v := assumed d
  let go := again d heads contexts
  let head := fun (x : Expr) => do
    let t0 ← IO.monoNanosNow
    let ok ← IO.lazyPure fun _ => (contextOK v.toBasis v.schema g).decide
    unless ok do IO.println "context"
    let t1 ← IO.monoNanosNow
    let a ← IO.lazyPure fun _ => match M1.Total.infer v.toBasis v.schema (formed d g) x with | .yes a .. => some a | .no _ => none
    if a.isNone then IO.println "head"
    let t2 ← IO.monoNanosNow
    contexts.modify (· + (t1-t0))
    heads.modify (· + (t2-t1))
    return a.getD x
  let shared := fun (m : Mode) (a : Expr) => do
    if m == .pass .reuse || m == .pass .ghostReuse then discard <| head a
  match t with
  | .app f x => discard <| head f; go g f; go g x
  | .pack s x y => discard <| head s; go g s; go g x; go g y
  | .split x m e =>
    let ty ← head x
    go g x
    if let .ok (.sigma b c a u) := compute ty then
      go (.index ty::g) m
      go (⟨c,u⟩::⟨b,a⟩::g) e
  | .pi _ b a e | .lam _ b a e => shared b a; go g a; go (⟨b,a⟩::g) e
  | .sigma b _ a e => shared b a; go g a; go (⟨b,a⟩::g) e
  | .fam _ xs | .intro _ _ xs => for x in xs do go g x
  | .elim _ _ m bs x => go g m; for b in bs do go g b
                        go g x
  | _ => return

/-- Where `M1.Total` spends its time: the types, then the uses. -/
def profile (free : String → Bool) (d : Env) : IO Unit := do
  let mut now := {d with globals := []}
  for e in d.globals.reverse do
    if let .definition t := e.source then
      let v := assumed now
      let clock := fun (f : Unit → Bool) => do
        let t0 ← IO.monoNanosNow
        let b ← IO.lazyPure f
        let t1 ← IO.monoNanosNow
        return ((if b then "" else "refused after ") ++ s!"{(t1-t0)/1000}us")
      let base := now
      let uk ← clock fun _ => (stepUK free base e).isNone
      IO.print s!"{e.name} size {size t}: uk {uk}"
      (← IO.getStdout).flush
      let ty ← clock fun _ => match M1.Total.infer v.toBasis v.schema .nil t with | .yes .. => true | .no _ => false
      IO.print s!", m1 types {ty}"
      (← IO.getStdout).flush
      let use ← clock fun _ => (allowR v [] (!free e.name) t).run.isSome
      let heads ← IO.mkRef 0
      let contexts ← IO.mkRef 0
      if size t > 300 then again now heads contexts [] t
      IO.println s!", m1 uses {use} (again: heads {(← heads.get)/1000}us, contexts {(← contexts.get)/1000}us)"
      (← IO.getStdout).flush
    now := pushGlobal now e

/-- The environments of one program: each part, each generic trial, and the
linked result. -/
def environments (all : List Surface.Module) : Except String (List (String × List String × Env)) := do
  let parts ← Surface.splitParts all
  let one := fun (name : String) (w : Surface.World) => (name,w.lawOnly,w.revealed)
  let mut out := parts.flatMap fun p =>
    one s!"part {p.spec.getD "-"}" p.world :: p.trials.map fun (k,w) => one s!"trial {k}" w
  if let .ok b := Surface.build all then
    if parts.any (·.spec.isSome) && b.owed.isEmpty then out := out ++ [one "linked" b.world]
  return out

def main (args : List String) : IO Unit := do
  let n :: seed :: dirs := args | throw (IO.userError "usage: one-kernels (CHANGES | profile) SEED [skip=CONDITION] DIR ...")
  let (skip,dirs) := match dirs with
    | x::xs => if x.startsWith "skip=" then ((x.drop 5).toString,xs) else ("",dirs)
    | [] => ("",[])
  let ref ← IO.mkRef ([] : Tallies)
  let gen ← IO.mkRef (mkStdGen seed.toNat!)
  let mut seen : List (List String × Env) := []
  let mut kinds : List (String × Nat) := []
  let add := fun (k : String) (xs : List (String × Nat)) => (k,(xs.lookup k).getD 0 + 1)::xs.filter (·.1 != k)
  for dir in dirs do
    let files : Array String := ((← System.FilePath.readDir dir).map (·.path.toString)).qsort fun a b => decide (a < b)
    let mods ← files.toList.mapM fun (p : String) => do return ((← IO.FS.readFile p,p) : String × String)
    match (mods.mapM fun ((s,p) : String × String) => Surface.parse p s) with
    | .error _ => kinds := add "not parsed" kinds
    | .ok ms => match environments ms.flatten with
      | .error _ => kinds := add "stopped before the kernel" kinds
      | .ok envs =>
        for (name,laws,d) in envs do
          if seen.contains (laws,d) then kinds := add "seen before" kinds; continue
          seen := (laws,d)::seen
          if n == "profile" then
            IO.println s!"{dir} {name}"
            profile (laws.contains ·) d
            continue
          let label := s!"{dir} {name}"
          let free := (laws.contains ·)
          let holes := d.globals.any fun e => !(e.source matches .definition _)
          let kind := (if holes then "with unknowns" else "closed") ++ if d.globals.any (free ·.name) then ", uncounted laws" else ""
          kinds := add kind kinds
          -- The entry points themselves, each from an empty environment.
          let _ ← judge ref s!"whole: {kind}" (!holes) (fun _ => said (survey free d))
            (fun _ => if M1.Total.audit d then none else some "audit") fun _ => label
          compareEnv skip ref gen label free d n.toNat!
  IO.println s!"environments: {kinds}"
  for (k,t) in (← ref.get).reverse do
    IO.println s!"{k}: {t.show}"
    for ((a,b),m) in t.why do IO.println s!"    {m}  {a} / {b}"

end OneKernels

def main := OneKernels.main
