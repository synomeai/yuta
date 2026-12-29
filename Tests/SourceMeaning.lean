import Tests.SourceProof.Meaning
import Yuta.Surface.Reread

/-! Run the written syntax by `Surface.Meaning` and the translated terms by the
kernel, on the same small inputs, and hold every law against its meaning. The
kernel's side is the accepted term over the accepted entries. The two share the
parser and nothing else. -/
namespace Tests.SourceMeaning
open Surface Meaning

/-- The nesting that is enough for every type and every small run here. -/
def enough : Nat := 400

def agree : Nat → Val → Val → Bool
  | n+1,.con c xs,.con d ys => c == d && xs.length == ys.length && (xs.zip ys).all fun (x,y) => agree n x y
  | n+1,.pair a b,.pair x y => agree n a x && agree n b y
  | _,.proof,.proof => true
  | _,_,_ => false

def declared (all : List Module) (m x : String) : Option DataDecl := do
  (← all.find? (·.name == m)).items.findSome? (dataItem x)

/-- Small values of a type, at most `n` constructors deep. `none` when the
type has values that a finite list cannot stand for. -/
def samples (all : List Module) (most : Nat) : Nat → Ty → Option (List Val)
  | 0,_ => some []
  | n+1,t => match t with
    | .eq _ x y => match x enough,y enough with
      | some v,some w => some (if agree enough v w then [.proof] else [])
      | _,_ => none
    | .sigma a b => do
      let xs ← samples all most n a
      let rows ← xs.mapM fun x => do return (← samples all most n (b fun _ => some x)).map (.pair x)
      return rows.flatten.take most
    | .data m x args ix => do
      let d ← declared all m x
      let cs ← d.ctors
      let rows ← cs.mapM fun c => do
        let start : Names := {home := m, types := d.tparams.zip args}
        let step := fun (acc : List (Names × List Val)) (a : Param) => do
          let more ← acc.mapM fun (s,vs) => do
            let t := typeAt all enough s (a.ty.getD default)
            return (← samples all most n t).map fun v => (s.put a.name (fun _ => some v) t,vs ++ [v])
          return more.flatten.take (most*4)
        let made ← c.fields.foldlM step [(start,[])]
        return made.filterMap fun (s,vs) =>
          let here := match c.result with
            | some (.call _ _ rs) => (rs.zip ix).all fun (r,i) => match s.run all r enough,i enough with
              | some v,some w => agree enough v w
              | _,_ => false
            | _ => true
          if here then some (.con c.name vs) else none
      -- One of each constructor before the second of any.
      let width := (rows.map List.length).foldl max 0
      return ((List.range width).flatMap fun i => rows.filterMap (·[i]?)).take most
    | _ => none

partial def text : Val → Option String
  | .con c [] => some c
  | .con c xs => do return c ++ "(" ++ ", ".intercalate (← xs.mapM text) ++ ")"
  | .pair x y => do return s!"({← text x}, {← text y})"
  | .proof => some "refl"
  | .fn .. => none

/-- The kernel's value of a call. Nothing is hidden from this reader. -/
def kernel (w : World) (key : String) (types : List TRef) (inputs : List String) : Err String := do
  let some (e : FnEntry) := w.fns.lookup key | throw "unknown"
  let (f,w) ← w.step (demand {} key types)
  let mut (world,ty,t) := (w,f.ty,UK2.Expr.global f.key)
  let mods := (w.types.map fun (k,_) => (k.splitOn ".").head!).eraseDups
  for src in inputs do
    let .pi _ _ a b ← UK2.compute ty | throw "arity"
    let (x,w') ← world.step (do full (← check {mods := e.scope ++ mods} (← parseTerm src) a))
    (world,ty,t) := (w',UK2.subst [x] b,.app t x)
  -- The source keeps `S(S(0))`, so no value may be shown as a number.
  let types := world.types.map fun (k,d,x) => (k,{d with ctors := d.ctors.map (·.map ({· with adds := none}))},x)
  return {world with readers := none, shapes := .pure [], types, typeBy := ⟨_,rfl⟩}.print [] (← world.env.kernel.read (← world.env.kernel.answer t))

/-- Whether a value belongs to a type. What a function does is not asked. -/
def member (all : List Module) : Nat → Ty → Val → Bool
  | 0,_,_ => false
  | n+1,t,v => match t,v with
    | .pi ..,_ => true
    | .eq a x y,_ => match x enough,y enough with
      | some v,some w => member all n a v && member all n a w && agree enough v w
      | _,_ => false
    | .sigma a b,.pair x y => member all n a x && member all n (b fun _ => some x) y
    | .data m x args ix,.con c vs =>
      match (declared all m x).bind fun d => (d.ctors.getD []).find? (·.name == c) |>.map (d,·) with
      | none => false
      | some (d,c) =>
        let start : Names := {home := m, types := d.tparams.zip args}
        let (s,ok) := (c.fields.zip vs).foldl (init := (start,c.fields.length == vs.length)) fun (s,ok) (a,v) =>
          let t := typeAt all enough s (a.ty.getD default)
          (s.put a.name (fun _ => some v) t,ok && member all n t v)
        ok && match c.result with
          | some (.call _ _ rs) => rs.length == ix.length && (rs.zip ix).all fun (r,i) => match s.run all r enough,i enough with
            | some (.fn ..),some (.fn ..) => true
            | some v,some w => agree enough v w
            | _,_ => false
          | _ => ix.isEmpty
    | _,_ => false

structure Tally where
  same : Nat := 0
  laws : Nat := 0
  skipped : List String := []
  wrong : List String := []

def Tally.add (a b : Tally) : Tally := ⟨a.same+b.same,a.laws+b.laws,a.skipped++b.skipped,a.wrong++b.wrong⟩

/-- Every small choice of the parameters, with the type that is left. -/
def calls (all : List Module) (most deep : Nat) : Nat → Ty → Option (List (List Val × Ty))
  | 0,t => some [([],t)]
  | k+1,.pi a b => do
    let rows ← (← samples all most deep a).mapM fun v => do
      return (← calls all most deep k (b fun _ => some v)).map fun (vs,t) => (v::vs,t)
    -- Take turns, so that no first argument fills the list alone.
    let width := (rows.map List.length).foldl max 0
    return ((List.range width).flatMap fun i => rows.filterMap (·[i]?)).take (most*3)
  | _,_ => none

def pis : Ty → Nat
  | .pi _ b => 1 + pis (b fun _ => none)
  | _ => 0

/-- Whether a proposition without parameters is true, where that can be computed. -/
def true_ (all : List Module) : Nat → Ty → Option Bool
  | n+1,.eq a x y => match x enough,y enough with
    | some v,some w => if !(member all enough a v && member all enough a w) then some false else if agree enough v v && agree enough w w then some (agree enough v w) else
      let _ := n; none
    | _,_ => none
  | n+1,.sigma (.eq a x y) b => do return (← true_ all n (.eq a x y)) && (← true_ all n (b fun _ => some .proof))
  | _,_ => none

/-- A plain type of the program, to put in place of a type parameter. -/
def plain (all : List Module) (home : String) : Option (Ty × TRef) := do
  let (m,d) ← (near all all.length [home]).findSome? fun x => do
    let m ← all.find? (·.name == x)
    return (x,← m.items.findSome? fun
      | .data d => if d.tparams.isEmpty && d.indices.isEmpty && (d.ctors.getD []).length > 1 then some d else none
      | _ => none)
  return (.data m d.name [] [],.mk (m ++ "." ++ d.name) [])

def suite (all : List Module) (w : World) (most deep : Nat) : Tally := Id.run do
  let mut r : Tally := {}
  for m in all do
    for i in m.items do
      let .fn d := i | continue
      let key := s!"{m.name}.{d.name}"
      if d.body.isNone then continue
      let some (a,ref) := if d.tparams.isEmpty then some (.bad,default) else plain all m.name
        | r := {r with skipped := s!"{key}: type parameters" :: r.skipped}; continue
      let t := stated all enough m d (d.tparams.map fun _ => a)
      let some rows := calls all most deep (pis t) t
        | r := {r with skipped := s!"{key}: inputs" :: r.skipped}; continue
      for (vs,rest) in rows do
        if d.law then
          match true_ all 9 rest with
          | some true => r := {r with laws := r.laws+1}
          | some false => r := {r with wrong := s!"{key} is false at {vs.filterMap text}" :: r.wrong}
          | none => r := {r with skipped := s!"{key}: conclusion" :: r.skipped}; break
        else
          let some v := (do applyAt all enough (← evalAt all enough m.name [] (.name {} d.name [])) vs) |
            r := {r with wrong := s!"{key} has no value at {vs.filterMap text}" :: r.wrong}; continue
          unless member all enough rest v do
            r := {r with wrong := s!"{key} has a value of another type at {vs.filterMap text}" :: r.wrong}; continue
          let some out := text v | r := {r with skipped := s!"{key}: result" :: r.skipped}; break
          let some inputs := vs.mapM text | r := {r with skipped := s!"{key}: input text" :: r.skipped}; break
          match kernel w key (d.tparams.map fun _ => ref) inputs with
          | .ok u =>
            if u == out then r := {r with same := r.same+1}
            else r := {r with wrong := s!"{key}{inputs}: source {out}, kernel {u}" :: r.wrong}
          | .error e => r := {r with skipped := s!"{key}{inputs}: {e}" :: r.skipped}; break
  return r

def read (paths : List String) : IO (List Module) := do
  return (← paths.mapM fun p => do IO.ofExcept (parse p (← IO.FS.readFile s!"Examples/{p}.yuta"))).flatten

def programs : List (List String) := [["Words"],["Laws"],["Count"],["Local"],["Nest"],["Large"],["Deep"],["Indexed"],
  ["Pairs"],["Guarded"],["Desk"],["Compiler"],["Box/Spec","Box/Twice","Box/Client"],["Frame/Spec","Frame/Direct"],
  ["Queue/Spec","Queue/Chain","Queue/Client"],["Machine/Spec","Machine/Counter"],["Policy/Spec","Policy/Recent"],
  ["Shelf"],["Sort/Spec","Sort/Direct"]]

/-- Equations where one side does not tell the whole type, and a type indexed by
functions: `At(a)` and `At(b)` are one type, since `a` and `b` compute alike. -/
def readings : String := "Spec Readings { data N { Z; S(N); } data B { T; F; } data P[A] { O; W(A, P[A]); } data Two[A, C] { L(A); R(C); }
  data At(f: N -> N) { Here(index g: N -> N, N): At(g); }
  fn a(x: N): N { x } fn b(y: N): N { y }
  fn move(h: At(a)): At(b) { h } fn there(n: N): At(b) { move(Here(a, n)) }
  fn id(f: P[N -> N]): P[N -> N] { f } fn u[A](p: P[A], z: A): P[A] { W(z, p) } fn left(n: N): Two[N, B] { L(n) }
  fn both(n: N): (P[P[N]], N) { (W(W(n, O), O), n) }
  law one(x: N): u(O, x) == u(O, x); law two(x: N): L(x) == left(x);
  law three(x: N): u(u(O, x), x) == u(W(x, O), x); law four(x: N): (W(u(O, x), O), x) == both(x); }
Proof ByReadings : Readings {  law one(x: N): u(O, x) == u(O, x) { refl } law two(x: N): L(x) == left(x) { refl } law three(x: N): u(u(O, x), x) == u(W(x, O), x) { refl } law four(x: N): (W(u(O, x), O), x) == both(x) { refl } }"

def main (args : List String) : IO Unit := do
  let programs := if args.isEmpty then ["Readings"]::programs else [args]
  let work ← programs.mapM fun ps => return (ps,← IO.asTask do
    let all ← if ps == ["Readings"] then IO.ofExcept (parse "Readings" readings) else read ps
    let b ← IO.ofExcept (build all)
    return suite (← IO.ofExcept (b.world.written all)) b.world 12 4)
  let mut sum : Tally := {}
  for (ps,t) in work do
    let r ← IO.ofExcept t.get
    IO.println s!"{ps.getLast!}: {r.same} calls agree, {r.laws} cases of laws true, {r.wrong.length} wrong, {r.skipped.eraseDups.length} skipped"
    for x in r.wrong.take 4 do IO.println s!"  {x}"
    unless args.isEmpty do for x in r.skipped.eraseDups do IO.println s!"  skipped {x}"
    sum := sum.add r
  IO.println s!"all: {sum.same} calls, {sum.laws} cases of laws, {sum.skipped.eraseDups.length} skipped"
  unless sum.wrong.isEmpty do throw (IO.userError "the source means something else")

end Tests.SourceMeaning
