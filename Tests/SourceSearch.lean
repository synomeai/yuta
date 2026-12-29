import Tests.SourceMeaning

/-! Programs made at random from few names, so that they hide each other, with
nested and overlapping patterns, inner functions and recursion. Each accepted
one must compute what `Surface.Meaning` says. -/
namespace Tests.SourceSearch
open Surface

inductive Kind where
  | n | b | l | pair (x y : Kind) | fn (x y : Kind)
  /-- The hidden type of a Spec, and the same type where it is filled. -/
  | h | open_
  /-- A type parameter, and a list of values of a type. -/
  | t | p (x : Kind)
  deriving BEq, Inhabited

def Kind.text : Kind → String
  | .n => "N" | .b => "B" | .l => "L"
  | .pair x y => s!"({x.text}, {y.text})"
  | .fn x y => s!"({x.text} -> {y.text})"
  | .h | .open_ => "H" | .t => "Any" | .p x => s!"P[{x.text}]"

def Kind.map (f : Kind → Option Kind) (k : Kind) : Kind := match f k with
  | some x => x
  | none => match k with
    | .pair x y => .pair (x.map f) (y.map f)
    | .fn x y => .fn (x.map f) (y.map f)
    | .p x => .p (x.map f)
    | k => k

abbrev G := StateM StdGen

def pick [Inhabited α] (xs : List α) : G α := do
  let g ← get
  let (i,g) := randNat g 0 (xs.length-1)
  set g
  return xs[i]?.getD default

def chance (k : Nat) : G Bool := return (← pick (List.range k)) == 0

/-- A name in scope, and whether it is a part of the value that the function
takes apart. -/
structure Known where
  name : String
  kind : Kind
  small : Bool := false
  deriving Inhabited

structure Fun where
  name : String
  params : List Kind
  out : Kind
  deriving Inhabited

def pool : List String := ["a","b","c","d"]

/-- What a name means here: the first of that name. -/
def seen (g : List Known) : List Known :=
  g.zipIdx.filterMap fun (k,i) => if (g.take i).any (·.name == k.name) then none else some k

def fields : Kind → List (String × List Kind)
  | .n => [("Z",[]),("S",[.n])]
  | .b => [("T",[]),("F",[])]
  | .l => [("E",[]),("C",[.n,.l])]
  | .open_ => [("K",[.n,.b]),("J",[.l]),("I",[.b,.open_])]
  | .p x => [("O",[]),("W",[x,.p x])]
  | _ => []

/-- `inner` says that the parts of this value are smaller than the first parameter. -/
partial def pattern (depth : Nat) (k : Kind) (small inner : Bool) (free : List String) : G (String × List Known × List String) := do
  if ← chance 6 then return ("_",[],free)
  if (← chance 3) || depth == 0 then
    if let x::_ := free then
      let x ← pick (x::free)
      return (x,[⟨x,k,small⟩],free.erase x)
    return ("_",[],free)
  match k with
  | .pair x y =>
    let (p,a,free) ← pattern (depth-1) x false false free
    let (q,b,free) ← pattern (depth-1) y false false free
    return (s!"({p}, {q})",a++b,free)
  | .fn .. | .h | .t => return ("_",[],free)
  | _ =>
    let (c,ks) ← pick (fields k)
    let (ps,out,free) ← ks.foldlM (fun (ps,out,free) x => do
      let (p,a,free) ← pattern (depth-1) x (inner && x == k) (inner && x == k) free
      return (ps ++ [p],out++a,free)) (([] : List String),([] : List Known),free)
    return (if ks.isEmpty then c else s!"{c}({", ".intercalate ps})",out,free)

mutual
partial def expr (fs : List Fun) (self : List Fun) (g : List Known) (k : Kind) (depth : Nat) : G String := do
  let vars := (seen g).filter (·.kind == k)
  let able := self.filter (·.out == k)
  unless able.isEmpty do
    let f ← pick able
    let small := (seen g).filter fun v => v.small && f.params.head? == some v.kind
    if depth > 0 && !small.isEmpty && !(seen g).any (·.name == f.name) && (← chance 2) then
      let rest ← (f.params.drop 1).mapM fun p => expr fs self g p (depth-1)
      return s!"{f.name}({", ".intercalate ((← pick small).name :: rest)})"
  if !vars.isEmpty && ((← chance 3) || depth == 0) then return (← pick vars).name
  if depth > 0 then
    match ← pick (List.range 7) with
    | 0 | 1 => return ← cases fs self g k depth
    | 2 =>
      let t ← pick [Kind.n,.b,.l,.pair .n .b]
      let x ← pick pool
      return s!"\{ let {x}: {t.text} = {← expr fs self g t (depth-1)}; {← expr fs self (⟨x,t,false⟩::g) k (depth-1)} }"
    | 3 | 4 =>
      let able := fs.filter fun f => f.out == k && !(seen g).any (·.name == f.name)
      unless able.isEmpty do
        let f ← pick able
        return s!"{f.name}({", ".intercalate (← f.params.mapM fun p => expr fs self g p (depth-1))})"
    | 5 =>
      let able := (seen g).filter fun v => match v.kind with | .fn _ y => y == k | _ => false
      unless able.isEmpty do
        let v ← pick able
        let .fn x _ := v.kind | return v.name
        return s!"{v.name}({← expr fs self g x (depth-1)})"
    | _ => pure ()
  match k with
  | .pair x y => return s!"({← expr fs self g x (depth-1)}, {← expr fs self g y (depth-1)})"
  | .fn x y =>
    let v ← pick pool
    return s!"fn({v}) \{ {← expr fs [] (⟨v,x,false⟩::g) y (depth-1)} }"
  | .h => return s!"make({← expr fs [] g .n 0})"
  | .t => return "z"
  | _ =>
    let cs := fields k
    let (c,ks) ← if depth == 0 then pure (cs.head?.getD default) else pick cs
    if ks.isEmpty then return c
    return s!"{c}({", ".intercalate (← ks.mapM fun p => expr fs self g p (depth-1))})"

partial def cases (fs : List Fun) (self : List Fun) (g : List Known) (k : Kind) (depth : Nat) : G String := do
  let able := (seen g).filter fun v => !(v.kind matches .fn .. | .h | .t)
  if able.isEmpty then return ← expr fs self g k (depth-1)
  let v ← pick able
  let w ← pick able
  if ← chance 3 then return s!"match ({v.name}, {w.name}) \{ {← arms fs self g k depth (.pair v.kind w.kind) false false} }"
  return s!"match {v.name} \{ {← arms fs self g k depth v.kind v.small v.small} }"

partial def arms (fs : List Fun) (self : List Fun) (g : List Known) (k : Kind) (depth : Nat) (x : Kind) (small inner : Bool) : G String := do
  let mut out := ""
  for _ in List.range ((← pick [1,2,3])) do
    let (p,vs,_) ← pattern 2 x small inner pool
    out := out ++ s!"{p} => {← expr fs self (vs++g) k (depth-1)}; "
  return out ++ s!"_ => {← expr fs self g k (depth-1)};"
end

def signature (name : String) (first : List Kind) : G Fun := do
  let more ← (List.range (← pick [0,1,2])).mapM fun _ => pick [Kind.n,.b,.l,.pair .n .b,.fn .n .n]
  return ⟨name,(← pick first)::more,← pick [Kind.n,.b,.l,.pair .n .b]⟩

/-- `mates` are the functions that may be called on a part. -/
def function (fs mates : List Fun) (f : Fun) : G String := do
  let name := f.name
  let first := f.params.head?.getD default
  let start ← pick [0,1]
  let names := (pool.drop start ++ pool.take start).take f.params.length
  -- Nothing hides `z`, so a value of an unknown type is always at hand.
  let g := (names.zip f.params).map fun (x,k) => (⟨if k == .t then "z" else x,k,false⟩ : Known)
  let head := s!"fn {name}{if f.params.contains .t then "[Any]" else ""}({", ".intercalate (g.map fun v => s!"{v.name}: {v.kind.text}")}): {f.out.text}"
  let some v := g.head? | return ""
  let body ← if fields first |>.isEmpty then expr fs [] g f.out 3
    else return s!"{head} \{ match {v.name} \{ {← arms fs mates g f.out 3 first false true} } }"
  return s!"{head} \{ {body} }"

/-- Functions of an earlier module are hidden by later ones of the same name.
The last two call each other. -/
def program : G String := do
  let any := [Kind.n,.l,.n,.l,.b,.pair .n .l]
  let mut out := "Spec A { data N { Z; S(N); } data B { T; F; } data L { E; C(N, L); } "
  let f ← signature "f" any
  let g ← signature "g" any
  out := out ++ s!"{← function [] [f] f} {← function [f] [g] g} }\nSpec M \{ use A; "
  let g ← signature "g" any
  let h ← signature "h" any
  out := out ++ s!"{← function [f] [g] g} {← function [f,g] [h] h} "
  let same ← pick [Kind.n,.l]
  let i ← signature "i" [same]
  let j ← signature "j" [same]
  return out ++ s!"{← function [f,g,h] [i,j] i} {← function [f,g,h] [i,j] j} }"

/-- A function with a type parameter, at some types. -/
def uses (f : Fun) (at_ : List Kind) : List Fun :=
  if f.params.contains .t then at_.map fun x =>
    let put := Kind.map fun | .t => some x | _ => none
    ⟨s!"{f.name}[{x.text}]",f.params.map put,put f.out⟩
  else [f]

/-- A hidden type `D` over the hidden type `H`: the Spec's part, what fills it,
and a client that keeps both in a field and matches on it. -/
def dependent : G (String × String × String) := do
  let spec := "data D(s: H); fn mark(s: H): D(s); fn read(s: H, d: D(s)): N;"
  let impl := s!"data D(s: H) \{ D(s: H, N): D(s); } fn mark(s) \{ D(s, {← pick ["Z","S(Z)","match s { K(n, b) => n; J(l) => S(Z); I(b, h) => Z; }"]}) } fn read(s, d) \{ match d \{ D(t, n) => {← pick ["n","S(n)","match t { K(m, b) => m; J(l) => n; I(b, h) => S(n); }"]}; } }"
  let fields ← pick ["s: H, d: D(s), n: N","n: N, s: H, d: D(s)","s: H, d: D(s), t: H, e: D(t), n: N"]
  let names := ", ".intercalate ((fields.splitOn ", ").map fun f => (f.splitOn ":").head!)
  let last := if (fields.splitOn "t: H").length > 1 then ["read(t, e)","match read(s, d) { Z => read(t, e); S(k) => k; }"] else []
  let body ← pick (["read(s, d)","S(read(s, d))","read(s, mark(s))","match n { Z => read(s, d); S(k) => k; }"] ++ last)
  let kept ← pick ["(s, d)","(s, mark(s))"]
  let client := s!"data Box \{ Box({fields}); Both(Box, H); } fn open(b: Box): N \{ match b \{ Box({names}) => {body}; Both(c, h) => {← pick ["S(open(c))","read(h, mark(h))","open(c)"]}; } } fn first(b: Box): (s: H, D(s)) \{ match b \{ Box({names}) => {kept}; Both(c, h) => {← pick ["first(c)","(h, mark(h))"]}; } }"
  return (spec,impl,client)

/-- A Spec with a hidden type, what fills it, and a client. The client and the
functions with a type parameter are checked where the types are unknown, and
compute after the parts are linked. -/
def parts : G String := do
  let plain := [Kind.n,.b,.l,.pair .n .b]
  let every := plain ++ [.h,.p .h,.p .n,.pair .h .n]
  let sign := fun (name : String) (first more outs : List Kind) => do
    let ps ← (List.range (← pick [0,1,2])).mapM fun _ => pick more
    return (⟨name,(← pick first)::ps,← pick outs⟩ : Fun)
  let any := fun (name : String) => do
    let first ← pick [Kind.p .t,.p .t,.n,.l,.p .n]
    let out ← pick [Kind.t,.p .t,.n,.pair .t .n]
    let more ← (List.range (← pick [0,1])).mapM fun _ => pick [Kind.n,.p .t,.fn .t .t,.fn .t .n]
    return (⟨name,first::.t::more,out⟩ : Fun)
  let u ← any "u"
  let v ← any "v"
  let mut out := "Spec A { data N { Z; S(N); } data B { T; F; } data L { E; C(N, L); } data P[Any] { O; W(Any, P[Any]); } "
  let us := uses u [.t,.n,.p .t]
  out := out ++ s!"{← function [] [u] u} {← function us [v] v} }\n"
  let make : Fun := ⟨"make",[.n],.h⟩
  let look ← sign "look" [.h] (plain ++ [.h,.fn .n .n]) plain
  let step ← sign "step" [.h,.h,.l] (plain ++ [.h]) [.h,.h,.pair .h .n]
  let holes := [make,look,step]
  let (over,filled,client) ← dependent
  let head := fun (f : Fun) => s!"fn {f.name}({", ".intercalate (f.params.zipIdx.map fun (k,i) => s!"x{i}: {k.text}")}): {f.out.text};"
  out := out ++ s!"Spec Q \{ use A; data H; {" ".intercalate (holes.map head)} {over} }\n"
  let opened := fun (f : Fun) =>
    let put := Kind.map fun | .h => some .open_ | _ => none
    (⟨f.name,f.params.map put,put f.out⟩ : Fun)
  let tools := (uses u ([Kind.open_,.n])) ++ uses v [.open_,.l]
  out := out ++ "Impl I : Q { data H { K(N, B); J(L); I(B, H); } "
  for (f,i) in (holes.map opened).zipIdx do
    out := out ++ (← function (tools ++ (holes.map opened).take i) [f] f) ++ " "
  let tools := uses u [.h,.n,.pair .h .n,.p .h] ++ uses v [.h,.l] ++ holes
  let f ← sign "f" every every every
  let g ← sign "g" every every every
  let w ← any "w"
  return out ++ s!"{filled} }\nSpec M \{ use A; use Q; {← function tools [f] f} {← function (tools++[f]) [g] g} {← function (tools ++ uses u [.t] ++ uses v [.t]) [w] w} {client} }"

structure Tally where
  made : Nat := 0
  accepted : Nat := 0
  calls : Nat := 0
  laws : Nat := 0
  refused : List (String × String) := []
  wrong : List (String × String) := []

/-- Closed equations about `h`: with its value on the right, and with another.
`refl` must prove the first and not the second. -/
def equations (src : String) (all : List Module) : List (String × Bool) := Id.run do
  let some m := all.find? (·.name == "M") | return []
  let some d := m.items.findSome? (Meaning.fnItem "h") | return []
  let t := Meaning.stated all SourceMeaning.enough m d []
  let rows := (SourceMeaning.calls all 6 3 d.params.length t).getD []
  let made := rows.filterMap fun (vs,_) => do
    let v ← Meaning.applyAt all SourceMeaning.enough (← Meaning.evalAt all SourceMeaning.enough "M" [] (.name {} "h" [])) vs
    return (", ".intercalate (← vs.mapM SourceMeaning.text),← SourceMeaning.text v)
  let some (xs,v) := made[made.length/2]? | return []
  let other := (made.find? (·.2 != v)).map (·.2)
  let whole := fun v => s!"{src}\nSpec P \{ use M; } Proof ByP : P \{ use M; law same: h({xs}) == {v} \{ refl } }"
  return (whole v,true) :: (other.map (whole ·,false)).toList

def holds (src : String) : Bool := Except.isOk do
  let all ← parse "" src
  Reread.everything all (← build all)

def trial (seed : Nat) (holes := false) : String × Except String (Except String SourceMeaning.Tally) := Id.run do
  let src := ((if holes then parts else program).run (mkStdGen seed)).1
  let r := do
    let all ← parse "" src
    let b ← build all
    return (match Reread.everything all b with
      | .error m => .error m
      | .ok _ => .ok (SourceMeaning.suite all b.world 8 4))
  return (src,r)

def main (args : List String) (holes := false) : IO Unit := do
  let count := (args.head?.bind (·.toNat?)).getD 400
  let show_ := args.length > 1
  let tasks ← (List.range 4).mapM fun k => IO.asTask do
    let mut t : Tally := {}
    for i in List.range (count/4) do
      let (src,r) := trial (i*4+k) holes
      t := {t with made := t.made+1}
      match r with
      | .error m => t := {t with refused := (m,src)::t.refused}
      | .ok (.error m) => t := {t with wrong := (m,src)::t.wrong}
      | .ok (.ok s) =>
        t := {t with accepted := t.accepted+1, calls := t.calls+s.same, wrong := (s.wrong.take 1).map (·,src) ++ t.wrong}
        if i % 4 == 0 && !holes then
          for (law,good) in equations src ((Surface.parse "" src).toOption.getD []) do
            if holds law == good then t := {t with laws := t.laws+1}
            else t := {t with wrong := (s!"the equation should be {good}",law)::t.wrong}
    return t
  let ts ← tasks.mapM fun t => do IO.ofExcept t.get
  let sum := fun (f : Tally → Nat) => (ts.map f).foldl (·+·) 0
  let wrong := ts.flatMap (·.wrong)
  IO.println s!"{sum (·.made)} programs, {sum (·.accepted)} accepted, {sum (·.calls)} calls and {sum (·.laws)} equations agree, {wrong.length} differ"
  for (m,src) in wrong.take 5 do IO.println s!"{m}\n{src}\n"
  if show_ then for (m,src) in (ts.flatMap (·.refused)).take 12 do IO.println s!"refused: {m.take 200}\n{src}\n"
  unless wrong.isEmpty do throw (IO.userError "a program means something else")

/-- Every generated function calls itself on both coordinates. The second
source supplies a deliberately wrong, but well-typed, translation: use the
outer predecessor instead of keeping the outer argument in the inner call. -/
def lexProgram : G (String × String × Bool × Bool) := do
  let list ← chance 2
  let reverse ← chance 2
  let (ty,zero,step) := if list then ("L","E","C(x, j)") else ("N","Z","S(j)")
  let params := if reverse then s!"b: N, a: {ty}" else s!"a: {ty}, b: N"
  let call := fun (a b : String) => if reverse then s!"f({b}, {a})" else s!"f({a}, {b})"
  let inc := fun (n : Nat) (v : String) => (List.range n).foldl (fun u _ => s!"S({u})") v
  let base := inc (← pick [0,1,2]) (← pick ["b","Z","S(b)"])
  let reset ← pick (["Z","S(Z)","S(S(Z))"] ++ if list then ["x"] else ["j"])
  let go := inc (← pick [1,2,3]) (call "j" reset)
  let same ← pick ["a",step]
  let depth ← pick [1,1,2]
  let extra ← pick [0,1,2]
  let branch := fun v => inc extra (call v "k")
  let middle := if depth == 2 then s!"S(Z) => {go}; " else ""
  let src := fun v =>
    s!"Spec M \{ data N \{ Z; S(N); } data L \{ E; C(N, L); }
      fn f({params}): N \{ match a \{ {zero} => {base}; {step} => match b \{
        Z => {go}; {middle}{inc depth "k"} => {branch v}; }; } } }"
  return (src same,src "j",list,depth == 2)

/-- Keep the source fixed for both independent readers. Neither a skipped
comparison nor rejection of the mutant by the kernel counts as detection. -/
def lexSearch (count : Nat) (broken : Bool) : IO Unit := do
  let mut calls := 0
  let mut wrong := 0
  let mut noticed := 0
  let mut g := mkStdGen 1
  let mut lists := 0
  let mut deep := 0
  for i in List.range count do
    let ((src,other,list,two),next) := lexProgram.run g
    g := next
    if list then lists := lists+1
    if two then deep := deep+1
    let all ← IO.ofExcept (parse "" src)
    let b ← IO.ofExcept (build (← IO.ofExcept (parse "" (if broken then other else src))))
    let compared := Reread.everything all b
    let s := SourceMeaning.suite all b.world 8 4
    calls := calls + s.same + s.wrong.length
    wrong := wrong + s.wrong.length
    if !compared.isOk then noticed := noticed + 1
    unless s.skipped.isEmpty && s.same + s.wrong.length == (if list then 24 else 16) &&
        compared.isOk == !broken && s.wrong.isEmpty == !broken do
      throw (IO.userError s!"lex #{i}: {src}\n{repr compared}\n{s.wrong}, skipped {s.skipped}")
  IO.println s!"lex (broken={broken}): {count} generated, {count} accepted ({lists} lists, {deep} deep), {calls} calls, {wrong} differ, {noticed} programs flagged by reread"

/-- Every generated function opens a known nonempty tail, sometimes twice.
The mutant returns another field of the same type and keeps the same tail. -/
def nestedProgram : G (String × String × Bool × Bool) := do
  let linear ← chance 2
  let deep ← chance 2
  let depth := if deep then 3 else 2
  let (z,s) ← pick [("Z","S"),("Leaf","Fork")]
  let (e,c) ← pick [("E","C"),("Nil","Cons")]
  let decl := if linear then "type" else "data"
  let names ← pick [["x","y","z"],["z","x","y"],["y","z","x"]]
  let fields := names.take depth
  let pat := fields.zipIdx.foldr (fun (x,i) t => s!"{c}(m{i}, {x}, {t})") "r"
  let len := fields.foldl (fun t _ => s!"{s}({t})") "n"
  let i ← pick (List.range depth)
  let flip ← chance 2
  let src := fun x =>
    let bit := if flip then s!"match {x} \{ T => F; F => T; }" else x
    s!"Spec M \{ data I \{ {z}; {s}(I); } data B \{ T; F; }
      {decl} V(n: I) \{ {e}: V({z}); {c}(index n: I, B, V(n)): V({s}(n)); }
      fn f(index n: I, v: V({len})): (B, V(n)) \{ match v \{ {pat} => ({bit}, r); } } }"
  return (src fields[i]!,src fields[(i+1)%depth]!,linear,deep)

def nestedSearch (count : Nat) (broken : Bool) : IO Unit := do
  let mut g := mkStdGen 1
  let mut (linear,deep,calls,wrong,noticed) := (0,0,0,0,0)
  for i in List.range count do
    let ((src,other,once,three),next) := nestedProgram.run g
    g := next
    if once then linear := linear+1
    if three then deep := deep+1
    let all ← IO.ofExcept (parse "" src)
    let b ← IO.ofExcept (build (← IO.ofExcept (parse "" (if broken then other else src))))
    let compared := Reread.everything all b
    let t := SourceMeaning.suite all b.world 8 4
    let n := t.same + t.wrong.length
    calls := calls + n
    wrong := wrong + t.wrong.length
    if !compared.isOk then noticed := noticed+1
    unless n > 0 && t.skipped.isEmpty && compared.isOk == !broken && t.wrong.isEmpty == !broken &&
        t.wrong.all (·.contains ": source ") do
      throw (IO.userError s!"nested #{i}: {src}\n{repr compared}\n{n} calls, {t.wrong}, skipped {t.skipped}")
  IO.println s!"nested (broken={broken}): {count} generated, {count} accepted ({linear} linear, {deep} three levels), {calls} calls, {wrong} differ, {noticed} programs flagged by reread"

end Tests.SourceSearch
