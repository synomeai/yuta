import Yuta.Kernel.Tables

/-! Can a client tell two implementations of a hidden type apart, when the type
is a variable of the context? The client is a random term over
`S : Type, C : B → Type` and their operations, accepted by the checker of
`OneContext`. `List`, `Hold` and `Eq` take the type as a parameter. Two
implementations related by one relation on their values must then give the same
value. Each control breaks one condition. -/
namespace Tests.ContextHidden
open Yuta.Term Yuta.Term.Expr YutaUsage Yuta.Admission

abbrev many : Mode := .pass .reuse
def N := fam "N" []
def B := fam "B" []
def Q := fam "Q" []
def fn (a b : Expr) := Expr.pi .many many a (lift 1 b)
def once (a b : Expr) := Expr.pi .many lin a (lift 1 b)
def lm (a e : Expr) := Expr.lam .many many a e
def pairTy (a b : Expr) := sigma many many a (lift 1 b)
/-- An arm takes its fields, and is called once. -/
def arm (a e : Expr) := Expr.lam .once many a e
def tag (k : String) (j : Nat) := intro k j []
def List_ (a : Expr) := fam "L" [a]
def Hold (a : Expr) := fam "H" [a]
def Eq (a x y : Expr) := fam "E" [a,x,y]
/-- The hidden types are the oldest entries of a context. -/
def S (g : Ctx) : Expr := .var (g.length-1)
def C (g : Ctx) (b : Expr) : Expr := app (.var (g.length-2)) b

def fams : List (Yuta.Typing.Decl × List Nat) :=
  let par : Field := .stored (.index (univ 0))
  [(⟨"N",0,some [],[],[⟨[],[]⟩,⟨[.child many []],[]⟩]⟩,[]),
   (⟨"B",0,some [],[],[⟨[],[]⟩,⟨[],[]⟩]⟩,[]),
   (⟨"Q",0,some [],[],[⟨[],[]⟩,⟨[],[]⟩,⟨[],[]⟩,⟨[],[]⟩]⟩,[]),
   (⟨"L",1,some [0],[univ 0],[⟨[par],[.var 0]⟩,⟨[par,.stored ⟨lin,.var 0⟩,.child lin [.var 1]],[.var 2]⟩]⟩,[]),
   (⟨"H",1,some [],[univ 0],[⟨[par,.stored ⟨many,fn (.var 0) (.var 0)⟩],[.var 1]⟩]⟩,[0]),
   (⟨"E",1,some [],[univ 0,.var 0,.var 1],[⟨[par,.stored (.index (.var 0))],[.var 1,.var 0,.var 0]⟩]⟩,[])]

def table : Option ((D : Fams) × Log D) := fams.foldlM (fun ⟨_,l⟩ (f,need) =>
  match dataR l.tabled.table.1 f need with
  | .isTrue ok => some ⟨_,l.push f need ok⟩
  | .isFalse _ => none) ⟨_,.nil⟩

/-- The operations, each over the older entries: on `S` a value, a step, a test,
a pair, a walk, a higher-order one, a polymorphic choice, and the law that two
steps give the value back. On `C` a value, a step to the other index and a view. -/
def ops : List (Ctx → Expr) := [S,fun g => fn (S g) (S g),fun g => fn (S g) B,fun g => fn (S g) (pairTy (S g) (S g)),
  fun g => fn N (S g),fun g => fn (fn (S g) (S g)) (fn (S g) (S g)),
  fun g => pi .many .index (univ 0) (fn (fn N (.var 0)) (fn (fn N (.var 0)) (fn (lift 1 (S g)) (.var 0)))),
  fun g => pi .many many (S g) (let up := Expr.var (g.length+1-1-3); Eq (lift 1 (S g)) (app up (app up (.var 0))) (.var 0)),
  fun g => pi .many .index B (C (⟨.index,B⟩::g) (.var 0)),
  fun g => pi .many many B (fn (C (⟨many,B⟩::g) (.var 0)) (C (⟨many,B⟩::g)
    (elim "B" [[],[]] (.lam .many .index B B) [tag "B" 1,tag "B" 0] (.var 0)))),
  fun g => pi .many .index B (fn (C (⟨.index,B⟩::g) (.var 0)) (lift 1 (S g)))]

def context : Ctx := ops.foldl (fun g f => ⟨many,f g⟩::g)
  [⟨.copied,.pi .many .index B (univ 0)⟩,⟨.copied,univ 0⟩]

def one (k : String) (n : Nat) (ty : Expr) (arms : List Expr) (x : Expr) : Expr :=
  elim k (List.replicate n []) (.lam .many .index (fam k []) (lift 1 ty)) arms x
/-- The parameter comes again before the motive and before every arm. -/
def param (c : YutaUsage.Calls) (t : Expr) : Expr := .lam c .index (univ 0) (lift 1 t)

structure Impl where
  ty : Expr
  size : Nat
  first : Nat
  step : List Nat
  test : List Nat

def Impl.key (i : Impl) := match i.ty with | .fam k _ => k | _ => ""
/-- Closed terms for the context, oldest first. -/
def Impl.terms (i : Impl) : List Expr :=
  let a := i.ty
  let v := tag i.key
  let up := lm a (one i.key i.size a (i.step.map v) (.var 0))
  [a,.lam .many .index B a,
   v i.first,up,lm a (one i.key i.size B (i.test.map (tag "B")) (.var 0)),
   -- The annotation is the implementation's own type.
   lm a (pack (pairTy a a) (.var 0) (app up (.var 0))),
   lm N (elim "N" [[],[true]] (.lam .many .index N a) [v i.first,arm N (arm a (app up (.var 0)))] (.var 0)),
   lm (fn a a) (lm a (app (.var 1) (app (.var 1) (.var 0)))),
   .lam .many .index (univ 0) (lm (fn N (.var 0)) (lm (fn N (.var 1)) (lm a (one i.key i.size (.var 3)
     (i.test.map fun t => app (.var (if t == 0 then 2 else 1)) (tag "N" 0)) (.var 0))))),
   lm a (elim i.key (List.replicate i.size []) (.lam .many .index a (Eq a (app up (app up (.var 0))) (.var 0)))
     ((List.range i.size).map fun j => intro "E" 0 [a,v j]) (.var 0)),
   .lam .many .index B (v i.first),lm B (lm a (app up (.var 0))),.lam .many .index B (lm a (.var 0))]

def small : Impl := ⟨B,2,0,[1,0],[0,1]⟩
/-- Related to `small` by "same parity". -/
def large : Impl := ⟨Q,4,2,[1,0,3,2],[0,1,0,1]⟩
/-- A step that leaves the relation. -/
def wrong : Impl := {large with step := [1,0,2,3]}

abbrev Gen := StateM StdGen
def pick (n : Nat) : Gen Nat := do
  let (x,g) := randNat (← get) 0 (n-1)
  set g
  return x
def choose (xs : List (Gen (Option Expr))) : Gen (Option Expr) := do
  for _ in List.range 4 do
    if let some x := xs[← pick xs.length]? then if let some t ← x then return some t
  return none

def eval (t : Expr) : Expr := (compute t).toOption.getD t

/-- Where the context has the law. -/
def laws (g : Ctx) : Option Nat := (List.range g.length).find? fun i =>
  match (g[i]?.map (·.ty) : Option Expr) with
  | some (.pi _ _ _ (.fam "E" _)) => true
  | _ => false

/-- A random term of type `t`, or nothing. -/
partial def term (cut : Bool) (g : Ctx) (t : Expr) (fuel : Nat) : Gen (Option Expr) := do
  let go := fun (h : Ctx) u => term cut h u (fuel-1)
  let bind := fun a (h : Ctx) => (⟨many,a⟩ :: h : Ctx)
  let t := eval t
  let exact := (List.range g.length).filterMap fun i => do
    let b ← g[i]?
    guard (eval (lift (i+1) b.ty) == t)
    return pure (some (.var i))
  let base : List (Gen (Option Expr)) := match t with
    | .fam "N" _ => [pure (some (tag "N" 0))]
    | .fam "B" _ => [return some (tag "B" (← pick 2))]
    | .fam "L" [a] => [pure (some (intro "L" 0 [a]))]
    | .fam "E" [t,a,b] => if a == b then [pure (some (intro "E" 0 [t,a]))] else []
    | _ => []
  if fuel == 0 then return ← choose (exact ++ base)
  -- A function of the context, applied to all it takes.
  let call := (List.range g.length).filterMap fun i => do
    let b ← g[i]?
    let .pi _ _ a u := eval (lift (i+1) b.ty) | none
    let first : Gen (Option Expr) := do
      let some x ← go g a | return none
      let r := eval (subst [x] u)
      if r == t then return some (app (.var i) x)
      let .pi _ _ a u := r | return none
      let some y ← go g a | return none
      return if eval (subst [y] u) == t then some (app (app (.var i) x) y) else none
    match a with
    | .univ _ => some do
      let some x ← go g (fn N t) | return none
      let some y ← go g (fn N t) | return none
      let some s ← go g (S g) | return none
      return some (apps (.var i) [t,x,y,s])
    | _ => some first
  let make : List (Gen (Option Expr)) := match t with
    | .fam "N" _ => [return (← go g N).map fun x => intro "N" 1 [x]]
    | .fam "L" [a] => [do
      let some x ← go g a | return none
      return (← go g (List_ a)).map fun y => intro "L" 1 [a,x,y]]
    | .fam "H" [a] => [return (← go g (fn a a)).map fun x => intro "H" 0 [a,x]]
    | .pi k b a u => [return (← go (⟨b,a⟩::g) u).map (.lam k b a)]
    | .sigma b c a u => [do
      let some x ← go g a | return none
      return (← go g (subst [x] u)).map (.pack (.sigma b c a u) x)]
    | _ => []
  let cases : List (Gen (Option Expr)) := [
    do
      let some x ← go g B | return none
      let some a ← go g t | return none
      return (← go g t).map fun b => one "B" 2 t [a,b] x,
    do
      let some x ← go g N | return none
      let some a ← go g t | return none
      return (← go (bind t (bind N g)) (lift 2 t)).map fun b =>
        elim "N" [[],[true]] (.lam .many .index N (lift 1 t)) [a,arm N (arm (lift 1 t) b)] x,
    do
      -- A list of a public type, of hidden values, or of lists of these.
      let s := (← pick 4) |> fun | 0 => N | 1 => List_ (S g) | 2 => C g (tag "B" 1) | _ => S g
      let some x ← go g (List_ s) | return none
      let some a ← go g t | return none
      return (← go (bind t (bind (List_ (lift 1 s)) (bind s g))) (lift 3 t)).map fun b =>
        elim "L" [[false],[false,false,true]] (param .many (.lam .many .index (List_ s) (lift 1 t)))
          [param .once a,param .once (arm s (arm (List_ (lift 1 s)) (arm (lift 2 t) b)))] x,
    do
      let s := if (← pick 2) == 0 then S g else B
      let some x ← go g (Hold s) | return none
      return (← go (bind (fn s s) g) (lift 1 t)).map fun b => elim "H" [[false,false]]
        (param .many (.lam .many .index (Hold s) (lift 1 t))) [param .once (arm (fn s s) b)] x,
    do
      let s := S g
      let some x ← go g (pairTy s s) | return none
      return (← go (bind (lift 1 s) (bind s g)) (lift 2 t)).map fun b => split x (lift 1 t) b,
    -- The identity and a double call, at a type that is passed.
    return (← go g t).map fun x => app (app (.lam .many .index (univ 0) (.lam .many lin (.var 0) (.var 0))) t) x,
    do
      let some f ← go g (once t t) | return none
      return (← go g t).map fun x => apps (.lam .many .index (univ 0) (lm (once (.var 0) (.var 0))
        (.lam .many lin (.var 1) (app (.var 1) (app (.var 1) (.var 0)))))) [t,f,x],
    -- A type chosen by a number: `t` itself, or a function from `S` to it.
    do
      let some x ← go g B | return none
      let some y ← go g (fn (S g) t) | return none
      let some z ← go g t | return none
      let some v ← go g (S g) | return none
      let u := elim "B" [[],[]] (.lam .many .index B (univ 0)) [lift 1 t,fn (lift 1 (S g)) (lift 1 t)] (.var 0)
      return some (app (elim "B" [[],[]] (.lam .many .index B (once u (lift 1 t)))
        [.lam .many lin t (.var 0),.lam .many lin (fn (S g) t) (app (.var 0) (lift 1 v))] x)
        (elim "B" [[],[]] (.lam .many .index B u) [z,y] x)),
    -- A value moved along the law, then observed.
    do
      let a := S g
      let some s ← go g a | return none
      let some law := laws g | return none
      return (← go g t).map fun b => elim "E" [[false,false]]
        (param .many (.lam .many .index a (.lam .many .index (lift 1 a) (.lam .many .index (Eq (lift 2 a) (.var 1) (.var 0)) (lift 3 t)))))
        [param .once (.lam .once .index a (lift 1 b))] (app (.var law) s)]
  let broken := if cut then [return (← go g (S g)).map fun s => elim "B" [[],[]] (.lam .many .index (S g) (lift 1 t)) [t,t] s] else []
  choose (exact ++ base ++ call ++ call ++ make ++ make ++ cases ++ broken)

inductive Result | rejected | equal | stuck | differ
  deriving BEq

structure World where
  fams : Fams
  log : Log fams
  module : Module fams

def world : Option World := do
  let ⟨D,l⟩ ← table
  let ok := l.tabled.table.1.ready
  let items := context.map fun b => (⟨b.mode,b.ty,none⟩ : Item)
  return ⟨D,l,← items.reverse.foldlM (fun m i => m.push ok i) .empty⟩

def accepted (w : World) (t ty : Expr) : Bool := match termR w.log.tabled.table.1.ready w.module.known t ty with
  | .isTrue _ => true
  | .isFalse _ => false

/-- Each side fills the whole context with closed terms of the right types. -/
def fills (w : World) (i : Impl) : Bool := (context.reverse.zip i.terms).zipIdx.all fun ((b,t),n) =>
  match termR w.log.tabled.table.1.ready (Module.empty (D := w.fams)).known t (subst (i.terms.take n).reverse b.ty) with
  | .isTrue _ => true
  | .isFalse _ => false

partial def shown : Expr → Bool | .intro _ _ xs => xs.all shown | _ => false

def judge (w : World) (a b : Impl) (t ty : Expr) : Result :=
  if !accepted w t ty then .rejected else
  let on := fun (i : Impl) => compute (subst i.terms.reverse t)
  match on a,on b with
  | .ok x,.ok y => if !(shown x && shown y) then .stuck else if x == y then .equal else .differ
  | _,_ => .stuck

partial def size : Expr → Nat
  | .pi _ _ a t | .lam _ _ a t | .sigma _ _ a t | .app a t => size a + size t + 1
  | .pack a b c | .split a b c => size a + size b + size c + 1
  | .fam _ xs | .intro _ _ xs => (xs.map size).sum + 1
  | .elim _ _ m bs x => size m + (bs.map size).sum + size x + 1
  | _ => 1

def search (w : World) (n : Nat) (a b : Impl) (cut := false) : IO (Nat → Nat) := do
  let mut g := mkStdGen 25
  let mut out : List Result := []
  for i in List.range n do
    let ty := if i % 2 == 0 then N else B
    let (t,g') := (term cut context ty 4).run g
    g := g'
    let some t := t | continue
    if size t < 8 then continue
    out := judge w a b t ty::out
  let count := fun r => out.countP (· == r)
  IO.println s!"{out.length} terms, {count .rejected} rejected, {count .equal} equal, {count .stuck} stuck, {count .differ} differ"
  return fun | 0 => count .stuck | 1 => count .differ | _ => count .equal

def main (args : List String) : IO Unit := do
  let n := (args.head?.bind String.toNat?).getD 1500
  let some w := world | throw (IO.userError "the context is refused")
  for i in [small,large,wrong] do
    IO.println s!"{i.key} fills the context: {fills w i}"
  IO.println "related implementations"
  let r ← search w n small large
  unless r 0 == 0 && r 1 == 0 && r 2 > 0 do throw (IO.userError "a client tells related implementations apart")
  IO.println "an unrelated step"
  unless (← search w n small wrong) 1 > 0 do throw (IO.userError "the search does not notice an unrelated step")
  IO.println "a case on the hidden type"
  unless (← search w n small large true) 2 > 0 do throw (IO.userError "nothing is accepted")

end Tests.ContextHidden

def main := Tests.ContextHidden.main
