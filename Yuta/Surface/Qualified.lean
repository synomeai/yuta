import Yuta.Surface.Names

/-! A name with its module, `Talk.next`. This is settled once, before anything
else reads the program: where `Talk.next` means what `next` alone would mean, it
is written `next`. A local name in the way gets a prime, so a local name never
decides whether the module may be written. After that the two spellings are one
program, and what is said of the short one holds for the long one.

What stays is a name that two modules in sight declare. It is looked up in the
module in front of it (`bare`) and nowhere else. -/
namespace Surface

/-- Whether `x` alone means in `m` what `k` declares, as a function or a type, and as
a constructor. A Spec and what fills it are one. -/
def means (all : List Module) (m : Module) (k x : String) : Bool :=
  let sight := visible all m
  let here := fun (j : String) => j == k || all.any fun n => n.name == j && n.of == some k
  let decls := Names.front (nameScopes all m sight x)
  let ctors := (all.filter fun n => sight.contains n.name && n.items.any fun
    | .data d => (d.ctors.getD []).any (·.name == x)
    | _ => false).map (·.name)
  sight.contains k && !(decls ++ ctors).isEmpty && decls.length ≤ 1 && (decls ++ ctors).all here

mutual
/-- Every name that is written. -/
partial def Syn.words : Syn → List String
  | .known _ | .hole .. => []
  | .name _ x ts => x::ts.flatMap Syn.words
  | .call _ f xs => f.words ++ xs.flatMap Syn.words
  | .same _ a b | .rewrite _ _ a b => a.words ++ b.words
  | .arrow _ _ ps t | .lam _ ps t => ps.flatMap Param.words ++ t.words
  | .tuple _ a b => a.words ++ b.words
  | .cases _ x n arms => n::x.words ++ arms.flatMap fun (q,b) => q.words ++ b.words
  | .bind _ _ q t x b => q.words ++ (t.map Syn.words).getD [] ++ x.words ++ b.words
partial def Param.words (a : Param) : List String := a.name::(a.ty.map Syn.words).getD []
partial def Pat.words : Pat → List String
  | .wild _ => []
  | .var _ x => [x]
  | .ctor _ c xs => c::xs.flatMap Pat.words
  | .tuple _ a b => a.words ++ b.words
end

mutual
/-- `plain` drops the module of a name, `local_` says what a local name is called
from now on, and `out` holds the ones in sight. -/
partial def Syn.settle (plain : String → String) (local_ : String → String) (out : List (String × String)) (e : Syn) : Syn :=
  let go := Syn.settle plain local_ out
  let name := fun x => if x.contains '.' then plain x else (out.lookup x).getD x
  match e with
  | .known t => .known t
  | .hole p x => .hole p x
  | .name p x ts => .name p (name x) (ts.map go)
  | .call p f xs => .call p (go f) (xs.map go)
  | .same p a b => .same p (go a) (go b)
  | .rewrite p k a b => .rewrite p k (go a) (go b)
  | .arrow p o ps t => let (ps,out) := settleAll plain local_ out ps; .arrow p o ps (t.settle plain local_ out)
  | .lam p ps t => let (ps,out) := settleAll plain local_ out (asNames ps); .lam p ps (t.settle plain local_ out)
  | .tuple p a b => match settleAll plain local_ out [a] with
    | ([a],out) => .tuple p a (b.settle plain local_ out)
    | _ => e
  | .cases p x n arms => .cases p (go x) (local_ n) (arms.map fun (q,b) =>
      (q.settle plain local_,b.settle plain local_ (q.binds.map (fun x => (x,local_ x)) ++ (n,local_ n)::out)))
  | .bind p u q t x b => .bind p u (q.settle plain local_) (t.map go) (go x)
      (b.settle plain local_ (q.binds.map (fun x => (x,local_ x)) ++ out))
partial def settleAll (plain : String → String) (local_ : String → String) (out : List (String × String)) : List Param → List Param × List (String × String)
  | [] => ([],out)
  | .mk p u x t::ps =>
    let a := Param.mk p u (local_ x) (t.map (Syn.settle plain local_ out))
    let (ps,out) := settleAll plain local_ ((x,local_ x)::out) ps
    (a::ps,out)
partial def Pat.settle (plain : String → String) (local_ : String → String) : Pat → Pat
  | .wild p => .wild p
  | .var p x => .var p (local_ x)
  | .ctor p c xs => .ctor p (if c.contains '.' then plain c else c) (xs.map (Pat.settle plain local_))
  | .tuple p a b => .tuple p (a.settle plain local_) (b.settle plain local_)
end

def Item.words : Item → List String
  | .use .. => []
  | .data d => d.tparams ++ (d.indices ++ (d.ctors.getD []).flatMap (·.fields)).flatMap Param.words ++
      (d.ctors.getD []).flatMap fun c => (c.result.map Syn.words).getD []
  | .fn d => d.tparams ++ d.params.flatMap Param.words ++ (d.out.map Syn.words).getD [] ++ (d.body.map Syn.words).getD []

/-- `x` with primes, until nobody has the name. -/
def primed (used : List String) (x : String) : String :=
  let xs := (List.range (used.length+1)).map fun n => x ++ String.ofList (List.replicate (n+1) '\'')
  (xs.find? (!used.contains ·)).getD x

/-- Type parameters are local names, too. -/
def Item.settle (plain : String → String) (local_ : String → String) : Item → Item
  | .use p x => .use p x
  | .data d =>
    let ts := d.tparams.map fun x => (x,local_ x)
    .data {d with
      tparams := ts.map (·.2),
      indices := (settleAll plain local_ ts d.indices).1,
      ctors := d.ctors.map (·.map fun c =>
        let (fields,out) := settleAll plain local_ ts c.fields
        {c with fields := fields, result := c.result.map (·.settle plain local_ out)})}
  | .fn d =>
    let ts := d.tparams.map fun x => (x,local_ x)
    let (params,out) := settleAll plain local_ ts d.params
    .fn {d with tparams := ts.map (·.2), params := params, out := d.out.map (·.settle plain local_ out), body := d.body.map (·.settle plain local_ out)}

def Item.oneName (all : List Module) (m : Module) (i : Item) : Item :=
  let words := i.words
  let long := (words.filter (·.contains '.')).eraseDups.filterMap fun x => match x.splitOn "." with
    | [k,y] => if means all m k y then some (x,y) else none
    | _ => none
  let plain := fun x => (long.lookup x).getD x
  let local_ := fun x => if long.any (·.2 == x) then primed words x else x
  if long.isEmpty then i else i.settle plain local_

/-- The program with each name written once: without its module where that
changes nothing. -/
def oneName (all : List Module) : List Module :=
  all.map fun m => {m with items := m.items.map (·.oneName all m)}

end Surface
