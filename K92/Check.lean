import K92.Core
namespace Yuta.K92
open K7 Mixed K1
structure Slot where
  mode : Mode
  ty : T
  onlyType : Bool := false
abbrev Context := List Slot
abbrev Uses := List (D × D)
def nilUse (g : Context) : Uses := List.replicate g.length (0,0)
def add (x y : Uses) : Uses := x.zipWith (fun a b => (a.1+b.1,a.2+b.2)) y
def scale (m : Mode) (x : Uses) : Uses := x.map fun a => (hi m * a.1,hi m * a.2)
def merge (x y : Uses) : Uses :=
  x.zipWith (fun a b => (Research.K91B.meet a.1 b.1,Research.K91B.join a.2 b.2)) y

def discharge (g : Context) (u : Uses) (n : Nat) : Result Uses := do
  demand (g.length == u.length && n <= u.length)
  for (s,(l,h)) in (g.zip u).take n do
    if s.onlyType then demand (h.get 0 == 0) .usage
    else demand (within s.mode l && within s.mode h) .usage
  return u.drop n

def free (g : Context) (u : Uses) : Result Unit := do
  for (s,(_,h)) in g.zip u do
    demand (decide (∀ i, (hi s.mode).get i = .many ∨ h.get i = 0)) .capture

structure Info where
  ty : T
  uses : Uses
  ir : IR
  deriving Inhabited

def equal (e : Env) (n : Nat) (a b : T) : Result Unit := do
  if a == b then return ()
  demand ((← nf e n a) == (← nf e n b)) .mismatch
def sortOf (e : Env) (n : Nat) (x : Info) : Result Nat := do
  let .u l ← nf e n x.ty | throw .mismatch
  return l

-- Only closed nullary enumerations are reusable automatically in this version.
def permits (e : Env) (n : Nat) (b : Mode) (a : T) : Result Unit := do
  if !many b then return ()
  match ← nf e n a with
  | .u _ | .pi .many .. => pure ()
  | .fam d _ _ =>
    let D ← get e d
    demand (D.params.isEmpty && D.indices.isEmpty && !D.ctors.isEmpty && D.ctors.all fun c => c.fields.isEmpty && c.kids.isEmpty) .capture
  | _ => throw .capture

abbrev Judge := Context → T → Result Info
def args (e : Env) (n : Nat) (go : Judge) (g : Context)
    (types : List T) (before xs : List T) : Result Unit := do
  demand (types.length == xs.length)
  let mut vs := before
  for (a,x) in types.zip xs do
    equal e n (← go g x).ty (plug e vs a)
    vs := vs ++ [x]

def vars (n : Nat) : List T := (List.range n).reverse.map T.v
def make (e : Env) (n : Nat) (go : Judge) (g : Context)
    (d j : Nat) (ps xs : List T) : Result Info := do
  let decl ← get e d
  let c ← get decl.ctors j
  args e n go g decl.params [] ps
  demand (xs.length == c.fields.length + c.kids.length)
  let mut u := nilUse g
  let mut codes := []
  let mut vs := ps
  for ((b,a),x) in c.fields.zip xs do
    let y ← go g x
    equal e n y.ty (plug e vs a)
    u := add u (scale b y.uses)
    codes := codes ++ [if live b then y.ir else .hole]
    vs := vs ++ [x]
  for (is,x) in c.kids.zip (xs.drop c.fields.length) do
    let y ← go g x
    equal e n y.ty (.fam d ps (is.map (plug e vs)))
    u := add u y.uses
    codes := codes ++ [y.ir]
  return ⟨.fam d ps (c.result.map (plug e vs)),u,.tag j codes⟩

-- Reconstruct each branch telescope from the declaration, never from
-- user-supplied branch annotations. Children are inaccessible in fold terms.
def branch (e : Env) (n : Nat) (go : Judge) (g : Context) (d j : Nat)
    (ps : List T) (c : Ctor) (fold : Bool) (m body : T) : Result (Uses × IR) := do
  let mut ctx := g
  let mut k := 0
  for (b,a) in c.fields do
    ctx := ⟨b,keep e k ps a,false⟩ :: ctx
    k := k+1
  let indices := fun (l : Nat) (is : List T) =>
    is.map (specialize e l ((ps.map (liftT e l)) ++ (vars l).take c.fields.length))
  for is in c.kids do
    ctx := ⟨.linear,.fam d (ps.map (liftT e k)) (indices k is),fold⟩ :: ctx
    k := k+1
  if fold then
    for is in c.kids do
      let ih := specialize e k (indices k is ++ [.v (c.kids.length-1)]) m
      ctx := ⟨.linear,ih,false⟩ :: ctx
      k := k+1
  let value := T.mk d j (ps.map (liftT e k)) ((vars k).take (c.fields.length+c.kids.length))
  let y ← go ctx body
  equal e n y.ty (specialize e k (indices k c.result ++ [value]) m)
  let u ← discharge ctx y.uses k
  if fold then free g u
  return (u,y.ir)

def eliminate (e : Env) (n : Nat) (go : Judge) (g : Context) (d : Nat)
    (fold : Bool) (x m : T) (bs : List T) : Result Info := do
  let decl ← get e d
  demand (bs.length == decl.ctors.length && !bs.isEmpty) .branch
  let r ← go g x
  let .fam i ps is ← nf e n r.ty | throw .mismatch
  demand (i == d) .mismatch
  let mut mc := g
  let mut k := 0
  for a in decl.indices do
    mc := ⟨.linear,keep e k ps a,true⟩ :: mc
    k := k + 1
  let t := T.fam d (ps.map (liftT e k)) (vars k)
  let _ ← sortOf e n (← go (⟨.linear,t,true⟩ :: mc) m)
  let mut u := none
  let mut codes := []
  for (j,(c,b)) in (decl.ctors.zip bs).zipIdx.map Prod.swap do
    let (use,code) ← branch e n go g d j ps c fold m b
    u := some (match u with | none => use | some v => merge v use)
    codes := codes ++ [(c.fields.length,code)]
  let some v := u | throw .branch
  return ⟨plug e (is ++ [x]) m,add r.uses (if fold then scale .reuse v else v),
    .cases fold r.ir codes⟩

-- Read runtime upper bounds before erasing case and fold binders.
def runtimeMask (u : Uses) : List Bool := u.map fun x => x.2.get 1 != 0

def judgeWith (e : Env) (trim : Bool) : Nat → Judge
  | 0,_,_ => throw .budget
  | n+1,g,t => do
    let go := judgeWith e trim n
    let staticInfo := fun a => Info.mk a (nilUse g) .typeOnly
    match t with
    | .u l => return staticInfo (.u (l+1))
    | .v i =>
      let s ← get g i
      return ⟨liftT e (i+1) s.ty,(nilUse g).set i (1,1),.v i⟩
    | .pi _ b a x | .sigma b _ a x =>
      let i ← sortOf e n (← go g a)
      permits e n b a
      let j ← sortOf e n (← go (⟨b,a,false⟩ :: g) x)
      if let .sigma _ c .. := t then permits e n c x
      return staticInfo (.u (max i j))
    | .lam k b a x =>
      let _ ← sortOf e n (← go g a)
      permits e n b a
      let ctx := ⟨b,a,false⟩ :: g
      let y ← go ctx x
      let u ← discharge ctx y.uses 1
      if k == .many then free g u
      return ⟨.pi k b a y.ty,u,if !live b then .ghost y.ir
        else if trim then .capture (runtimeMask u) y.ir else .lam y.ir⟩
    | .app f x =>
      let fn ← go g f
      let .pi _ b a t ← nf e n fn.ty | throw .mismatch
      let y ← go g x
      equal e n y.ty a
      return ⟨plug e [x] t,add fn.uses (scale b y.uses),if live b then .app fn.ir y.ir else fn.ir⟩
    | .fam d ps is =>
      let decl ← get e d
      args e n go g decl.params [] ps
      args e n go g decl.indices ps is
      return staticInfo (.u 0)
    | .mk d j ps xs => make e n go g d j ps xs
    | .elim d f x m bs => eliminate e n go g d f x m bs
    | .pack a x y =>
      let _ ← sortOf e n (← go g a)
      let .sigma b c l r ← nf e n a | throw .mismatch
      let p ← go g x
      let q ← go g y
      equal e n p.ty l
      equal e n q.ty (plug e [x] r)
      return ⟨a,add (scale b p.uses) (scale c q.uses),.tag 0
        [if live b then p.ir else .hole,if live c then q.ir else .hole]⟩
    | .split x m body =>
      let p ← go g x
      let .sigma b c l r ← nf e n p.ty | throw .mismatch
      let _ ← sortOf e n (← go (⟨.linear,p.ty,true⟩ :: g) m)
      let ctx := ⟨c,r,false⟩ :: ⟨b,l,false⟩ :: g
      let q ← go ctx body
      let v := T.pack (liftT e 2 p.ty) (.v 1) (.v 0)
      equal e n q.ty (specialize e 2 [v] m)
      return ⟨plug e [x] m,add p.uses (← discharge ctx q.uses 2),.cases false p.ir [(2,q.ir)]⟩

-- Preserve the original emitter as the reference implementation.
abbrev judge (e : Env) := judgeWith e false

end Yuta.K92

namespace Yuta.K92
open K7 Mixed

def telescope (e : Env) (n : Nat) (g : Context) (xs : List T) : Result Context := do
  let mut ctx := g
  for a in xs do
    let _ ← sortOf e n (← judge e n ctx a)
    ctx := ⟨.linear,a,true⟩ :: ctx
  return ctx

-- The family being declared is absent from e. Only dedicated child
-- slots may refer to it. All ordinary fields must fit in U0.
def extendEnv (e : Env) (n : Nat) (d : Decl) : Result Env := do
  let base ← telescope e n [] d.params
  let _ ← telescope e n base d.indices
  for c in d.ctors do
    let mut g := base
    for (b,a) in c.fields do
      demand ((← sortOf e n (← judge e n g a)) == 0)
      permits e n b a
      g := ⟨b,a,false⟩ :: g
    let ps := (vars g.length).take base.length
    for is in c.result :: c.kids do
      args e n (judge e n) g d.indices ps is
  return e ++ [d]

def check (ds : List Decl) (t : T) (n := 160) : Result Info := do
  let e ← ds.foldlM (fun env => extendEnv env n) []
  judge e n [] t

def execute (ds : List Decl) (t : T) (n := 160) : Result Val := do
  let info ← check ds t n
  let v ← run n [] info.ir
  if let .empty := v then throw .erased
  return v
end Yuta.K92
