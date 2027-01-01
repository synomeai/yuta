import Yuta.Surface_Wasm

/-! A second calling convention for deep calls. Both versions are ordinary
`Body`s. In particular a continuation is a closure, and returning to it is a
tail call. Function numbers in source closures never change. -/
namespace Surface.Wasm.Deep

abbrev Block := List Ins × Last

def vars (n : Nat) := (List.range n).map Operand.var

/-- Parallel copy, also for non-numeric words. -/
def move (ds : List Nat) (xs : List Operand) : Ins := .switch (.const 0) [([],xs)] ds

def kill (l ds : Live) := l.filter (!ds.contains ·)

mutual
def needed : List Ins → Live → Live
  | [], l => l
  | i::is, after =>
    let l := needed is after
    match i with
    | .set v e => lives e.operands (l.erase v)
    | .call ds _ xs => lives xs (kill l ds)
    | .callPtr ds p xs => lives (p::xs) (kill l ds)
    | .switch w cs ds => neededCases cs (w.live (kill l ds))
def neededCases : List (List Ins × List Operand) → Live → Live
  | [], a => a
  | (c,xs)::cs, a => neededCases cs (lives ((needed c (lives xs [])).map .var) a)
end

mutual
def inputs : Last → Live
  | .give xs | .again xs | .call _ xs => lives xs []
  | .callPtr p xs => lives (p::xs) []
  | .switch w cs => inputCases cs (w.live [])
def inputCases : List (List Ins × Last) → Live → Live
  | [], a => a
  | (c,e)::cs, a => inputCases cs (lives ((needed c (inputs e)).map .var) a)
end

def free (t : Block) := needed t.1 (inputs t.2)

mutual
def suspends : List Ins → Bool
  | [] => false
  | i::is => (match i with
    | .call _ j _ => j < Helper.first
    | .callPtr .. => true
    | .switch _ cs _ => suspendingCases cs
    | _ => false) || suspends is
def suspendingCases : List (List Ins × List Operand) → Bool
  | [] => false
  | (c,_)::cs => suspends c || suspendingCases cs
end

mutual
def hasCall : Last → Bool
  | .switch _ cs => callingCases cs
  | _ => false
def callingCases : List (List Ins × Last) → Bool
  | [] => false
  | (c,e)::cs => suspends c || hasCall e || callingCases cs
end

structure Plan where
  source : Array Body
  width : Nat
  /-- One final continuation per result arity. -/
  arities : List Nat
  /-- Source closures never point to the direct-only suffix. -/
  ordinaryCount : Nat

def Plan.deep (p : Plan) (j : Nat) := p.source.size + j
def Plan.halt (p : Plan) (n : Nat) := 2*p.source.size + p.arities.idxOf n

structure Extra where
  bodies : Array Body := #[]
  /-- Only joins and resumptions restore the locals of an original body. -/
  origins : Array (Option Nat) := #[]
  /-- Resume function number and number of words in its frame. -/
  frames : List (Nat × Nat) := []
  dispatch : List ((Nat × Nat) × Nat) := []
  deriving Inhabited

abbrev M := StateM Extra

def emit (p : Plan) (f : Body) (origin : Option Nat := none) : M Nat := do
  let j := 2*p.source.size + p.arities.length + (← getThe Extra).bodies.size
  modify fun s => {s with bodies := s.bodies.push f, origins := s.origins.push origin}
  return j

/-- The closure stores the original number. Dispatch to its deep version
without changing or copying any closure that may escape to the host. -/
def indirect (p : Plan) (args results : Nat) : M Nat := do
  if let some j := (← getThe Extra).dispatch.lookup (args,results) then return j
  let n := args+2 -- closure, arguments, continuation
  let cs := p.source.toList.zipIdx.map fun (f,j) =>
    if j < p.ordinaryCount && f.params == args+1 && f.results == results then ([],Last.call (p.deep j) (vars n))
    else ([],Last.switch (.const 0) [])
  -- call_indirect wraps the header to i32. Reserve the default arm for traps.
  let j ← emit p ⟨n,p.width,n+2,[.set n (.load (.var 0) 0),
    .set (n+1) (.bin .rem (.var n) (.const (2^32)))],
    .switch (.var (n+1)) (cs ++ [([], .switch (.const 0) [])])⟩
  modify fun s => {s with dispatch := ((args,results),j)::s.dispatch}
  return j

structure Scope where
  plan : Plan
  id : Nat
  result : Nat
  k : Nat
  frame : Nat

/-- Freeze exactly the locals read before their next assignment. The frame
parameter must be copied before assigning the returned words to their names. -/
def save (s : Scope) (ds : List Nat) (rest : Block) : M Ins := do
  let keep := kill (free rest) ds
  let loads := keep.zipIdx.map fun (v,i) => Ins.set v (.load (.var s.frame) (8*(i+1)))
  let setup := [move [s.frame] [.var 0], move ds ((vars (ds.length+1)).drop 1)]
  let j ← emit s.plan ⟨ds.length+1,s.plan.width,s.frame+1,setup ++ loads ++ rest.1,rest.2⟩ (some s.id)
  modify fun st => {st with frames := (j,keep.length+1)::st.frames}
  return .set s.frame (.make (.const j::keep.map .var) none)

mutual
/-- Split at calls, working backwards. Share the suffix of a match via a
tail jump, so nested matches do not duplicate their continuations. -/
def split (s : Scope) (code : List Ins) (rest : Block) : M Block := do
  match code with
  | [] => return rest
  | i::is =>
    let t ← split s is rest
    match i with
    | .call ds j xs =>
      if j ≥ Helper.first then return (i::t.1,t.2)
      return ([← save s ds t],.call (s.plan.deep j) (xs ++ [.var s.frame]))
    | .callPtr ds ptr xs =>
      let j ← indirect s.plan xs.length ds.length
      return ([← save s ds t],.call j (ptr::xs ++ [.var s.frame]))
    | .switch w cs ds =>
      if !suspends [i] then return (i::t.1,t.2)
      let vs := free t
      let j ← emit s.plan ⟨vs.length,s.plan.width,s.frame+1,move vs (vars vs.length)::t.1,t.2⟩ (some s.id)
      let branches ← splitCases s ds j vs cs
      return ([],.switch w branches)
    | .set .. => return (i::t.1,t.2)

def splitCases (s : Scope) (ds : List Nat) (j : Nat) (vs : Live) :
    List (List Ins × List Operand) → M (List Block)
  | [] => pure []
  | (c,xs)::cs => do
    let b ← split s c ([move ds xs],.call j (vs.map .var))
    return b :: (← splitCases s ds j vs cs)
end

mutual
def lower (s : Scope) (code : List Ins) (e : Last) : M Block := do
  let k := Operand.var s.k
  let t : Block ← match e with
    | .give xs => pure ([],.callPtr k xs)
    | .again xs => pure ([],.call (s.plan.deep s.id) (xs ++ [k]))
    | .call j xs => pure ([],.call (s.plan.deep j) (xs ++ [k]))
    | .callPtr ptr xs => do
      let j ← indirect s.plan xs.length s.result
      pure ([],.call j (ptr::xs ++ [k]))
    | .switch w cs => do
      let cs ← lowerCases s cs
      pure ([],.switch w cs)
  split s code t

def lowerCases (s : Scope) : List Block → M (List Block)
  | [] => pure []
  | (c,e)::cs => do
    let b ← lower s c e
    return b :: (← lowerCases s cs)
end

def deepBody (p : Plan) (id : Nat) (f : Body) : M Body := do
  let k := max f.locals (p.width+1)
  let (c,e) ← lower ⟨p,id,f.results,k,k+1⟩ f.code f.last
  return ⟨f.params+1,p.width,k+2,move [k] [.var f.params]::c,e⟩

/-! Ordinary calls use a bounded stack. Only a non-tail user call spends
budget. The extra argument follows all ordinary arguments, including the
closure pointer in an indirect call. -/
mutual
def ordinary (p : Plan) (d : Operand) : List Ins → List Ins
  | [] => []
  | i::is =>
    let head := match i with
      | .call ds j xs => Ins.call ds j (if j < Helper.first then xs ++ [d] else xs)
      | .callPtr ds ptr xs => .callPtr ds ptr (xs ++ [d])
      | .switch w cs ds => .switch w (ordinaryCases p d cs) ds
      | i => i
    head :: ordinary p d is
def ordinaryCases (p : Plan) (d : Operand) :
    List (List Ins × List Operand) → List (List Ins × List Operand)
  | [] => []
  | (c,xs)::cs => (ordinary p d c,xs) :: ordinaryCases p d cs
end

mutual
def ending (p : Plan) (d next : Operand) : Last → Last
  | .give xs => .give xs
  | .again xs => .again (xs ++ [d])
  | .call j xs => .call j (xs ++ [d])
  | .callPtr ptr xs => .callPtr ptr (xs ++ [d])
  | .switch w cs => .switch w (endCases p d next cs)
def endCases (p : Plan) (d next : Operand) : List Block → List Block
  | [] => []
  | (c,e)::cs => (ordinary p next c,ending p d next e) :: endCases p d next cs
end

def shallowTyped (p : Plan) (id : Nat) (f : Body) (kinds : IR.Kinds) : Body × IR.Kinds := Id.run do
  let d := Operand.var f.locals
  let next := Operand.var (f.locals+1)
  let init := [move [f.locals] [.var f.params]]
  let kinds := (f.locals,IR.Kind.num)::kinds
  let last := ending p d next f.last
  if !suspends f.code && !hasCall f.last then
    return (⟨f.params+1,f.results,f.locals+1,init ++ f.code,last⟩,kinds)
  let test := f.locals+2
  -- As in deepBody, reserve the last local for the continuation frame.
  let out := (List.range p.width).map (f.locals+3+·)
  let exit := f.locals+3+p.width
  let slow := ([Ins.set exit (.make [.const (p.halt f.results)] none),
    .call out (p.deep id) (vars f.params ++ [.var exit])],Last.give ((out.take f.results).map .var))
  let dec : IR.Binding := ⟨f.locals+1,.num,.sub,d,.const 1,rfl⟩
  let fast := (dec.ins::ordinary p next f.code,last)
  let cmp := IR.nonzero test d
  return (⟨f.params+1,f.results,exit+1,init ++ [cmp.ins],
    .switch (.var test) [slow,fast]⟩,cmp.decl::dec.decl::kinds)

def entry (budget id : Nat) (f : Body) : Body :=
  ⟨f.params,f.results,f.params,[],.call id (vars f.params ++ [.const budget])⟩

structure Program where
  bodies : Array Body
  start : Nat
  frames : List (Nat × Nat)
  kinds : Array IR.Kinds

def transform (source : Array Body) (budget : Nat := 64) (ordinaryCount : Nat := source.size)
    (locals : Array IR.Kinds := #[]) : Program := Id.run do
  let ns := (source.toList.map (·.results)).eraseDups
  let p : Plan := ⟨source,ns.foldl max 0,ns,ordinaryCount⟩
  let original := source.mapIdx fun i _ => locals.getD i []
  let typed := source.mapIdx fun i f => shallowTyped p i f (original.getD i [])
  let fast := typed.map Prod.fst
  let (slow,extra) := (source.mapIdxM (deepBody p)).run {}
  let ends := ns.toArray.map fun n =>
    Body.mk (n+1) p.width (n+1) [] (.give ((vars (n+1)).drop 1 ++ List.replicate (p.width-n) (.const 0)))
  let all := fast ++ slow ++ ends ++ extra.bodies
  -- A count alone does not bound the space used by wide activations.
  -- Reserve at most 16K local words across ordinary callers. Tail calls
  -- can change the callee without spending budget, so use the module max.
  let widest := fast.foldl (fun n f => max n f.locals) 1
  let budget := min budget (16384 / widest)
  -- Continuation parameters temporarily overlap source locals. Only the
  -- restored suffix contains source switches. Dispatch, halt and entry
  -- bodies have no source environment, even if their local numbers agree.
  let resumed := extra.origins.map fun i => (i.bind (original[·]?)).getD []
  let kinds := typed.map Prod.snd ++ original ++ Array.replicate ends.size [] ++ resumed ++
    Array.replicate source.size []
  return ⟨all ++ source.mapIdx (entry budget),all.size,extra.frames ++ ns.map (fun n => (p.halt n,1)),kinds⟩

end Surface.Wasm.Deep
