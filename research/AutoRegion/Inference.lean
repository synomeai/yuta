import Yuta.Surface.Machine

/-! A second, source-side derivation of the placement contract. No C strings,
test cases or Python estimates enter this pass. Site numbers are local to a
definition, in post-order; a switch reserves its result register before arms. -/
namespace AutoRegion.Infer
open Surface.Machine YutaUsage

def param (i : Nat) := 2*i
def site (i : Nat) := 2*i+1

-- The logical origin predicate is erased. Its finite representation is checked
-- compositionally, including the union at a branch and the call substitution.
structure Origins where
  possible : Nat → Prop
  ids : List Nat
  exactIds : ∀ k, k ∈ ids ↔ possible k

def empty : Origins := ⟨fun _ => False,[],by simp⟩
def single (i : Nat) : Origins := ⟨fun k => k = i,[i],by simp⟩
def merge (a b : Origins) : Origins :=
  ⟨fun k => a.possible k ∨ b.possible k, (a.ids ++ b.ids).eraseDups,by
    intro k
    simp [a.exactIds,b.exactIds]⟩

def gather (xs : List Origins) := xs.foldr merge empty

theorem gather_iff (xs : List Origins) (k : Nat) :
    (gather xs).possible k ↔ ∃ x ∈ xs, x.possible k := by
  induction xs with
  | nil => simp [gather,empty]
  | cons x xs ih =>
    change (x.possible k ∨ (gather xs).possible k) ↔ _
    simp [ih]

def kept (a : Origins) (arity : Nat) :=
  (List.range arity).filter fun i => a.ids.contains (param i)

theorem kept_iff (a : Origins) (arity i : Nat) :
    i ∈ kept a arity ↔ i < arity ∧ a.possible (param i) := by
  simp [kept,a.exactIds]

def returns (a : Origins) (sites : List Nat) :=
  sites.filter fun i => a.ids.contains (site i)

theorem temporary (a : Origins) {i : Nat} {sites : List Nat}
    (allocated : i ∈ sites) (dropped : i ∉ returns a sites) :
    ¬a.possible (site i) := by
  simp [returns,allocated,a.exactIds] at dropped
  exact dropped

def disjoint (a : Origins) (gone : List Nat) :=
  gone.all fun i => !(a.ids.contains (site i))

theorem cut (a : Origins) {gone : List Nat} (ok : disjoint a gone = true)
    {i} (released : i ∈ gone) : ¬a.possible (site i) := by
  simpa [a.exactIds] using (List.all_eq_true.mp ok i released)

instance : Inhabited Origins := ⟨empty⟩

structure Val where
  src : Origins
  roots : List Nat := []
  global : Option Nat := none

-- A cut concerns the immediate result, even if the surrounding function
-- ultimately discards it. Checking only the final return would be too late.
-- Site interval allocated while evaluating this call's arguments.
def within (base id : Nat) (xs : List Nat) : Prop :=
  ∀ i ∈ xs, base < i ∧ i < id

instance (b j : Nat) (xs : List Nat) : Decidable (within b j xs) := by
  unfold within
  infer_instance

structure Cut where
  base : Nat
  callId : Nat
  locals : List Nat
  out : Origins
  safe : disjoint out locals = true
  localRange : within base callId locals

structure Arg where
  val : Val
  direct : Bool
  locals : List Nat

def actual (args : List Arg) (i : Nat) : Origins :=
  (args[i]?.map (·.val.src)).getD empty

def instantiate (id : Nat) (keep : List Nat) (args : List Arg) (extra : List Origins) :=
  merge (single (site id)) (gather (keep.map (actual args) ++ extra))

-- Include arguments discarded by the callee: they may still be read before
-- return. The selected argument itself always contains its own fresh box.
def siblingsClear (args : List Arg) (index dst : Nat) : Bool :=
  args.zipIdx.all fun (arg,j) => j == index || disjoint arg.val.src [dst]

theorem siblingAbsent {args index dst} (ok : siblingsClear args index dst = true)
    {j : Nat} (ne : j ≠ index) : ¬(actual args j).possible (site dst) := by
  unfold actual
  cases eq : args[j]? with
  | none => exact fun h => h
  | some a =>
    have m : (a,j) ∈ args.zipIdx := List.mem_zipIdx_iff_getElem?.mpr eq
    have test : disjoint a.val.src [dst] = true := by
      simpa [ne] using List.all_eq_true.mp ok (a,j) m
    exact cut _ test (by simp : dst ∈ [dst])

-- Logical result before redirecting the destination. The conservative
-- post-write result also contains the destination's original dependencies.
structure Reuse where
  callId : Nat
  callee : Nat
  index : Nat
  base : Nat
  dst : Nat
  args : List Arg
  retained : List Nat
  modes : List Mode
  selected : modes[index]? = some (.pass .linear)
  fresh : base < dst ∧ dst < callId
  dropped : index ∉ retained
  clear : siblingsClear args index dst = true

def Reuse.logical (r : Reuse) := instantiate r.callId r.retained r.args []

-- The previous result-only check follows from the sibling check and freshness.
theorem Reuse.excludes (r : Reuse) : ¬r.logical.possible (site r.dst) := by
  intro mem
  rcases mem with eq|kept
  · change site r.dst = site r.callId at eq
    have := r.fresh.2
    unfold site at eq
    omega
  · obtain ⟨a,ma,hit⟩ := (gather_iff ..).mp kept
    rw [List.append_nil] at ma
    obtain ⟨j,m,rfl⟩ := List.mem_map.mp ma
    exact siblingAbsent r.clear (by intro e; subst j; exact r.dropped m) hit

theorem Reuse.safe (r : Reuse) : disjoint r.logical [r.dst] = true := by
  simp [disjoint,r.logical.exactIds,r.excludes]

def releases (cuts : List Cut) :=
  cuts.flatMap fun c => c.locals.map (fun i => (i,c.callId))

structure Summary where
  modes : List Mode
  result : Origins
  roots : List Nat
  sites : List Nat
  cuts : List Cut
  reuse : List Reuse
  increasing : sites.Pairwise (· < ·)
  unique : ((releases cuts).map Prod.fst).Nodup
  safe : disjoint result ((releases cuts).map Prod.fst) = true

def Summary.early (s : Summary) := releases s.cuts

def Summary.keep (s : Summary) := kept s.result s.modes.length
def Summary.output (s : Summary) := returns s.result s.sites

structure Work where
  next : Nat := 0
  sites : List Nat := []
  cuts : List Cut := []
  reuse : List Reuse := []
  bounded : ∀ i ∈ sites, i ≤ next
  ordered : sites.Pairwise (· > ·)

def startWork : Work := { bounded := by simp, ordered := by simp }

-- No second walk. Only fresh extends the site list. Cut and reuse records
-- are orthogonal to numbering. All witnesses below erase.
structure Grows (a b : Work) : Prop where
  le : a.next ≤ b.next
  added : ∃ xs, b.sites = xs ++ a.sites ∧ ∀ i ∈ xs, a.next < i

theorem Grows.same {a b : Work} (n : a.next = b.next) (s : b.sites = a.sites) :
    Grows a b := ⟨Nat.le_of_eq n,[],s,by simp⟩

theorem Grows.trans {a b c : Work} (ab : Grows a b) (bc : Grows b c) : Grows a c := by
  obtain ⟨x,hx,px⟩ := ab.added
  obtain ⟨y,hy,py⟩ := bc.added
  refine ⟨Nat.le_trans ab.le bc.le,y ++ x,by simp [hy,hx],?_⟩
  intro i hi
  exact (List.mem_append.mp hi).elim (fun m => Nat.lt_of_le_of_lt ab.le (py i m)) (px i)

structure M (α : Type) where
  run : (w : Work) → Except String (α × {u : Work // Grows w u})

instance : Monad M where
  pure x := ⟨fun w => .ok (x,⟨w,.same rfl rfl⟩)⟩
  bind x f := ⟨fun w => do
    let (v,u) ← x.run w
    let (r,z) ← (f v).run u.val
    return (r,⟨z.val,u.property.trans z.property⟩)⟩

instance : MonadExceptOf String M where
  throw e := ⟨fun _ => .error e⟩
  tryCatch x f := ⟨fun w => tryCatch (x.run w) (fun e => (f e).run w)⟩

def current : M Work := ⟨fun w => .ok (w,⟨w,.same rfl rfl⟩)⟩

def recordReuse (r : Reuse) : M Unit :=
  ⟨fun w => .ok ((),⟨{w with reuse := r::w.reuse},.same rfl rfl⟩)⟩

def recordCut (c : Cut) : M Unit :=
  ⟨fun w => .ok ((),⟨{w with cuts := c::w.cuts},.same rfl rfl⟩)⟩

abbrev Table := Array (Option Summary)

def advance (w : Work) (alloc : Bool) : Work :=
  { w with next := w.next+1, sites := if alloc then (w.next+1)::w.sites else w.sites
           bounded := by
             intro i m
             split at m
             · rcases List.mem_cons.mp m with rfl|h
               · exact Nat.le_refl _
               · exact Nat.le_succ_of_le (w.bounded i h)
             · exact Nat.le_succ_of_le (w.bounded i m)
           ordered := by
             split
             · exact List.pairwise_cons.mpr ⟨fun i h => Nat.lt_succ_of_le (w.bounded i h),w.ordered⟩
             · exact w.ordered }

theorem advanceGrows (w : Work) (alloc : Bool) : Grows w (advance w alloc) := by
  refine ⟨Nat.le_succ _,?_⟩
  cases alloc
  · exact ⟨[],rfl,by simp⟩
  · exact ⟨[w.next+1],rfl,by simp⟩

def fresh (alloc := true) : M Nat :=
  ⟨fun w => .ok (w.next+1,⟨advance w alloc,advanceGrows w alloc⟩)⟩

def lookup (env : List Val) (i : Nat) : M Val := do
  let some x := env[i]? | throw "slot"
  return x

def literal : Code → Bool
  | .node .. | .pair .. => true
  | _ => false

theorem selectedMode {args : List Arg} {ms : List Mode} {arg m i}
    (mem : ((arg,m),i) ∈ (args.zip ms).zipIdx) : ms[i]? = some m := by
  have h := List.mem_zipIdx_iff_getElem?.mp mem
  obtain ⟨lt,e⟩ := List.getElem?_eq_some_iff.mp h
  rw [List.getElem_zip] at e
  exact List.getElem?_eq_some_iff.mpr ⟨by simp at lt; omega, (Prod.mk.inj e).2⟩

def invoke (table : Table) (base j : Nat) (args : List Arg) : M Val := do
  let some (some fn) := table[j]? | throw "unknown callee"
  unless args.length == fn.modes.length do throw "partial application"
  let id ← fresh
  let mut extra := []
  let mut gone := []
  let mut target := false
  for mem : entry in (args.zip fn.modes).zipIdx do
    let arg := entry.1.1
    let m := entry.1.2
    let i := entry.2
    if dropped : i ∈ fn.keep then continue
    else if chosen : (!target && !fn.roots.isEmpty && arg.direct && m == .pass .linear) = true then
      target := true
      extra := [arg.val.src]
      let [dst] := arg.val.roots | throw "expected a constructed destination"
      if f : base < dst ∧ dst < id then
        if s : siblingsClear args i dst = true then
          have linear : m = .pass .linear := eq_of_beq (Bool.and_eq_true_iff.mp chosen).2
          recordReuse ⟨id,j,i,base,dst,args,fn.keep,fn.modes,
            (selectedMode mem).trans (congrArg some linear),f,dropped,s⟩
        else throw "destination reachable from another argument"
      else throw "destination outside argument range"
    else
      gone := arg.locals ++ gone
  let out := instantiate id fn.keep args extra
  let nested := (← current).cuts
  let localOnly := gone.filter fun i => !nested.any fun c => c.locals.contains i
  unless localOnly.isEmpty do
    if h : disjoint out localOnly = true then
      if r : within base id localOnly then
        recordCut ⟨base,id,localOnly,out,h,r⟩
      else throw "release outside argument range"
    else throw "short-lived argument escapes"
  return {src := out}

def flatten : Code → List Code → Code × List Code
  | .call f x, xs => flatten f (x::xs)
  | f, xs => (f,xs)

def bind (body : Code) (xs env : List Val) : Except String (Code × List Val) := do
  let mut t := body
  let mut g := env
  for x in xs do
    let .fn b := t | throw "missing binder"
    t := b
    g := x::g
  return (t,g)

def make (xs : List Val) : M Val := do
  let i ← fresh
  return {src := merge (single (site i)) (gather (xs.map Val.src)), roots := [i]}

def since (w : Work) (base : Nat) := w.sites.takeWhile (· > base)

def scan (table : Table) (params : List Val) : Nat → List Val → Bool → Code → M Val
  | 0, _, _, _ => throw "analysis depth"
  | fuel+1, env, top, e => do
    let go := scan table params fuel env false
    match e with
    | .absent => return {src := empty}
    | .slot i =>
      let v ← lookup env i
      if let some j := v.global then invoke table (← current).next j [] else return {src := v.src}
    | .node _ _ xs => make (← xs.mapM go)
    | .pair _ _ x y => make [← go x,← go y]
    | .split x b =>
      let field : Val := {src := (← go x).src}
      scan table params fuel (field::field::env) false b
    | .call .. =>
      let start := (← current).next
      let (head,xs) := flatten e []
      let args ← xs.mapM fun x => do
        let base := (← current).next
        let v ← go x
        return Arg.mk v (literal x) (since (← current) base)
      match head with
      | .slot i =>
        let some j := (← lookup env i).global | throw "indirect call"
        invoke table start j args
      | .fn .. =>
        let (b,g) ← ofExcept (bind head (args.map Arg.val) env)
        scan table params fuel g false b
      | _ => throw "higher order"
    | .fn .. => throw "escaping closure"
    | .elim routes arms x =>
      unless !arms.isEmpty && routes.length == arms.length do throw "invalid branches"
      if routes.any (·.any id) then
        let .slot i := x | throw "recursive subject"
        unless top && i < params.length do throw "nested recursion"
      let subject ← go x
      let _ ← fresh false
      let results ← (routes.zip arms).mapM fun (bits,arm) => do
        let mut fields : Array Val := #[]
        for bit in bits do
          fields := fields.push {src := subject.src}
          if bit then
            let id ← fresh
            fields := fields.push {src := merge (single (site id)) (gather (params.map Val.src))}
        let (b,g) ← ofExcept (bind arm fields.toList env)
        scan table params fuel g false b
      let roots := if results.any (·.roots.isEmpty) then [] else results.flatMap Val.roots
      return {src := gather (results.map Val.src),roots}

def analyze (table : Table) (ms : List Mode) (code : Code) : Except String Summary := do
  let params := (List.range ms.length).map fun i => Val.mk (single (param i)) [] none
  let globals := (List.range table.size).reverse.map fun i => Val.mk empty [] (some i)
  let (body,env) ← bind code params globals
  let (v,final) ← (scan table params Yuta.Term.limit env true body).run startWork
  let w := final.val
  if h : disjoint v.src ((releases w.cuts).map Prod.fst) = true then
    if u : ((releases w.cuts).map Prod.fst).Nodup then
      return ⟨ms,v.src,v.roots,w.sites.reverse,w.cuts,w.reuse.reverse,List.pairwise_reverse.mpr w.ordered,u,h⟩
    else throw "duplicate release"
  else throw "temporary reaches return"

end AutoRegion.Infer

namespace AutoRegion.Infer
-- A returned field still points into the argument at site 1. Losing it
-- at this call is illegal even when a later consumer returns a scalar.
private def box : Arg := ⟨{src := single (site 1)},true,[1]⟩
example : disjoint (instantiate 2 [0] [box] []) [1] = false := by decide
example : disjoint (instantiate 3 [] [box] []) [1] = true := by decide
example : disjoint (instantiate 2 [] [box] [box.val.src]) [1] = false := by decide
end AutoRegion.Infer
