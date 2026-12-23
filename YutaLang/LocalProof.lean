import YutaLang.Replay
import YutaLang.Symbolic

namespace YutaLang.LocalProof
open Rows Laws Std.Internal.Parsec Std.Internal.Parsec.String

-- A small proof calculus for a checked, named, unary dataflow path.
inductive Obligation where
  | equations (gs : List Goal)
  | order (n : Nat) (enum : List String) (claims : List (String × Replay.Claim))

structure Task where
  owner : String
  sig : Signature
  lib : File
  project : Project
  rules : List Goal
  goal : Obligation

def coverage (s : Contract) (sig : Signature) (gs : List Goal)
    (fs : List Rows.Family) : E Unit := do
  -- Check the proposed partition independently of the path proofs.
  -- Reconstructing each input checks coverage, overlap and linearity.
  let arms := gs.map fun g =>
    let .call x xs := g.input
    (⟨x,xs,g.input⟩ : Arm)
  let avoid := fs.flatMap Family.names ++ [sig.fn] ++ gs.flatMap (·.vars)
  let some arg := (List.range (avoid.length+1)).map (fun i => s!"cover{i}") |>.find?
    (fun x => !avoid.contains x) | throw "no fresh binder"
  let _ ← compileProject 256 ⟨s.owner,"Coverage",s.types,[{sig with output := sig.input}],
    [⟨sig.fn,arg,.branches .inspect arms⟩],[]⟩
  return ()

def prepare (target spec impl proof : String) : E Task := do
  let (lib,project) ← Laws.verify spec impl proof
  let rules ← goals (← readSpec spec)
  match (ws *> Replay.targetP <* eof).run target with
  | .ok t =>
    unless t.source == lib.spec do throw "wrong library"
    unless t.sig.input == t.sig.output do throw "expected an endomorphism"
    let .call row [] := t.sig.input | throw "expected a closed row"
    let some d := lib.types.find? (·.name == row) | throw "unknown row"
    let [.call _ fields] := d.ctors | throw "expected one constructor"
    let .call key [] :: _ := fields | throw "expected nonempty row"
    unless d.params.isEmpty && fields.all (· == .call key []) do throw "expected homogeneous row"
    let some en := lib.types.find? (·.name == key) | throw "unknown field type"
    unless en.params.isEmpty && en.ctors.all (fun | .call _ xs => xs.isEmpty) do
      throw "expected an enumeration"
    let enum := en.ctors.map fun | .call x _ => x
    if t.laws.isEmpty then throw "no claims"
    unique "law" (t.laws.map Prod.fst)
    for (_,c) in t.laws do
      if let .le a b := c then
        unless a < fields.length && b < fields.length do throw "position outside row"
    return ⟨t.owner,t.sig,lib,project,rules,.order fields.length enum t.laws⟩
  | .error _ =>
    let s ← readSpec target
    let [sig] := s.sigs | throw "expected one composite"
    let fs ← s.types.foldlM (fun fs d => do return fs ++ [← declareIn fs d]) []
    let actual ← lib.types.foldlM (fun fs d => do return fs ++ [← declareIn fs d]) []
    unless fs = actual do throw "incompatible type declarations"
    let gs ← goals s
    coverage s sig gs fs
    return ⟨s.owner,sig,lib,project,rules,.equations gs⟩

-- Only instantiate quantified variables of the local lemma. A variable
-- of the caller may NOT be specialized to fit the lemma.
private partial def bindPattern (vars : List String) : Node → Node → Option Symbolic.Bindings
  | .call x xs, v@(.call y ys) => do
    if vars.contains x then return [(x,v)]
    guard (x == y && xs.length == ys.length)
    return (← (xs.zip ys).mapM fun (a,b) => bindPattern vars a b).flatten

def applyLaw (g : Goal) (v : Node) : Option Node := do
  let env ← bindPattern g.vars g.input v
  return Symbolic.subst env g.output

-- R i j means that slot i is known to be <= slot j.
abbrev Rel := Nat → Nat → Bool

def lower (r : Rel) (a b i j : Nat) : Bool :=
  if i == a then r a j || r b j else if i == b then r a j && r b j else r i j

def transfer (r : Rel) (a b i j : Nat) : Bool :=
  if i == j then true else if j == a then lower r a b i a && lower r a b i b
  else if j == b then lower r a b i a || lower r a b i b
  else lower r a b i j

def exchange (x : Nat → Nat) (a b i : Nat) :=
  if i == a then min (x a) (x b) else if i == b then max (x a) (x b) else x i

theorem transferSound {r : Rel} {x : Nat → Nat}
    (ok : ∀ i j, r i j = true → x i ≤ x j) (a b i j : Nat)
    (h : transfer r a b i j = true) : exchange x a b i ≤ exchange x a b j := by
  by_cases same : i = j
  · subst j; exact Nat.le_refl _
  have left : ∀ k, lower r a b i k = true → exchange x a b i ≤ x k := by
    intro k hk
    unfold lower at hk
    unfold exchange
    split at hk
    · rename_i eq
      rw [ite_eq_left eq]
      rcases Bool.or_eq_true_iff.mp hk with ha|hb
      · exact Nat.le_trans (Nat.min_le_left _ _) (ok _ _ ha)
      · exact Nat.le_trans (Nat.min_le_right _ _) (ok _ _ hb)
    · rename_i ne
      rw [ite_eq_right ne]
      split at hk
      · rename_i eq
        rw [ite_eq_left eq]
        obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp hk
        exact Nat.max_le.mpr ⟨ok _ _ ha,ok _ _ hb⟩
      · rename_i ne'
        rw [ite_eq_right ne']
        exact ok _ _ hk
  rw [transfer,ite_eq_right (by simp [same])] at h
  change _ ≤ (if j == a then min (x a) (x b) else if j == b then max (x a) (x b) else x j)
  split at h
  · rename_i eq
    rw [ite_eq_left eq]
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp h
    exact Nat.le_min.mpr ⟨left _ ha,left _ hb⟩
  · rename_i ne
    rw [ite_eq_right ne]
    split at h
    · rename_i eq
      rw [ite_eq_left eq]
      rcases Bool.or_eq_true_iff.mp h with ha|hb
      · exact Nat.le_trans (left _ ha) (Nat.le_max_left _ _)
      · exact Nat.le_trans (left _ hb) (Nat.le_max_right _ _)
    · rename_i ne'
      rw [ite_eq_right ne']
      exact left _ h

-- Check all branches of a component once, on constructor equations
-- with symbolic untouched slots, not on the product of all slot values.
def permutes (g : Goal) : Bool :=
  let .call _ xs := g.input
  let .call _ ys := g.output
  let names := fun (ns : List Node) => ns.map (fun | .call x _ => x)
  (names xs).mergeSort == (names ys).mergeSort

def comparator (enum : List String) (a b : Nat) (g : Goal) : Bool := Id.run do
  let .call _ xs := g.input
  let .call _ ys := g.output
  let some (.call x []) := xs[a]? | return false
  let some (.call y []) := xs[b]? | return false
  unless enum.contains x && enum.contains y do return false
  let expected := if enum.idxOf x ≤ enum.idxOf y then xs else
    (xs.set a (.call y [])).set b (.call x [])
  return expected == ys


inductive Step where
  | onInput (pattern : Node)
  | use (law : String) (index : Nat)
  | compare (fn : String) (a b : Nat)
  | permute (fn : String)
  deriving BEq

private def stepP : Parser Step := do
  if (← optional (kw "on")).isSome then return .onInput (← nodeP)
  if (← optional (kw "use")).isSome then
    let name ← nameP
    sym "("
    let i ← Replay.natP
    sym ")"
    return .use name i
  if (← optional (kw "permute")).isSome then return .permute (← nameP)
  kw "compare"
  let name ← nameP
  sym "("
  let a ← Replay.natP
  sym ","
  let b ← Replay.natP
  sym ")"
  return .compare name a b

private def proofP (t : Task) (provider : String) : Parser (List (String × List Step)) := do
  kw "Proof"
  let _ ← nameP
  sym ":"
  kw "Spec"
  sym "."
  unless (← nameP) == t.owner do fail "wrong proof target"
  kw "for"
  kw "Impl"
  sym "."
  unless (← nameP) == provider do fail "wrong provider"
  sym "{"
  let ps ← many (do
    kw "fn"
    let x ← nameP
    sym "{"
    let steps ← many (stepP <* sym ";")
    sym "}"
    pure (x,steps.toList))
  sym "}"
  return ps.toList

def rulesFor (t : Task) (name : String) := t.rules.filter (·.fn == name)

abbrev Matrix := Array (Array Bool)

def matrix (n : Nat) (r : Rel) : Matrix :=
  Array.ofFn fun (i : Fin n) => Array.ofFn fun (j : Fin n) => r i.val j.val

def readFact (m : Matrix) : Rel :=
  fun i j => ((m[i]?.getD #[])[j]?).getD false

-- Materialize each intermediate matrix once before the next step.
def propagate (n : Nat) (m : Matrix) (p : Nat × Nat) :=
  matrix n (transfer (readFact m) p.1 p.2)

theorem propagateSound (n : Nat) (ps : List (Nat × Nat)) (m : Matrix) (x : Nat → Nat)
    (ok : ∀ i j, readFact m i j = true → x i ≤ x j) (i j : Nat)
    (cert : readFact (ps.foldl (propagate n) m) i j = true) :
    let y := ps.foldl (fun v p => exchange v p.1 p.2) x
    y i ≤ y j := by
  induction ps generalizing m x with
  | nil => exact ok i j cert
  | cons p ps ih =>
    refine ih (propagate n m p) (exchange x p.1 p.2) ?_ cert
    intro u v huv
    apply transferSound ok
    by_cases hu : u < n
    · by_cases hv : v < n
      · simpa [propagate,matrix,readFact,hu,hv] using huv
      · simp [propagate,matrix,readFact,hu,hv] at huv
    · simp [propagate,matrix,readFact,hu] at huv

private def checkOrder (t : Task) (n : Nat) (enum : List String)
    (claims : List (String × Replay.Claim)) (chain : List String) (steps : List Step) : E Unit := do
  unless chain.length == steps.length do throw "missing order step"
  let mut facts := matrix n (fun i j => i == j)
  let mut checked : List Step := []
  for (name,st) in chain.zip steps do
    let fresh := !checked.contains st
    if fresh then
      let some s := t.lib.signatures.find? (·.fn == name) | throw "unknown component"
      unless s.input == t.sig.input && s.output == t.sig.output do throw "non-row operation"
      let gs := rulesFor t name
      if gs.isEmpty || !gs.all permutes then throw s!"{name}: not a local permutation"
      checked := st::checked
    match st with
    | .compare fn a b =>
      unless fn == name && a < n && b < n && a != b do throw "wrong comparator reference"
      if fresh && !(rulesFor t name).all (comparator enum a b) then throw s!"{name}: unproved comparator"
      facts := propagate n facts (a,b)
    | .permute fn =>
      unless fn == name do throw "wrong permutation reference"
      facts := matrix n (fun i j => i == j)
    | _ => throw "expected comparator or permutation"
  for (law,c) in claims do
    if let .le i j := c then
      unless readFact facts i j do throw s!"{law}: order unresolved ({i}, {j})"

-- Refinements are propositions about a partition of the original domain.
-- Check that partition independently; an arbitrary sample is not a split.
private def refined (t : Task) (gs : List Goal) (ps : List (String × List Step)) :
    E (List (Goal × List Step)) := do
  if !ps.any (fun p => match p.2 with | .onInput _ :: _ => true | _ => false) then
    unless ps.length == gs.length do throw "incomplete path proof"
    return ← (ps.zip gs).mapM fun ((law,steps),g) => do
      unless law == g.law do throw "wrong path proof"
      pure (g,steps)
  let mut laws := []
  let mut paths := []
  for (name,steps) in ps, i in [:ps.length] do
    let .onInput x :: rest := steps | throw "missing input refinement"
    let some g := gs.find? (fun g => g.law == name && (applyLaw g x).isSome)
      | throw s!"{name}: outside target pattern"
    let some y := applyLaw g x | throw "cannot instantiate target"
    laws := (⟨s!"branch{i}",t.sig.fn,x,y,none⟩ : Law)::laws
    paths := (⟨name,t.sig.fn,x,y,[]⟩,rest)::paths
  let s : Contract := ⟨t.owner,t.lib.types,[t.sig],laws.reverse⟩
  let pieces ← goals s
  unless pieces.length == ps.length do throw "input refinement must bind all live fields"
  coverage s t.sig pieces t.project.families
  return paths.reverse

def verify (t : Task) (impl proof : String) : E Project := do
  let f ← (ws *> implP ⟨t.owner,[],[t.sig],[]⟩ <* eof).run impl
  unless f.internalSigs.isEmpty do throw "internal declarations unsupported in this mode"
  let [⟨fn,arg,.calls expr⟩] := f.definitions | throw "expected one chain"
  unless fn == t.sig.fn do throw "wrong operation"
  let chain ← Rows.calls arg expr
  if chain.isEmpty then throw "empty chain"
  let linked ← t.project.attach t.lib.spec t.sig arg chain
  let ps ← (ws *> proofP t f.impl <* eof).run proof
  match t.goal with
  | .order n enum claims =>
    let [(x,steps)] := ps | throw "expected one order derivation"
    unless x == fn do throw "wrong derivation"
    checkOrder t n enum claims chain steps
  | .equations gs =>
    for (g,steps) in ← refined t gs ps do
      let law := g.law
      unless steps.length == chain.length do throw "wrong path proof"
      let mut v := g.input
      for (name,st) in chain.zip steps do
        let .use l i := st | throw "expected a local equation"
        let some rule := (rulesFor t name)[i]? | throw "unknown local equation"
        unless l == rule.law do throw "wrong local law"
        let some result := applyLaw rule v | throw s!"{law}: {l} does not apply"
        v := result
      unless v == g.output do throw s!"{law}: wrong symbolic result"
  return linked

def load (target spec impl proof : String) : IO (E Task) := do
  return prepare (← IO.FS.readFile target) (← IO.FS.readFile spec)
    (← IO.FS.readFile impl) (← IO.FS.readFile proof)

def cli (args : List String) : IO UInt32 := do
  let target::spec::impl::proof::dir::rest := args |
    IO.eprintln "usage: yuta local TARGET SPEC IMPL PROOF DIR [INPUT]"; return 2
  try
    let t ← load target spec impl proof
    let path := System.FilePath.mk dir
    let code ← IO.FS.readFile (path / "Impl.yuta")
    let cert ← IO.FS.readFile (path / "Proof.yuta")
    let result := t.bind fun task => do
      let linked ← verify task code cert
      match rest with
      | [] => return s!"verified {task.owner}.{task.sig.fn} by local composition"
      | [x] => invoke 256 65536 linked task.sig.fn x
      | _ => throw "expected zero or one input"
    match result with
    | .ok s => IO.println s; return 0
    | .error e => IO.eprintln e; return 1
  catch e =>
    IO.eprintln e
    return 1

end YutaLang.LocalProof
