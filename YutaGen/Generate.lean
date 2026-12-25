import YutaGen.Guided

namespace YutaGen
open YutaCore YutaUsage YutaLang

private def mode : Mode → String
  | .index => "index"
  | .pass .linear => "linear"
  | .pass .reuse => "reuse"
  | .pass .erased => "erase"
  | .pass .ghostReuse => "ghost"

private def calls : Calls → String
  | .once => "once"
  | .many => "many"

private def fresh (xs : List String) (base := "x") : String :=
  ((List.range (xs.length+1)).map (fun i => base ++ toString i)).find? (fun x => !xs.contains x)
    |>.getD "_fresh"

private abbrev Names (n : Nat) := List (Term n × String)
private def liftNames (ns : Names n) : Names (n+1) := ns.map fun (t,x) => (wk t,x)

-- Recover transparent abbreviations whose type parameters are in scope.
-- These are only printing hints. The emitted text is parsed and checked again.
private def hints (ds : Defs) (xs : List String) (n : Nat) : Names n := Id.run do
  let mut result := []
  for (label,t) in ds do
    if xs.contains label then continue
    let mut term := ren (m := n) Fin.elim0 t
    let mut args := []
    for name in xs.reverse do
      let .lam _ .index (.univ _) b := term | break
      let i := xs.idxOf name
      if h : i < n then
        term := inst b (.var ⟨i,h⟩)
        args := args ++ [name]
    if let .ok nf := YutaCheck.norm 16 term then
      if let .sigma .. := nf.val then
        let suffix := if args.isEmpty then "" else "(" ++ String.intercalate ", " args ++ ")"
        result := (nf.val,label ++ suffix)::result
  return result

private def render (xs : List String) (ns : Names n) (t : Term n) (args : List String := []) : String :=
  match t with
  | .app f a => render xs ns f (render xs ns a [] :: args)
  | t =>
    let x := fresh xs
    let y := fresh (x::xs)
    let head := match t with
      | .univ i => s!"U{i}"
      | .var i => xs[i.val]?.getD "_unbound"
      | .pi k b a body =>
        s!"(pi {calls k} {mode b} {x}: {render xs ns a []}. {render (x::xs) (liftNames ns) body []})"
      | .lam k b a body =>
        s!"(lam {calls k} {mode b} {x}: {render xs ns a []}. {render (x::xs) (liftNames ns) body []})"
      | .sigma b c a body =>
        match ns.find? (fun e => e.1 == t) with
        | some (_,s) => s
        | none => s!"(sig {mode b} {mode c} {x}: {render xs ns a []}. {render (x::xs) (liftNames ns) body []})"
      | .pack s l r => s!"pack({render xs ns s []}, {render xs ns l []}, {render xs ns r []})"
      | .split p m b =>
        let w := fresh xs "whole"
        s!"split({render xs ns p []}, {w}: {render (w::xs) (liftNames ns) m []}, {x}, {y}, {render (y::x::xs) (liftNames (liftNames ns)) b []})"
      | .app .. => "_unreachable"
    if args.isEmpty then head else
      let sep := if args.length > 3 then ",\n      " else ", "
      head ++ "(" ++ String.intercalate sep args ++ ")"

private def body (ds : Defs) (xs : List String) : List String → Term n → E String
  | [], t => return render xs (hints ds xs n) t
  | x::args, .lam _ _ _ t => body ds (x::xs) args t
  | _, _ => throw "unsupported parameter spine"

structure Draft where
  defs : Defs
  impl : List String := []
  proof : List String := []

private def evidence (s : Slot) : Bool :=
  s.mode == .pass .erased || s.mode == .pass .ghostReuse

private def requiresImpl (g : Telescope) : Bool :=
  let indices := List.finRange g.n
  indices.any fun i => evidence (g.slots i) && indices.any fun j =>
    !evidence (g.slots j) && YutaLink.mentions (lookup g.ctx i) j

def Draft.files (d : Draft) (name : String) (dependent : Bool) (provider := "Write") : List (String × String) := Id.run do
  let mut fs := []
  if !d.impl.isEmpty then
    fs := [("Write.yuta","Impl Write : Spec." ++ name ++ " {\n" ++ String.join d.impl ++ "}\n")]
  if !d.proof.isEmpty then
    let targets := if dependent then " for Impl." ++ provider else ""
    fs := fs ++ [("Guarantees.yuta","Proof Guarantees : Spec." ++ name ++ targets ++
      " {\n" ++ String.join d.proof ++ "}\n")]
  return fs

-- Reconstruct the ordinary surface term including the original parameter
-- annotations. Its checked image specializes subsequent obligations.
def extend (fuel : Nat) (aliases : Defs) (d : Draft) (s : Slot) (ty t : Term 0) : E (Option Draft) := do
  let args := s.params.map (·.name)
  let text ← body aliases [] args t
  let raw ← (Std.Internal.Parsec.String.Parser.run (expr <* Std.Internal.Parsec.eof) text)
  let value ← lower d.defs [] 0 (bindParams true s.params raw)
  match YutaCheck.check fuel .nil value ty with
  | .error .unknown => throw "unknown during candidate check"
  | .error (.rejected _) => return none
  | .ok _ =>
    let argText := if args.isEmpty then "" else "(" ++ String.intercalate ", " args ++ ")"
    let pretty := (text.replace ". (lam " ".\n        (lam ").replace ". split(" ".\n          split("
    let f := "  fn " ++ s.name ++ argText ++ " {\n    " ++ pretty ++ "\n  }\n"
    let next := {d with defs := (s.name,value)::d.defs}
    if evidence s then
      return some {next with proof := next.proof ++ [f]}
    return some {next with impl := next.impl ++ [f]}

structure Solution where
  files : List (String × String)
  checked : Output

structure Report where
  defs : Defs
  stats : List String
  results : List Solution

-- A checked single-operation provider can fill the first slot verbatim.
-- The remaining holes follow exactly the usual search and final recheck.
def complete (src : String) (fuel : Nat)
    (fixed : Option (String × Term 0) := none) (guided := false) : E Report := do
  let [.spec name fields] ← parse src | throw "expected exactly one Spec"
  let spec ← prepareSpec fuel name fields
  let mut drafts := [Draft.mk spec.defs [] []]
  let mut stats := []
  let mut pending := (List.finRange spec.tel.n).reverse
  if let some (_,value) := fixed then
    let [i,j] := pending | throw "expected an operation and its law"
    let op := spec.tel.slots i
    unless !evidence op && evidence (spec.tel.slots j) do throw "expected operation before evidence"
    drafts := [⟨(op.name,value)::spec.defs,[],[]⟩]
    stats := [s!"{op.name}: supplied"]
    pending := [j]
  let mut guidedBatch := none
  if guided && fixed.isNone then
    if let [i,j] := pending then
      let op := spec.tel.slots i
      let law := spec.tel.slots j
      if !evidence op && evidence law then
        let ty ← lower spec.defs [] 0 op.signature
        let obligation ← lower spec.defs [op.name] 1 law.signature
        guidedBatch := Guided.guide fuel ty obligation
    stats := [match guidedBatch with
      | some batch => s!"guided: diagonal probes={batch.probes} retained={batch.terms.length}"
      | none => "guided: fallback"]
  for i in pending do
    let s := spec.tel.slots i
    let mut next := []
    let mut count := 0
    for d in drafts do
      let ty ← lower d.defs [] 0 s.signature
      let terms ← match guidedBatch with
        | some batch => pure batch.terms
        | none => candidates fuel ty
      count := count + terms.length
      for t in terms do
        if let some x ← extend fuel spec.defs d s ty t then next := x::next
    guidedBatch := none
    stats := stats ++ [s!"{s.name}: goals={drafts.length} candidates={count} checked={next.length}"]
    drafts := next.reverse
  let mut results := []
  for d in drafts do
    let files ← match fixed with
      | none => pure (d.files name (requiresImpl spec.tel))
      | some (source,_) => do
        let [.provider p] ← parse source | throw "expected one provider"
        pure (("Write.yuta",source)::d.files name (requiresImpl spec.tel) p.name)
    let providers ← files.mapM (fun (_,text) => parse text)
    let pkg ← load fuel (.spec name fields :: providers.flatten) name
    let out ← assemble fuel pkg (pkg.providers.map (·.label))
    results := ⟨files,out⟩ :: results
  return ⟨spec.defs,stats,results.reverse⟩

def generate (src : String) (fuel := 16) : E Report := complete src fuel

end YutaGen
