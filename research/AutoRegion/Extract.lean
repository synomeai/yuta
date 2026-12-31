import Yuta.Surface.Observation
import Inference
import Unified
import Yuta.Surface.Closed
import Yuta.Surface.Parse
import Lean.Data.Json

open Surface Surface.Machine Yuta.Admission Yuta.Term YutaUsage
open Lean (Json toJson)
namespace AutoRegion

-- A witness already stored in Kernel.module.built. No second walk of the checker.
theorem entryOK {d items} (built : Built d items) {i : Nat} {item}
    (atIndex : items[i]? = some item) :
    ItemOK d (scope (items.drop (i+1))) item := by
  induction built generalizing i with
  | nil => simp at atIndex
  | cons _ valid ih =>
    cases i with
    | zero => simp at atIndex; subst item; exact valid
    | succ i => exact ih (by simpa using atIndex)

-- Preserve the actual mode as data, and retain the budget as an erased proof.
def Certified (d : Fams) (s : Yuta.Admission.Scope) (t : Expr) : Prop :=
  ∃ u, Admit d s true t u

theorem nextBinder {d s k m a t} (cert : Certified d s (.lam k m a t)) :
    ∃ v, Admit d (s.bind ⟨m,s.at_ a⟩) true t v ∧ Fits m (v 0) ∧
      (m = .pass .linear → (v 0).get 1 = .once) := by
  obtain ⟨_,h⟩ := cert
  cases h with
  | useLam _ _ sub bill =>
    have fit := (bill rfl).1
    refine ⟨_,sub,fit,?_⟩
    intro e
    subst m
    rw [fit.exact rfl]
    rfl

-- Tie the entire mode vector to this definition, in binder order.
inductive Bound (d : Fams) : Yuta.Admission.Scope → Expr → List Mode → Prop where
  | stop : Certified d s t → (∀ k m a b, t ≠ .lam k m a b) → Bound d s t []
  | more : Certified d s (.lam k m a t) →
      (∃ v, Admit d (s.bind ⟨m,s.at_ a⟩) true t v ∧ Fits m (v 0) ∧
        (m = .pass .linear → (v 0).get 1 = .once)) →
      Bound d (s.bind ⟨m,s.at_ a⟩) t ms → Bound d s (.lam k m a t) (m::ms)

def params : Expr → List Mode
  | .lam _ m _ body => m :: params body
  | _ => []

theorem exactParams {d s} (t : Expr) (cert : Certified d s t) : Bound d s t (params t) := by
  cases t with
  | lam k m a body =>
    obtain ⟨v,h,fit,one⟩ := nextBinder cert
    exact .more cert ⟨v,h,fit,one⟩ (exactParams body ⟨v,h⟩)
  | _ => exact .stop cert (by intros; intro e; cases e)
termination_by sizeOf t

def modes {d s} (t : Expr) (cert : Certified d s t) : {ms // Bound d s t ms} :=
  ⟨params t,exactParams t cert⟩

def mode : Mode → String
  | .pass .linear => "once" | .pass .reuse => "reuse"
  | .pass .ghostReuse => "ghost" | .pass .erased => "erased"
  | .index => "index" | .copied => "copied"

def arr (xs : List Json) := Json.arr xs.toArray

partial def encode : Code → Json
  | .slot i => arr ["slot",toJson i]
  | .absent => arr ["absent"]
  | .node k j xs => arr ["node",k,toJson j,arr (xs.map encode)]
  | .pair _ _ x y => arr ["pair",encode x,encode y]
  | .split x body => arr ["split",encode x,encode body]
  | .fn body => arr ["fn",encode body]
  | .call f x => arr ["call",encode f,encode x]
  | .elim routes arms x => arr ["elim",toJson routes,arr (arms.map encode),encode x]

def contract (s : Infer.Summary) : Json :=
  Lean.Json.mkObj [
    ("modes",toJson (s.modes.map mode)), ("keep",toJson s.keep), ("roots",toJson s.roots), ("sites",toJson s.sites),
    ("output",toJson s.output), ("early",toJson s.early),
    ("reuse",arr (s.reuse.map fun r => toJson [r.callId,r.callee,r.index]))]

def extract (d : Kernel) (original : Code) (i : Nat) (prior : Infer.Table) (raw := false) (fuse : Option Nat := none)
    (defs : Option Cross.Table := none) (pass := Cross.prepare) : Except String (Json × Option Infer.Summary × Option Code) := do
  let items := d.module.items
  match found : items[i]? with
  | none => throw "missing declaration"
  | some it =>
    match body : it.body with
    | none => return (.null,none,none)
    | some t => do
      if !it.mode.live then return (.null,none,none)
      if live : it.mode.consumes = true then
        let rest := items.drop (i+1)
        have ok := entryOK d.module.built found
        have cert : Certified d.fams (scope rest) t := by
          obtain ⟨_,_,u,h,_⟩ := ok.body t body
          rw [live] at h
          exact ⟨u,h⟩
        let ms := modes t cert
        let tags := ms.val
        let code := match fuse,defs with
          | some width,some tab =>
            pass (width-2) Yuta.Term.limit tab tags.length original
          | some width,none => Fusion.prepare (width-2) Yuta.Term.limit tags.length original
          | none,_ => original
        let summary := if raw then none else (Infer.analyze prior tags code).toOption
        return (arr [toJson (tags.map mode),encode code,toJson (summary.map contract)],summary,some original)
      else return (.null,none,none)

partial def value : Machine.Value → Json
  | .absent => .null
  | .node k j xs => arr [k,toJson j,arr (xs.map value)]
  | .pair _ _ x y => arr ["@",toJson 0,arr [value x,value y]]
  | .fn .. => "function"

-- Test input elaboration follows World.run. None of these samples enter extract.
def sample (w : World) (key : String) (inputs : List String) : Except String Json := do
  let some e := w.fns.lookup key | throw "unknown function"
  let .done f := e.state | throw "unfinished"
  let mut world := w
  let mut ty := f.ty
  let mut call := Expr.global f.key
  let mut args := #[]
  for src in inputs do
    let .pi _ m a t ← Yuta.Term.compute ty | throw "arity"
    let (x,w') ← {world with shorts := {}}.step (do full (← check {mods := e.scope} (← parseTerm src) a))
    world := w'
    call := .app call x
    ty := Yuta.Term.subst [x] t
    let v ← if m.live then value <$> world.env.kernel.load x else pure .null
    args := args.push v
  let d := world.env.kernel
  unless d.accepts call ty do throw "input rejected"
  return arr [.arr args,value (← d.load call),← w.run key inputs]

end AutoRegion
open AutoRegion

def main (args : List String) : IO Unit := do
  let unified := args.head? == some "--unified"
  let deforest := unified || args.head? == some "--deforest"
  let pass := if unified then Cut.prepare else if deforest then Deforest.prepare else Cross.prepare
  let cross := deforest || args.head? == some "--cross"
  let fused := cross || args.head? == some "--fused"
  let raw := fused || args.head? == some "--raw"
  let [path,key] := (if raw then args.tail else args) | throw (IO.userError "expected FILE Module.function")
  let ms ← IO.ofExcept (parse path (← IO.FS.readFile path))
  let c ← IO.ofExcept (do (release (← certify build ms)).close)
  let d := c.world.env.kernel
  let some e := c.world.fns.lookup key | throw (IO.userError "unknown function")
  let .done f := e.state | throw (IO.userError "unfinished")
  if f.law then throw (IO.userError "law")
  let some l := d.level.get? f.key | throw (IO.userError "missing entry")
  let width := d.families.families.foldl (fun n (_,_,fam) => fam.rows.foldl (fun n row => max n row.fields.length) n) 2
  let fuse := if fused then some width else none
  -- foldEntries visits declarations oldest first, the same order as the
  -- summaries. Skip declarations newer than the requested function.
  let m := d.module
  let roots := List.replicate (m.items.length - (l+1)) false ++ List.replicate (l+1) true
  let codes ← IO.ofExcept (Machine.Direct.foldEntries (D := d.fams) (M := Yuta.Term.E)
    (#[] : Array Code) (·.push .absent)
    (fun acc _ fragment => .ok (acc.push fragment.code)) m.items m.entries m.stored roots)
  let mut prior : Infer.Table := #[]
  let mut table := #[]
  let mut defs : Cross.Table := []
  for j in [:l+1] do
    let some code := codes[j]? | throw (IO.userError "missing declaration")
    let (entry,summary,original) ← IO.ofExcept (extract d code (d.module.items.length-1-j) prior raw fuse
      (if cross then some defs else none) pass)
    if cross then defs := original::defs
    prior := prior.push summary
    table := table.push entry
  IO.println (arr [toJson width,.arr table,toJson f.names.length]).compress
  let lines := (← (← IO.getStdin).readToEnd).splitOn "\n"
  for line in lines do
    unless line.isEmpty do
      IO.println (← IO.ofExcept (sample c.world key (line.splitOn "\t"))).compress
