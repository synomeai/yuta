import Yuta.Surface.Recheck
import Yuta.Surface.Versions
import Yuta.Surface.Dependencies
import Yuta.Surface.Partition

namespace Surface.Recheck
/-- An editor may ask for independent judgments inside open Specs.
These reports certify their own inputs only. A whole program still goes
through the ordinary link, completeness check and rereading pass. -/
structure Boundary where
  source : List (String × Resolved)
  kernel : List (String × List String)

def Boundary.next (b : Boundary) (k : String) : List String :=
  ((b.source.lookup k).map (·.item.uses)).getD [] ++ (b.kernel.lookup k).getD []

def Boundary.retain (b : Boundary) (roots : List String) :=
  Names.walk b.next roots (b.source.map Prod.fst)

theorem Boundary.exact (b : Boundary) (roots : List String) (k : String) :
    k ∈ b.retain roots ↔ Names.Reach b.next roots (b.source.map Prod.fst) k :=
  Names.walk_iff ..

theorem Boundary.least (b : Boundary) (roots keep : List String)
    (start : ∀ x ∈ roots, x ∈ b.source.map Prod.fst → x ∈ keep)
    (closed : ∀ x ∈ keep, ∀ y ∈ b.next x, y ∈ b.source.map Prod.fst → y ∈ keep) :
    b.retain roots ⊆ keep :=
  fun _ h => Names.least b.next roots _ (· ∈ keep) start closed _ h

/-- Index previous open judgments once per batch. Never carry a
linked implementation into the view of an abstract client. -/
abbrev Traces := List (String × Resolved × List String)

def traces (old : History) : Traces := Id.run do
  let mut out : Traces := []
  for judgment in old do
    if judgment.input.any (·.of.isSome) then continue
    let .ok built := judgment.result | continue
    for (k,r) in meant judgment.input do
      if out.any (fun e => e.1 == k && e.2.1.item.same r.item) then continue
      if let some deps := built.world.env.readInputs? k Inputs.direct then
        out := (k,r,deps) :: out
  return out

/-- Keep all new resolved references, including constructors and names
erased by placement. A previous kernel trace may only add edges for a
still matching declaration. It never licenses a cache hit by itself. -/
def boundary (previous : Traces) (ms : List Module) : Boundary :=
  let source := meant ms
  let extra := previous.filterMap fun (k,r,deps) =>
    if (source.lookup k).any (·.item.same r.item) then some (k,deps) else none
  ⟨source,extra⟩

private def restrict (ms : List Module) (keys : List String) :=
  ms.map fun (m : Module) => {m with items := m.items.filter fun (i : Item) =>
    (i matches .use ..) || keys.contains (m.name ++ "." ++ i.name)}

/-- Validate the entire new namespace before dropping anything. Re-resolve
the retained declarations afterwards. If a binding changes, check the
original unit instead. Fillers and their evidence stay together. -/
def splitJob (previous : Traces) (j : Job) : List Job := Id.run do
  if j.input.any (·.of.isSome) || !(load j.input [] true).isOk then return [j]
  let some home := j.input.find? (·.name == j.name) | return [j]
  let roots := keysOf [home]
  if roots.isEmpty then return [j]
  let b := boundary previous j.input
  return roots.map fun k =>
    let kept := b.retain [k]
    let ms := restrict j.input kept
    let after := meant ms
    let stable := kept.all fun name => (b.source.lookup name).any fun before =>
      (after.lookup name).any (·.item.same before.item)
    ⟨k,if stable then ms else j.input⟩


/-- Per-declaration requests, retaining the original unit whenever it is
not safe to restrict a resolved namespace. -/
def declarations (old : History) (files : Sources) : Err (List Job) := do
  let jobs ← plan .modules files
  return jobs.flatMap (splitJob (traces old))

/-- Each block may start from its own stale dependency cache. -/
def byBlock (p : Partition Job) (saved : List Job → History) (jobs : List Job) :=
  (p jobs).val.flatMap fun js => update (saved js) js

theorem byBlock_eq (p : Partition Job) (saved : List Job → History) (jobs : List Job) :
    (byBlock p saved jobs).map (fun r => (r.name,r.judgment.result)) =
      jobs.map (fun j => (j.name,accept j.input)) := by
  have h (bs : List (List Job)) :
      (bs.flatMap fun js => update (saved js) js).map (fun r => (r.name,r.judgment.result)) =
      bs.flatten.map (fun j => (j.name,accept j.input)) := by
    induction bs with
    | nil => rfl
    | cons js bs ih => rw [List.flatMap_cons,List.flatten_cons,List.map_append,update_eq,ih,List.map_append]
  rw [byBlock,h,(p _).property]

end Surface.Recheck
