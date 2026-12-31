import Yuta.Surface.Worlds

/-! A comparison is counted at the site where it ran. A linked entry
which only checked the record cannot serve as the comparison of a body. -/
namespace Surface.Reread
open Worlds

private abbrev Replay := (Option String × List Spec × World) × Renaming

private def among (all ms : List Spec) :=
  let names := ms.map (·.name)
  all.filter fun m => names.contains m.name

private def selection (mods : List Spec) (target : Option String) :=
  (mods.filter fun m => target.isNone || m.of == target).map (·.name)

/-- A shared module can acquire a new instance in a part that is
filling a specification. Read that module there as well. Only the
original owners contribute to the set skipped by the linked check. -/
private def readModules (mods : List Spec) (target : Option String) (w : World) : Reading :=
  let mine := selection mods target
  let additional := mods.filterMap fun m =>
    if !mine.contains m.name && w.fns.any (fun (key,e) =>
        match e.state with
        | .done f => f.key == key && key.startsWith (m.name ++ ".") && !e.tps.isEmpty
        | _ => false) then some m.name else none
  {whole := false, of := some (mine ++ additional)}

def partSite (full : List Spec) (w : World) (step : Replay) : Site :=
  let ((target,input,src),names) := step
  let mods := among full input
  site mods src w.env.kernel names (readModules mods target src)

def sites (full : List Spec) (b : World) (done : Std.HashSet String) :=
  site full b.core b.core.env.kernel {} {done} :: b.substitutions.map (partSite full b.core)

private def recordKeys (src : World) (names : Renaming) (w : World) (mine : List String)
    (seen : Std.HashSet String) : Err (Std.HashSet String) := do
  let mut done := seen
  for (k,(e : FnEntry)) in src.fns do
    unless (e.state matches .done _) && names.name k == k do continue
    unless w.fns.any (·.1 == k) do throw s!"linking lost {k}"
    if mine.any fun m => k.startsWith (m ++ ".") then done := done.insert k
  return done

/-- Specializations cannot replace a check at unknown type arguments. -/
def polymorphic (ms : List Spec) : List String :=
  ms.flatMap fun m => m.items.filterMap fun
    | .fn f => if f.tparams.isEmpty then none else some (m.name ++ "." ++ f.name)
    | .data d => if d.tparams.isEmpty then none else some (m.name ++ "." ++ d.name)
    | .use .. => none

/-- Both the declaring scope and the unknown type arguments belong to
the trial. A key pasted onto an unrelated world is insufficient. -/
def trialFor (all : List Spec) (k : String) (input : List String) (w : World) : Bool :=
  let unknown := fun (t : String) => w.types.any fun (x,d,_) =>
    x == k ++ "." ++ t && d.ctors.isNone
  all.any fun m => k.startsWith (m.name ++ ".") && input.contains m.name &&
    m.items.any fun i => m.name ++ "." ++ i.name == k && match i with
      | .fn f => !f.tparams.isEmpty && f.tparams.all unknown
      | .data d => !d.tparams.isEmpty && d.tparams.all unknown &&
          (d.ctors.isNone || w.insts.any fun inst => inst.ref.key == k &&
            inst.ref.args == d.tparams.map fun t => TRef.mk (k ++ "." ++ t) [])
      | .use .. => false

/-- Check both directions: an extra invalid premise must not hide beside
a valid premise for the same key. Repetitions from distinct scopes are legal. -/
private def coversTrials (ms : List Spec) (b : World) :=
  let ts := b.generics
  (ts.all fun (input,w) => w.genericKey?.any fun k => trialFor ms k input w) &&
    (polymorphic ms).all fun k => ts.any fun (_,w) => w.genericKey? == some k

private def coverage (all : List Spec) (b : World) : Err Unit :=
  if coversTrials all b then .ok () else .error "missing or invalid generic premise"

/-- A single cursor consumes the hint table belonging to each step.
A generic premise is checked but cannot discharge a linked comparison. -/
private def readHistory (all full : List Spec) (w : World) (joins : Bool) :
    (steps : List (DerivationStep World)) → List Hints → (seen : Std.HashSet String) →
    Err {done : Std.HashSet String //
      (∀ q ∈ (steps.filterMap DerivationStep.substitution?).map (partSite full w), q.ran) ∧
      (steps.filterMap DerivationStep.substitution? = [] → done = seen)}
  | [],_,seen => .ok ⟨seen,by simp⟩
  | .checked e :: _,_,_ | .composed e :: _,_,_ => nomatch e
  | .generic scope src :: rest,hs,seen => do
    let some key := src.genericKey? | throw "missing generic type context"
    let ms ← src.written (all.filter fun m => scope.contains m.name)
    compareWith (hs.head?.getD []) ms src (some key)
    let ⟨done,tail⟩ ← readHistory all full w joins rest hs.tail seen
    return ⟨done,tail⟩
  | .subst target input src names :: rest,hs,seen => do
    let mods := among full input
    let hints := hs.head?.getD []
    match ok : compareWith hints mods src none (readModules mods target src) with
    | .error e => .error e
    | .ok () =>
      if joins then joined full w src names (src.destinations names)
      let seen' ← recordKeys src names w (selection mods target) seen
      let ⟨done,tail⟩ ← readHistory all full w joins rest hs.tail seen'
      return ⟨done,by
        constructor
        · intro q mem
          simp only [List.filterMap_cons,DerivationStep.substitution?,List.map_cons] at mem
          rcases List.mem_cons.mp mem with rfl | mem
          · exact ⟨hints,ok⟩
          · exact tail.1 q mem
        · simp [DerivationStep.substitution?]⟩

def Whole (w : World) := w.env.kernel.module.items.all (·.body.isSome) = true

def wholePiece (ms : List Spec) (w : World) := (placing ms w w.env.kernel {}).piece

def sourceOf (ms : List Spec) (w : World) := Placing.sources ms (wholeOf ms w)

private def validate (ms : List Spec) (b : World) (done : Std.HashSet String) : Err Unit :=
  if b.core.env.kernel.isClosed then
    match valid? b.core.env.kernel (sites ms b done) (sourceOf ms b.core) with
    | some _ => .ok ()
    | none => .error "the linked declarations do not account for the source"
  else .ok ()

-- Share one closed substitution across all parts, both as the destination
-- of the link and as the kernel of the public world.
private def sharedValidation (ms : List Spec) (b : World) (done : Std.HashSet String) :=
  let d := shareEntries b.core.env.kernel
  validate ms {b with env := {b.env with kernel := d}} done

@[csimp] private theorem validation_eq : @validate = @sharedValidation := by
  funext ms b done
  unfold sharedValidation
  rw [shareEntries_eq]
  cases b; rfl

/-- Joint and incremental rereads may have no substitutions. If a chain
is supplied, check its entire domain against the current dependency order. -/
private def sameSources (all : List Spec) (b : World) : Err Unit := do
  let actual := b.substitutions.map Prod.fst
  if actual.isEmpty then return ()
  let sources := oneName all
  for m in actual.flatMap (·.2.1) do
    unless sources.any m.same do throw s!"{m.name} was checked with another source"
  let (groups,others) := sourceScopes sources
  let targets := groups.map Prod.fst
  let scopes := (groups.map fun (t,_,ms) => (some t,ms)) ++ [(none,others)]
  let sorted ← orderContexts Prod.fst Prod.snd targets (scopes.length+1) scopes []
  let expected := sorted.filter fun (t,ms) => contributes targets t ms
  unless actual.map (fun (t,ms,_) => (t,ms.map Spec.name)) ==
      expected.map (fun (t,ms) => (t,ms.map Spec.name)) do
    throw "substitutions do not match the source scopes"
  if (b.history.dropWhile (·.generic?.isSome)).any (·.generic?.isSome) then
    throw "generic premise after a substitution"

def everythingWith (H : Tables) (all : List Spec) (b : World) (joins := true) : Err Unit := do
  sameSources all b
  let full ← b.core.written all
  let done ← readHistory all full b.core joins b.history H.history {}
  compareWith H.linked full b.core none {done := done.val}
  coverage all b
  validate full b done.val

def everything (all : List Spec) (b : World) (joins := true) : Err Unit :=
  everythingWith (Tables.ofWorld b) all b joins

variable {ms : List Spec} {all : List Spec} {b : World} {H : Tables}

theorem genericCoverage {joins} (ok : everything all b joins = .ok ()) :
    (∀ t ∈ b.generics, ∃ k, t.2.genericKey? = some k ∧ trialFor all k t.1 t.2) ∧
    (∀ k ∈ polymorphic all, ∃ t ∈ b.generics, t.2.genericKey? = some k) := by
  unfold everything everythingWith at ok
  obtain ⟨_,_,ok⟩ := passed ok
  obtain ⟨_,_,ok⟩ := passed ok
  obtain ⟨_,_,ok⟩ := passed ok
  obtain ⟨_,_,ok⟩ := passed ok
  obtain ⟨_,hit,_⟩ := passed ok
  unfold coverage at hit
  split at hit
  · rename_i h
    simpa [coversTrials,List.all_eq_true,List.any_eq_true,Option.any_eq_true] using h
  · cases hit

theorem generic {joins} (ok : everything all b joins = .ok ()) :
    ∀ k ∈ polymorphic all, ∃ input w, (input,w) ∈ b.generics ∧ w.genericKey? = some k ∧ trialFor all k input w := by
  obtain ⟨valid,covered⟩ := genericCoverage ok
  intro k hk
  obtain ⟨t,mem,key⟩ := covered k hk
  obtain ⟨j,eq,good⟩ := valid t mem
  cases Option.some.inj (eq.symm.trans key)
  exact ⟨t.1,t.2,mem,key,good⟩

private theorem readResult {joins} (written : b.core.written all = .ok ms)
    (ok : everythingWith H all b joins = .ok ()) :
    ∃ d, readHistory all ms b.core joins b.history H.history {} = .ok d ∧
      compareWith H.linked ms b.core none {done := d.val} = .ok () ∧
      validate ms b d.val = .ok () := by
  unfold everythingWith at ok
  rw [written] at ok
  obtain ⟨_,_,ok⟩ := passed ok
  obtain ⟨_,eq,ok⟩ := passed ok
  cases eq
  obtain ⟨d,h,ok⟩ := passed ok
  obtain ⟨_,c,ok⟩ := passed ok
  obtain ⟨_,_,v⟩ := passed ok
  exact ⟨d,h,c,v⟩

theorem everythingSingle (single : b.substitutions = []) (written : b.core.written all = .ok ms)
    (q : everythingWith H all b = .ok ()) : compareWith H.linked ms b.core = .ok () := by
  obtain ⟨d,_,c,_⟩ := readResult written q
  rw [d.property.2 single] at c
  exact c

#print axioms everythingSingle

theorem programOfEverything (H : Tables) (written : b.core.written all = .ok ms)
    (ok : everythingWith H all b = .ok ()) (whole : Whole b.core) :
    ∃ done, Valid b.core.env.kernel (sites ms b done) (sourceOf ms b.core) ∧
      ∀ q ∈ sites ms b done, q.ran := by
  obtain ⟨d,_,run,v⟩ := readResult written ok
  unfold Whole at whole
  unfold validate at v
  rw [ite_eq_left (b.core.env.kernel.isClosed_iff.mpr (List.all_eq_true.mp whole))] at v
  split at v
  · rename_i facts _
    refine ⟨d.val,facts.proof,?_⟩
    intro q i
    rcases List.mem_cons.mp i with rfl | i
    · exact ⟨H.linked,run⟩
    · exact d.property.1 q i
  · cases v

#print axioms programOfEverything

end Surface.Reread
