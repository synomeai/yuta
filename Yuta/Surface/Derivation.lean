import Yuta.Surface.Parallel
import Yuta.Surface.Recheck
import Yuta.Surface.Substitution

/-! A declaration can be saved over signatures alone when the ordinary
checker accepts that open judgment. The link supplies its assumptions.
An observed expansion helps choose a candidate, never authorizes reuse. -/
namespace Yuta.Admission

theorem Built.entry {D : Fams} {xs : List Item} (h : Built D xs)
    {n : Nat} {i} (atIndex : xs[n]? = some i) :
    ItemOK D (scope (xs.drop (n+1))) i := by
  induction h generalizing n with
  | nil => simp at atIndex
  | cons _ ok ih =>
    cases n with
    | zero => cases atIndex; exact ok
    | succ n => exact ih (by simpa using atIndex)

/-- Items are newest first. A block must justify every item over the
older part of that block followed by the original imported context. -/
def BlockOK (D : Fams) (base xs : List Item) : Prop :=
  ∀ n i, xs[n]? = some i → ItemOK D (scope (xs.drop (n+1) ++ base)) i

theorem Built.append_iff (D : Fams) (xs base : List Item) :
    Built D (xs ++ base) ↔ Built D base ∧ BlockOK D base xs := by
  induction xs with
  | nil => simp [BlockOK]
  | cons i xs ih =>
    constructor
    · intro h
      cases h with
      | cons tail ok =>
        obtain ⟨initial,block⟩ := ih.mp tail
        refine ⟨initial,?_⟩
        intro n j hit
        cases n with
        | zero => cases hit; exact ok
        | succ n => exact block n j (by simpa using hit)
    · rintro ⟨initial,block⟩
      exact .cons (ih.mpr ⟨initial,fun n j hit => block (n+1) j (by simpa using hit)⟩)
        (block 0 i rfl)

def BlocksOK (D : Fams) : List (List Item) → Prop
  | [] => True
  | xs :: rest => BlockOK D rest.flatten xs ∧ BlocksOK D rest

theorem Built.blocks_iff (D : Fams) (bs : List (List Item)) :
    Built D bs.flatten ↔ BlocksOK D bs := by
  induction bs with
  | nil => exact ⟨fun _ => trivial,fun _ => .nil⟩
  | cons xs rest ih => rw [List.flatten_cons,Built.append_iff,ih,BlocksOK,and_comm]

theorem Built.partition_iff (D : Fams) (xs : List Item) (p : Surface.Partition Item) :
    Built D xs ↔ BlocksOK D (p xs).val := by
  rw [← Built.blocks_iff,(p xs).property]

end Yuta.Admission

namespace Surface

/-- The executable kernel consumes declarations oldest first. -/
def Env.checkBlocks (base : Env) (bs : List (List Made)) : Option Env :=
  bs.foldlM Env.checkChunk base

theorem Env.checkBlocks_eq (base : Env) (bs : List (List Made)) :
    base.checkBlocks bs = base.checkChunk bs.flatten := by
  induction bs generalizing base with
  | nil => rfl
  | cons xs rest ih =>
    rw [List.flatten_cons,checkBlocks,List.foldlM_cons]
    cases h : base.checkChunk xs with
    | some next => rw [resume_eq h]; exact ih next
    | none =>
      unfold checkChunk at *
      rw [List.foldlM_append,h]
      rfl

theorem Env.partition_eq (base : Env) (xs : List Made) (p : Partition Made) :
    base.checkBlocks (p xs).val = base.checkChunk xs := by
  rw [checkBlocks_eq,(p xs).property]


/-- A successful source replay supplies the generic premises of the same
typed history as the linker. Updating public names leaves the history alone. -/
theorem checked_history {xs out all} {b : World} (ts : List Trial) (linked : link xs = .ok out)
    (recorded : b.history = (out.withGenerics ts).history)
    (read : Reread.everything all b = .ok ()) :
    ∃ w, w.core = out.core ∧ World.Derived w b.history.reverse := by
  rw [recorded]
  apply link_history linked ts
  intro t ht
  have mem : t ∈ b.generics := by
    unfold World.generics
    rw [recorded]
    change t ∈ (out.withGenerics ts).generics
    rw [World.withGenerics_generics]
    exact List.mem_append_left _ ht
  obtain ⟨k,eq,_⟩ := (Reread.genericCoverage read).1 t mem
  simp [eq]

end Surface

namespace Surface.Recheck

/-- Recover the actual kernel premise from a saved source judgment.
The kernel index is newest first, including any auxiliary entries. -/
theorem Judgment.entry {s : Check} {b : World} (ok : s.result = .ok b)
    {n : Nat} {i} (hit : b.core.env.kernel.module.items[n]? = some i) :
    Approved build s.input b ∧ Yuta.Admission.ItemOK b.core.env.kernel.fams
      (Yuta.Admission.scope (b.core.env.kernel.module.items.drop (n+1))) i :=
  ⟨(approved_iff s b).mp ok,b.core.env.kernel.module.built.entry hit⟩

/-- An abstract judgment depends on signatures. A retained definition
is a stronger assumption, included verbatim in the exact cache key. -/
def Job.abstractExcept (j : Job) (keep : List String) : Job :=
  {j with input := j.input.map fun m =>
    {m with items := m.items.map fun i =>
      let k := m.name ++ "." ++ i.name
      if k == j.name || keep.contains k then i else typed i}}

/-- Calls made by elaboration may have been reduced before the kernel
received the term. Use the transitive expansion history for a retry. -/
def Report.reads (r : Report) : List String :=
  match r.judgment.result with
  | .error _ => []
  | .ok b =>
    let w := b.core
    -- The definition table stores bodies already expanded. Recover the
    -- reads that prepared those bodies from the original declaration log.
    let next := fun k => w.unfolds.getD k [] ++
      ((w.env.log.findSome? fun
        | (.const name _ (some t),_,_) =>
          if name == k then some (expansionReads w.defs t) else none
        | _ => none).getD [])
    Names.walk next (w.unfolds.getD r.name []) (keysOf r.judgment.input)

private def hides (j : Job) (keep : List String) :=
  j.input.any fun m => m.items.any fun
    | .fn f => let k := m.name ++ "." ++ f.name
               f.body.isSome && k != j.name && !keep.contains k
    | _ => false

/-- The source fixes the order of attempts. A cached stronger premise
must not displace a successful open check. -/
def derive (old : History) (j : Job) : Report :=
  if j.input.any (·.of.isSome) || !hides j [] then check old j else
  let openResult := check old (j.abstractExcept [])
  if openResult.judgment.result.isOk then openResult else
  let concrete := check old j
  let reads := concrete.reads
  if reads.isEmpty || !hides j reads then concrete else
  let smaller := check old (j.abstractExcept reads)
  if smaller.judgment.result.isOk then smaller else concrete

private def fact (r : Report) := (r.name,r.judgment)

private theorem check_fact (old : History) (j : Job) :
    fact (check old j) = fact (check [] j) := by
  unfold check
  cases find j.input old with
  | none => rfl
  | some hit =>
    obtain ⟨⟨input,result,h⟩,eq⟩ := hit
    change input = j.input at eq
    change accept input = result at h
    subst input result
    rfl

private theorem check_reads (old : History) (j : Job) :
    (check old j).reads = (check [] j).reads := by
  have h := check_fact old j
  unfold fact at h
  obtain ⟨a,b⟩ := Prod.mk.inj h
  unfold Report.reads
  rw [a,b]

private theorem derive_fact (old : History) (j : Job) :
    fact (derive old j) = fact (derive [] j) := by
  unfold derive
  simp only [check_eq,check_reads old]
  repeat' first | apply check_fact | split

private theorem update_facts (old : History) (jobs : List Job) :
    (update old jobs).map fact = jobs.map (fun j => fact (check [] j)) := by
  induction jobs generalizing old with
  | nil => rfl
  | cons j js ih => simp only [update,List.map_cons,ih,check_fact old]

/-- The unit case preserves the entire premise, including replay evidence
and any error. It requires no second builder. -/
theorem linked_single (ms : List Spec) : linked [ms] = accept ms := by
  simp only [linked]
  cases accept ms <;> rfl

/-- Every noninitial checkpoint, including a cache hit, is an instance
of its latest approved open input. No fresh typecheck is used in the proof. -/
theorem Judgment.instanceOf {c : Chain} {ms prev rest}
    (inputs : c.input = ms :: prev :: rest) :
    ∃ b, Approved build ms b ∧ b.core.Instantiates c.result := by
  have h := c.valid
  rw [inputs,linked] at h
  cases first : linked (prev :: rest) with
  | error => rw [first] at h; cases h
  | ok w =>
    rw [first] at h
    cases checked : accept ms with
    | error => rw [checked] at h; cases h
    | ok b =>
      rw [checked] at h
      refine ⟨b,(approved_iff ⟨ms,accept ms,rfl⟩ b).mp checked,?_⟩
      change (w.substitute b.core).map Linking.out = .ok c.result at h
      cases made : w.substitute b.core with
      | error => rw [made] at h; cases h
      | ok l =>
        rw [made] at h
        exact (Except.ok.inj h : l.out = c.result) ▸ World.substitute_context made

def Judgment.empty : Chain := ⟨[],{},rfl⟩

/-- Reuse the result of checking the declaration, then substitute the
current providers. No call to accept is needed in this operation. -/
def Judgment.add (c : Chain) (r : Report) :
    Err {d : Chain // d.input = r.judgment.input :: c.input} :=
  match h : r.judgment.result with
  | .error msg => .error msg
  | .ok b =>
    match e : attach c.input.isEmpty b c.result with
    | .error msg => .error msg
    | .ok out => .ok ⟨⟨r.judgment.input::c.input,out,by
        rw [linked,c.valid,r.judgment.valid]; dsimp only [id]; rw [h]
        exact e⟩,rfl⟩

/-- Reuse a linked world only when all its predecessors still match.
Once a prefix diverges no later checkpoint can match. -/
private def extend (c : Chain) (r : Report) (past : List Chain) :
    Err ({d : Chain // d.input = r.judgment.input :: c.input} × List Chain × Nat) := do
  let _ : DecidableEq (List Spec) := sameInput
  if let frame::tail := past then
    if let some hit := frame.reuse (r.judgment.input :: c.input) then
      return (hit,tail,1)
  return (← c.add r,[],0)

/-- Retain the chronological proof of each check followed by its composition.
The checks are exactly those requested, including repeated inputs. -/
private def replay (c : Chain) (past : List Chain) (rs : List Report) :
    Err ({d : Chain // d.input = (rs.map (·.judgment.input)).reverse ++ c.input} ×
      {h : History // premises h = [] ∧ checks h = rs.map Report.judgment} × Nat) :=
  match rs with
  | [] => .ok (⟨c,rfl⟩,⟨[],rfl,rfl⟩,0)
  | r::rest => do
    let (d,tail,n) ← extend c r past
    let (out,steps,m) ← replay d.val tail rest
    return (⟨out.val,by simp [out.property,d.property]⟩,⟨r.event :: .composed d.val :: steps.val,
      steps.property.1,congrArg (r.judgment :: ·) steps.property.2⟩,n+m)

structure Connection (rs : List Report) where
  world : World
  history : {h : History // premises h = [] ∧ checks h = rs.map Report.judgment}
  reused : Nat
  fresh : linked (rs.map (·.judgment.input)).reverse = .ok world

theorem Connection.agree {rs} (a b : Connection rs) : a.world = b.world :=
  Except.ok.inj (a.fresh.symm.trans b.fresh)

def connect (rs : List Report) (old : History) : Err (Connection rs) := do
  let (d,steps,n) ← replay .empty (chains old) rs
  return ⟨d.val.result,steps,n,by
    have h := d.val.valid
    rw [d.property] at h
    simpa [Judgment.empty] using h⟩

private theorem add_failed {c : Chain} {r : Report} {e}
    (h : c.add r = .error e) :
    linked (r.judgment.input :: c.input) = .error e := by
  rw [linked,c.valid,r.judgment.valid]
  unfold Judgment.add at h
  split at h
  · rename_i eq
    cases h
    rw [eq]
    rfl
  · rename_i eq
    rw [eq]
    split at h
    · rename_i bad
      cases h
      exact bad
    · cases h

private theorem extend_failed {c : Chain} {r : Report} {past : List Chain} {e}
    (h : extend c r past = .error e) :
    linked (r.judgment.input :: c.input) = .error e := by
  unfold extend at h
  dsimp only at h
  split at h
  · split at h
    · cases h
    · cases a : c.add r <;> rw [a] at h <;> cases h
      exact add_failed a
  · cases a : c.add r <;> rw [a] at h <;> cases h
    exact add_failed a

private theorem linked_error {xs e} (h : linked xs = .error e) (ys) :
    linked (ys ++ xs) = .error e := by
  induction ys with
  | nil => exact h
  | cons y ys ih => rw [List.cons_append,linked,ih]; rfl

private theorem replay_failed (c : Chain) (past : List Chain) (rs : List Report) {e}
    (h : replay c past rs = .error e) :
    linked ((rs.map (·.judgment.input)).reverse ++ c.input) = .error e := by
  induction rs generalizing c past with
  | nil => rw [replay] at h; cases h
  | cons r rs ih =>
    simp only [List.map_cons,List.reverse_cons,List.append_assoc,List.singleton_append]
    rw [replay] at h
    cases step : extend c r past with
    | error msg =>
      rw [step] at h
      cases h
      exact linked_error (extend_failed step) _
    | ok v =>
      obtain ⟨d,tail,n⟩ := v
      rw [step] at h
      simp only [bind,Except.bind] at h
      cases next : replay d.val tail rs with
      | error msg =>
        rw [next] at h
        cases h
        rw [← d.property]
        exact ih _ _ next
      | ok v => rw [next] at h; cases h

theorem connect_eq (rs : List Report) (old : History) :
    (connect rs old).map Connection.world = linked (rs.map (·.judgment.input)).reverse := by
  cases h : connect rs old with
  | ok c => exact c.fresh.symm
  | error msg =>
    unfold connect at h
    cases step : replay .empty (chains old) rs with
    | ok v => rw [step] at h; cases h
    | error e =>
      rw [step] at h
      cases h
      simpa [Judgment.empty,Except.map] using (replay_failed _ _ _ step).symm

/-- Check substitutions independently over their imports. Remaining
assumptions require a common open context before clients are attached. -/
private def contexts (ms : List Spec) : Err (List Job) := do
  let targets := (ms.filterMap (·.of)).eraseDups
  let sources := fun s => ms.filter (·.of == some s)
  let job := fun (roots : List Spec) =>
    Job.mk (", ".intercalate (roots.map Spec.name)) (beside ms roots)
  let openNames := (ms.filter fun m => !(residual ms m).isEmpty).map Spec.name
  let common := Choose.reach ms openNames
  let roots := ms.filter fun m => common.contains m.name &&
    (m.of.isSome || (openNames.contains m.name && !targets.contains m.name))
  let initial := if roots.isEmpty then [] else [job roots]
  let targets := targets.filter (!common.contains ·)
  let jobs := targets.map fun s => (s,job (sources s))
  let sorted ← orderContexts (some ∘ Prod.fst) (fun p => p.2.input) targets (jobs.length+1) jobs []
  return initial ++ sorted.map Prod.snd

/-- Keep a common scope for cross-implementation imports, abstract or
indexed families, recursive functions and compound parameter types. Splitting
these can change the recursive group or the placement of generic instances.
This decision precedes checking and is independent of the previous history. -/
def sharedScope (ms : List Spec) : Bool :=
  (ms.any fun m => (m.of.isSome && !(usesOf m).isEmpty) || m.items.any fun
    | .data d => d.ctors.isNone || !d.indices.isEmpty || !d.tparams.isEmpty
    | .fn f => f.params.any fun p => p.ty.any fun | .name _ _ [] => false | _ => true
    | .use .. => false) ||
  -- Begin at the direct dependencies so a path back to k is nonempty.
  let b := boundary [] ms
  b.source.any fun (k,r) =>
    (r.item matches .fn _) && (b.retain (b.next k)).contains k

private def planComposition (ms : List Spec) : Err (List Job × List Job) := do
  if ms.isEmpty then throw "no modules"
  -- Unrelated specifications can still be reused independently.
  let separate := ms.all fun m => m.of.isNone && (usesOf m).isEmpty
  if !separate && sharedScope ms then
    return ([⟨", ".intercalate (ms.map Spec.name),ms⟩],[])
  discard <| load ms (ms.filterMap fun m => m.of.map (·,m.name)) true
  let inputs ← contexts ms
  let rest := ms.filter fun m => !inputs.any fun j => j.input.any (·.name == m.name)
  let (groups,rest) := rest.partition fun m => separate && sharedScope [m]
  let inputs := inputs ++ groups.map fun m => Job.mk m.name [m]
  let jobs := rest.flatMap fun m => splitJob [] ⟨m.name,beside ms [m]⟩
  let jobs := jobs.mergeSort fun a b => (keysOf a.input).length ≤ (keysOf b.input).length
  return (inputs,jobs)

/-- Only the names, certified judgments and linked world determine the
result. Neither cache-hit flags nor prefix counts are available here. -/
private def complete (ms : List Spec) (inputs : List Job)
    (facts : List (String × Check)) (world : World) : Err World := do
  -- A single complete premise already has its source replay history.
  if let [r] := facts then
    if let .isTrue _ := sameInput r.2.input ms then
      return world
  if (openHoles ms).isEmpty && !world.env.kernel.isClosed then
    throw "unfilled assumption"
  let trials := facts.flatMap fun r => match r.2.result with
    | .ok b => b.generics.filter fun (_,w) => w.genericKey? == some r.1 || inputs.any (·.name == r.1) || r.2.input.any (·.of.isSome)
    | .error _ => []
  let b : World := {world.core.withGenerics trials with holes := outstanding ms world.holes}
  return b

private def reportsFor (old : History) (plan : List Job × List Job) :=
  update old plan.1 ++ plan.2.map (derive old)

private theorem reports_eq (old : History) (plan : List Job × List Job) :
    (reportsFor old plan).map fact = (reportsFor [] plan).map fact := by
  simp only [reportsFor,List.map_append,update_facts,List.map_map,Function.comp_def,derive_fact old]

private def assembleWith (run : List Job × List Job → List Report) (old : History) (ms : List Spec) : Err (World × List Report × {h : History // premises h = []} × Nat) := do
  let plan ← planComposition ms
  let reports := run plan
  let c ← connect reports old
  let steps := (⟨c.history.val,c.history.property.1⟩ : {h : History // premises h = []})
  let b ← complete ms plan.1 (reports.map fact) c.world
  return (b,reports,steps,c.reused)

def assemble (old : History) := assembleWith (reportsFor old) old

def reconnect (old : History) : Builder :=
  fun ms => (assemble old ms).map Prod.fst

private def composeWith (run : List Job × List Job → List Report) (old : History) : Builder :=
  fun ms => (assembleWith run old ms).map Prod.fst

private theorem composeWith_eq (run : List Job × List Job → List Report) (old : History) (ms : List Spec) :
    composeWith run old ms = (planComposition ms).bind fun plan =>
      let facts := (run plan).map fact
      (linked (facts.map (·.2.input)).reverse).bind (complete ms plan.1 facts) := by
  unfold composeWith assembleWith
  cases planComposition ms with
  | error => rfl
  | ok plan =>
    simp only [bind,Except.bind,List.map_map,Function.comp_def,fact]
    rw [← connect_eq (run plan) old]
    cases connect (run plan) old with
    | error => rfl
    | ok c =>
      dsimp only [Except.map]
      cases complete ms plan.1 ((run plan).map fact) c.world <;> rfl

private theorem compose_same (run : List Job × List Job → List Report) (old : History)
    (same : ∀ plan, (run plan).map fact = (reportsFor [] plan).map fact) :
    composeWith run old = reconnect [] := by
  funext ms
  change _ = composeWith (reportsFor []) [] ms
  rw [composeWith_eq,composeWith_eq]
  simp only [same]

theorem reconnect_independent (old : History) : reconnect old = reconnect [] :=
  compose_same (reportsFor old) old (reports_eq old)

/-- A block gets its own history. No result from another block is
required until the single ordered substitution pass. -/
private def byBlock (p : Partition Job) (saved : List Job → History)
    (plan : List Job × List Job) : List Report :=
  ((p plan.1).val.flatMap fun js => update (saved js) js) ++
  ((p plan.2).val.flatMap fun js => js.map (derive (saved js)))

private theorem block_facts (p : Partition Job) (saved : List Job → History)
    (plan : List Job × List Job) :
    (byBlock p saved plan).map fact = (reportsFor [] plan).map fact := by
  have inputs (bs : List (List Job)) :
      (bs.flatMap fun js => update (saved js) js).map fact =
        bs.flatten.map (fun j => fact (check [] j)) := by
    induction bs with
    | nil => rfl
    | cons js bs ih => simp only [List.flatMap_cons,List.flatten_cons,List.map_append,update_facts,ih]
  have clients (bs : List (List Job)) :
      (bs.flatMap fun js => js.map (derive (saved js))).map fact =
        (bs.flatten.map (derive [])).map fact := by
    induction bs with
    | nil => rfl
    | cons js bs ih =>
      rw [List.flatMap_cons,List.flatten_cons,List.map_append,ih,List.map_append,List.map_append]
      simp only [List.map_map,Function.comp_def,derive_fact (saved js)]
  simp only [byBlock,reportsFor,List.map_append,inputs,clients,(p _).property,update_facts]

/-- A predecessor is approved over its own imports, before its successor
can contribute any definitions. Keep the witness with the reusable input. -/
structure Stage extends Report where
  approved : ∃ b, Approved build judgment.input b

def Report.stage (r : Report) : Err Stage :=
  match h : r.judgment.result with
  | .error msg => .error msg
  | .ok b => .ok ⟨r,b,(approved_iff r.judgment b).mp h⟩

/-- The full source must be accounted for in the current world, including
when every connection happened to be reusable. -/
structure Session (old : History) (ms : List Spec) where
  history : History
  reusedLinks : Nat
  reports : List Report
  stages : List Stage
  world : World
  valid : ∃ b, Approved (reconnect old) ms b ∧ b.core = world ∧ premises history = b.history

def Session.restore {old ms} (s : Session old ms) : World :=
  {s.world with history := premises s.history}

theorem Session.approved {old ms} (s : Session old ms) :
    Approved (reconnect old) ms s.restore := by
  obtain ⟨b,h,hcore,hsteps⟩ := s.valid
  have same : s.restore = b := by
    unfold Session.restore
    rw [← hcore,hsteps]
    cases b
    rfl
  rw [same]
  exact h

def Session.checked {old ms} (s : Session old ms) :
    CheckedWorld (reconnect old) ms :=
  ⟨s.world,s.valid.imp fun _ h => ⟨h.1,h.2.1⟩⟩

theorem Session.reread {old ms} (s : Session old ms) :
    ∃ b : World, b.core = s.world ∧ b.holes = [] ∧ Reread.everything ms b = .ok () := by
  obtain ⟨b,ok,eq,_⟩ := s.valid
  exact ⟨b,eq,ok.2⟩

/-- A session includes every generic judgment, reread with the current
source in the same approved build as the linked world. -/
theorem Session.generic {old ms} (s : Session old ms) :
    ∃ b : World, b.core = s.world ∧ Reread.everything ms b = .ok () ∧
      ∀ k ∈ Reread.polymorphic ms, ∃ input w, (input,w) ∈ b.generics ∧ w.genericKey? = some k ∧ Reread.trialFor ms k input w := by
  obtain ⟨b,eq,_,ok⟩ := s.reread
  exact ⟨b,eq,ok,Reread.generic ok⟩

/-- Every session is built by composition. Failed connections and failed
source replay are final, including when the history is empty. -/
def verify (old : History) (ms : List Spec) : Err (Session old ms) :=
  match h : assemble old ms with
  | .error e => .error e
  | .ok (b,rs,steps,count) =>
    have made : reconnect old ms = .ok b := by simp [reconnect,h,Except.map]
    (finishBuild (reconnect old) ms b made).map fun c =>
      ⟨steps.val ++ worldSteps b,count,rs,[],c.val.core,c.val,c.property,rfl,by
        have same := Except.ok.inj (made.symm.trans c.property.1)
        rw [← same]
        change premises (steps.val ++ worldSteps b) = _
        rw [premises,List.filterMap_append]
        exact (congrArg (· ++ premises (worldSteps b)) steps.property).trans (premises_world b)⟩

/-- Ordinary verification starts without any prior judgments. -/
def ordinary (ms : List Spec) := verify [] ms

theorem verify_eq (old : History) (ms : List Spec) :
    (verify old ms).map Session.restore =
      (certify (reconnect old) ms).map Subtype.val := by
  unfold verify
  split
  · rename_i e h
    have fail : reconnect old ms = .error e := by simp [reconnect,h,Except.map]
    unfold certify
    split
    · rename_i h2; rw [fail] at h2; cases h2; rfl
    · rename_i h2; rw [fail] at h2; cases h2
  · rename_i b rs steps count h
    have made : reconnect old ms = .ok b := by simp [reconnect,h,Except.map]
    have cert : certify (reconnect old) ms = finishBuild (reconnect old) ms b made := by
      unfold certify
      split
      · rename_i h'; simp [made] at h'
      · rename_i w h'; cases Except.ok.inj (made.symm.trans h'); rfl
    dsimp only
    rw [cert]
    cases finishBuild (reconnect old) ms b made with
    | error => rfl
    | ok c =>
      have same := Except.ok.inj (made.symm.trans c.property.1)
      simp only [Except.map,Session.restore,premises,List.filterMap_append]
      have no := steps.property
      unfold premises at no
      rw [no,List.nil_append]
      change Except.ok ({c.val.core with history := premises (worldSteps b)} : World) = _
      rw [premises_world,same]
      generalize c.val = w
      cases w
      rfl

/-- The CLI needs only the approved core. It can discard the connection
history without constructing a session or appending the world's steps. -/
theorem verify_checked (old : History) (ms : List Spec) :
    (verify old ms).map Session.checked = (certify (reconnect old) ms).map release := by
  have h := verify_eq old ms
  cases a : verify old ms <;> cases b : certify (reconnect old) ms <;>
    rw [a,b] at h <;> simp only [Except.map] at h ⊢
  · cases h; rfl
  · contradiction
  · contradiction
  · rename_i session approved
    have same := congrArg World.core (Except.ok.inj h)
    have eq : session.world = approved.val.core := by
      change session.world.core = approved.val.core at same
      obtain ⟨w,_,hw,_⟩ := session.valid
      rwa [← hw,show w.core.core = w.core from rfl,hw] at same
    simp only [Session.checked,release,eq]

/-- History can change the cost, never the restored world or diagnostic. -/
theorem verify_independent (old : History) (ms : List Spec) :
    (verify old ms).map Session.restore = (verify [] ms).map Session.restore := by
  rw [verify_eq,verify_eq,reconnect_independent old]

/-- The inputs are checked in independent blocks with separate histories.
The linker may also reuse an unrelated history of substitutions. -/
def modular (p : Partition Job) (saved : List Job → History) (links : History)
    (ms : List Spec) : Err World :=
  (certify (composeWith (byBlock p saved) links) ms).map Subtype.val

theorem modular_independent (p : Partition Job) (saved : List Job → History)
    (links : History) (ms : List Spec) :
    modular p saved links ms = (ordinary ms).map Session.restore := by
  rw [modular,compose_same _ _ (block_facts p saved),ordinary,verify_eq]

/-- Each block is a closed check over its own imports. The two phases
keep their original order, including repeated names and failures. -/
private def parallelReports (s : Schedule) (p : Partition Job) (saved : List Job → History)
    (plan : List Job × List Job) : List Report :=
  (s.parallelMap (fun js => update (saved js) js) (p plan.1).val).flatten ++
  (s.parallelMap (fun js => js.map (derive (saved js))) (p plan.2).val).flatten

private theorem parallelReports_eq (s : Schedule) (p : Partition Job)
    (saved : List Job → History) : parallelReports s p saved = byBlock p saved := by
  funext plan
  simp only [parallelReports,Schedule.parallelMap_eq,byBlock,List.flatMap_def]

/-- Spawn one task per block, then substitute and reread in source plan order. -/
def parallel (s : Schedule) (p : Partition Job) (saved : List Job → History)
    (links : History) (ms : List Spec) : Err World :=
  (certify (composeWith (parallelReports s p saved) links) ms).map Subtype.val

theorem parallel_independent (s : Schedule) (p : Partition Job)
    (saved : List Job → History) (links : History) (ms : List Spec) :
    parallel s p saved links ms = (ordinary ms).map Session.restore := by
  rw [parallel,parallelReports_eq]
  exact modular_independent p saved links ms

/-- A whole-source premise is selected before checking, never by comparing
the outcomes of the two verifiers. -/
def SingleScope (ms : List Spec) : Prop :=
  ∃ name, planComposition ms = .ok ([⟨name,ms⟩],[])

/-- A dependent scope with a shared family or recursive group is checked
whole. Neither the outcome nor an equality of worlds is a hypothesis. -/
theorem SingleScope.of_shared {ms : List Spec} (nonempty : ms.isEmpty = false)
    (related : (ms.all fun m => m.of.isNone && (usesOf m).isEmpty) = false)
    (shared : sharedScope ms = true) : SingleScope ms := by
  refine ⟨", ".intercalate (ms.map Spec.name),?_⟩
  simp [planComposition,nonempty,related,shared]; rfl

theorem SingleScope.reconnect_eq {ms} (h : SingleScope ms) :
    reconnect [] ms = accept ms := by
  obtain ⟨name,h⟩ := h
  change composeWith (reportsFor []) [] ms = _
  rw [composeWith_eq,h]
  change (linked [ms]).bind (complete ms [⟨name,ms⟩]
    [(name,⟨ms,accept ms,rfl⟩)]) = _
  rw [linked_single]
  have one (j : Check) (eq : j.input = ms) (x : Err World) :
      x.bind (complete ms [⟨name,ms⟩] [(name,j)]) = x := by
    cases x with
    | error => rfl
    | ok b =>
      change complete ms [⟨name,ms⟩] [(name,j)] b = .ok b
      dsimp only [complete]
      cases sameInput j.input ms with
      | isFalse ne => exact (ne eq).elim
      | isTrue => rfl
  exact one _ rfl _

theorem modular_accept {ms} (h : SingleScope ms) (p : Partition Job)
    (saved : List Job → History) (links : History) :
    modular p saved links ms = accept ms := by
  rw [modular_independent,ordinary,verify_eq]
  cases a : accept ms with
  | error e =>
    have bad := h.reconnect_eq.trans a
    unfold certify
    split
    · rename_i eq; rw [bad] at eq; cases eq; rfl
    · rename_i eq; rw [bad] at eq; cases eq
  | ok b =>
    have approved : Approved build ms b :=
      (approved_iff ⟨ms,accept ms,rfl⟩ b).mp a
    obtain ⟨r,ok,eq⟩ := (certify_iff (reconnect []) ms b).mpr
      ⟨h.reconnect_eq.trans a,approved.2⟩
    rw [ok]
    exact congrArg Except.ok eq

/-- Same selection and syntax checks as a linked program. Earlier stages are independently approved. Keep the previous cache on a failed edit. -/
def edit (old : History) (files : Sources) : Err ((ms : List Spec) × Session old ms) := do
  let all := (← files.mapM fun (path,text) => parse path text).flatten
  let choice ← Choose.choose all
  let (ms,others) := choice.forCheck
  -- Earlier stages and alternatives must stand alone. Their exact
  -- approvals can be shared with the base of a previous partial edit.
  let stages := update old (others.map fun xs =>
    ⟨", ".intercalate ((xs.filter (·.of.isSome)).map Spec.name),xs⟩)
  let stages ← stages.mapM Report.stage
  if let (_,why)::_ := choice.unavailable then throw why
  let session ← verify old ms
  let events := stages.map (fun stage => stage.toReport.event)
  have noPremises : premises events = [] := by
    simp [events,premises,Report.event,List.filterMap_map,Function.comp_def,DerivationStep.premise?]
  return ⟨ms,{session with
    stages
    history := session.history ++ events
    valid := by
      obtain ⟨b,approved,world,eq⟩ := session.valid
      refine ⟨b,approved,world,?_⟩
      simp only [premises,List.filterMap_append] at noPremises eq ⊢
      rw [noPremises,List.append_nil,eq]}⟩

def Session.advance {old ms} (s : Session old ms) (files : Sources) :=
  edit s.history files

end Surface.Recheck
