import Yuta.Surface.Worlds

/-! A comparison is counted at the site where it ran. A linked entry
which only checked the record cannot serve as the comparison of a body. -/
namespace Surface.Reread
open Worlds

private def among (all ms : List Module) :=
  let names := ms.map (·.name)
  all.filter fun m => names.contains m.name

private def selection (mods : List Module) (p : Placed) :=
  (mods.filter fun m => p.part.spec.isNone || m.of == p.part.spec).map (·.name)

/-- A shared module can acquire a new instance in a part that is
filling a specification. Read that module there as well. Only the
original owners contribute to the set skipped by the linked check. -/
private def readModules (mods : List Module) (p : Placed) : Reading :=
  let mine := selection mods p
  let additional := mods.filterMap fun m =>
    if !mine.contains m.name && p.part.world.fns.any (fun (key,e) =>
        match e.state with
        | .done f => f.key == key && key.startsWith (m.name ++ ".") && !e.tps.isEmpty
        | _ => false) then some m.name else none
  {whole := false, of := some (mine ++ additional)}

def partSite (full : List Module) (w : World) (p : Placed) : Site :=
  let mods := among full p.part.modules
  site mods p.part.world w.env.kernel p.names (readModules mods p)

def sites (full : List Module) (b : Built) (done : Std.HashSet String) :=
  site full b.world b.world.env.kernel {} {done} :: b.parts.map (partSite full b.world)

private def recordKeys (p : Placed) (w : World) (mine : List String)
    (seen : Std.HashSet String) : Err (Std.HashSet String) := do
  let mut done := seen
  for (k,(e : FnEntry)) in p.part.world.fns do
    unless (e.state matches .done _) && p.names.name k == k do continue
    unless w.fns.any (·.1 == k) do throw s!"linking lost {k}"
    if mine.any fun m => k.startsWith (m ++ ".") then done := done.insert k
  return done

private def readParts (H : Tables) (full : List Module) (w : World) (joins : Bool) :
    (ps : List Placed) → Nat → Std.HashSet String →
    Err {_done : Std.HashSet String // ∀ q ∈ ps.map (partSite full w), q.ran}
  | [],_,seen => .ok ⟨seen,by simp⟩
  | p::ps,i,seen => do
    let mods := among full p.part.modules
    let mine := selection mods p
    let hs := H.parts[i]?.getD []
    match ok : compareWith hs mods p.part.world none (readModules mods p) with
    | .error e => .error e
    | .ok () =>
      if joins then joined full w p
      let seen' ← recordKeys p w mine seen
      let ⟨done,tail⟩ ← readParts H full w joins ps (i+1) seen'
      return ⟨done,by
        intro q mem
        rcases List.mem_cons.mp mem with rfl | mem
        · exact ⟨hs,ok⟩
        · exact tail q mem⟩

private def trialsWith (H : Tables) (all : List Module) (b : Built) : Err Unit := do
  for ((ms,key,w),i) in b.trials.zipIdx do
    compareWith (H.trials[i]?.getD []) (← w.written (among all ms)) w (some key)

def Whole (w : World) := w.env.kernel.module.items.all (·.body.isSome) = true

def wholePiece (ms : List Module) (w : World) := (placing ms w w.env.kernel {}).piece

def sourceOf (ms : List Module) (w : World) := Placing.sources ms (wholeOf ms w)

private def validate (ms : List Module) (b : Built) (done : Std.HashSet String) : Err Unit :=
  if b.world.env.kernel.module.items.all (·.body.isSome) then
    match valid? b.world.env.kernel (sites ms b done) (sourceOf ms b.world) with
    | some _ => .ok ()
    | none => .error "the linked declarations do not account for the source"
  else .ok ()

-- Share one closed substitution across all parts, both as the destination
-- of the link and as the kernel of the public world.
private def sharedValidation (ms : List Module) (b : Built) (done : Std.HashSet String) :=
  let d := shareEntries b.world.env.kernel
  validate ms {b with world := {b.world with env := {b.world.env with kernel := d}}} done

@[csimp] private theorem validation_eq : @validate = @sharedValidation := by
  funext ms b done
  unfold sharedValidation
  rw [shareEntries_eq]
  cases b with | mk w => cases w; rfl

private def sameSources (all : List Module) (b : Built) : Err Unit := do
  let sources := oneName all
  for m in b.parts.flatMap (·.part.modules) do
    unless sources.any m.same do throw s!"{m.name} was checked with another source"

def everythingWith (H : Tables) (all : List Module) (b : Built) (joins := true) : Err Unit := do
  sameSources all b
  let full ← b.world.written all
  let done ← readParts H full b.world joins b.parts 0 {}
  compareWith H.linked full b.world none {done := done.val}
  trialsWith H all b
  validate full b done.val

def everything (all : List Module) (b : Built) (joins := true) : Err Unit :=
  everythingWith (Tables.ofBuilt b) all b joins

variable {ms : List Module} {all : List Module} {b : Built} {H : Tables}

private theorem readResult {joins} (written : b.world.written all = .ok ms)
    (ok : everythingWith H all b joins = .ok ()) :
    ∃ d, readParts H ms b.world joins b.parts 0 {} = .ok d ∧
      compareWith H.linked ms b.world none {done := d.val} = .ok () ∧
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

theorem everythingSingle (single : b.parts = []) (written : b.world.written all = .ok ms)
    (q : everythingWith H all b = .ok ()) : compareWith H.linked ms b.world = .ok () := by
  have r := readResult written q
  rw [single] at r
  obtain ⟨d,h,c,_⟩ := r
  rw [readParts] at h
  cases h
  exact c

/-- In a single world the executable comparison suffices given the
placement and resolution facts. The kernel log supplies both declaration
and closure. The table is arbitrary, even when build chose another one. -/
theorem answerOfEverything (H : Tables) {all : List Module} {b : Built}
    (single : b.parts = []) (written : b.world.written all = .ok ms)
    (ok : everythingWith H all b = .ok ()) :
    let ps := wholeOf ms b.world
    let pieces := ps.map Placing.piece
    let srcs := Placing.sources ms ps
    Prepared b.world.env.kernel.fams.sig (marksOf pieces) ms srcs b.world
      (placing ms b.world b.world.env.kernel {}).piece.map →
    ∀ {m x r p ts N val}, meant? pieces m x = some r →
      Meaning.evalAt srcs N m [] (.name p x ts) = some val →
      ∀ K, At b.world.env.kernel.fams.sig (marksOf pieces) srcs K val
        (r.val.1.map.glob r.val.2.key) (r.val.1.map.act r.val.2.ty) := by
  intro ps pieces srcs pre m x r p ts N val _ ev K
  have prog := pre.program (everythingSingle single written ok)
  obtain ⟨v,⟨piece,i,eq,_,mod,mem,name,tps,law,owner,rfl⟩,nm⟩ := r.property
  change piece ∈ [(placing ms b.world b.world.env.kernel {}).piece] at i
  obtain rfl := List.mem_singleton.mp i
  rw [eq]
  have log := b.world.env.kernel.log.tabled.table
  have j := prog.right log.1 log.2.closed
    (v := actualView ms b.world mod tps law owner) (m := m) (x := x) (f := r.val.2)
    ⟨rfl,rfl,mod,mem,name,tps,law,owner,rfl⟩ nm ev K
  rw [SigMap.act] at j
  exact j

#print axioms answerOfEverything
#print axioms everythingSingle

/-- The linked piece supplies the public name lookup. An occurrence in
a part uses the marks of all the actual placements. Neither the placement
nor the source of the answer depends on which keys were skipped. -/
def Preserves (ms : List Module) (b : Built) : Prop :=
  let src := sourceOf ms b.world
  ∀ {m x r p ts N val}, meant? [wholePiece ms b.world] m x = some r →
    Meaning.evalAt src N m [] (.name p x ts) = some val →
    ∀ K, At b.world.env.kernel.fams.sig (marksOf (pieces (sites ms b {}))) src K val
      (r.val.1.map.glob r.val.2.key) (r.val.1.map.act r.val.2.ty)

theorem programOfEverything (H : Tables) (written : b.world.written all = .ok ms)
    (ok : everythingWith H all b = .ok ()) (whole : Whole b.world) :
    ∃ done, Valid b.world.env.kernel (sites ms b done) (sourceOf ms b.world) ∧
      ∀ q ∈ sites ms b done, q.ran := by
  obtain ⟨d,_,run,v⟩ := readResult written ok
  unfold Whole at whole
  unfold validate at v
  rw [ite_eq_left whole] at v
  split at v
  · rename_i facts _
    refine ⟨d.val,facts.proof,?_⟩
    intro q i
    rcases List.mem_cons.mp i with rfl | i
    · exact ⟨H.linked,run⟩
    · exact d.property q i
  · cases v

/-- All tables, including ones not produced by translation. The linked
kernel log supplies declaration and closedness after the whole-world check. -/
theorem acceptedWith (H : Tables) (written : b.world.written all = .ok ms)
    (ok : everythingWith H all b = .ok ()) (whole : Whole b.world) : Preserves ms b := by
  obtain ⟨done,h,ran⟩ := programOfEverything H written ok whole
  have prog := h.program ran
  unfold Preserves
  intro src m x r p ts N val _ ev K
  obtain ⟨v,⟨piece,i,eq,_,mod,mem,name,tps,law,owner,rfl⟩,nm⟩ := r.property
  obtain rfl := List.mem_singleton.mp i
  rw [eq]
  have log := b.world.env.kernel.log.tabled.table
  let root := site ms b.world b.world.env.kernel {} {done}
  have i : root ∈ sites ms b done := .head _
  have vw : actualViews ms b.world root.map root.map (startOf b.world) m
      (actualView ms b.world mod tps law owner) := ⟨rfl,rfl,mod,mem,name,tps,law,owner,rfl⟩
  have names : (x == "refl") = false ∧ isUpper x = false := by
    obtain ⟨_,_,_,_,own,_⟩ := nm
    obtain ⟨_,a,b,e⟩ := ownerMem own
    exact h.names root i _ (fnNamed a b e)
  have j := prog.byExport (θ := root.map) (f := r.val.2) (J := K) names
    (fun hb db => h.exported ran i vw nm hb db) (Nat.le_refl _) ev (by
      intro home d b θ' c' own a whole hs pos name u r K' _ _ vo H₀ Hu H ka kt q bound
      exact entered log.1 log.2.closed H₀ (K := K') (ρ := [])
        (fun I _ => prog.knows log.1 log.2.closed I vo) (.refl _ _) Hu H ka kt q .nil)
  rw [SigMap.act] at j
  exact j

#print axioms programOfEverything
#print axioms acceptedWith

end Surface.Reread
