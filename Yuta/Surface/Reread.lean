import Yuta.Surface.RecordTable
import Yuta.Surface.Worlds

/-! A comparison is counted at the site where it ran. A linked entry
which only checked the record cannot serve as the comparison of a body. -/
namespace Surface.Reread
open Worlds

private abbrev Method := {f : BodyTable.Test // f = BodyTable.plain}
private def normal : Method := ⟨BodyTable.plain,rfl⟩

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

private def linkedKeys (w : World) := Thunk.mk fun _ => Std.HashSet.ofList (w.fns.map Prod.fst)

theorem linkedKeys_eq (w : World) (k : String) :
    (linkedKeys w).get.contains k = w.fns.any (·.1 == k) := by
  rw [Bool.eq_iff_iff]
  simp [linkedKeys,Thunk.get,List.mem_map]

private def recordKeys (p : Placed) (keys : Thunk (Std.HashSet String)) (mine : List String)
    (seen : Std.HashSet String) : Err (Std.HashSet String) := do
  let mut done := seen
  for (k,(e : FnEntry)) in p.part.world.fns do
    unless (e.state matches .done _) && p.names.name k == k do continue
    unless keys.get.contains k do throw s!"linking lost {k}"
    if mine.any fun m => k.startsWith (m ++ ".") then done := done.insert k
  return done

private def readParts (keys : Thunk (Std.HashSet String)) (test : Method) (H : Tables) (full : List Module) (w : World) (joins : Bool) :
    (ps : List Placed) → Nat → Std.HashSet String →
    Err {_done : Std.HashSet String // ∀ q ∈ ps.map (partSite full w), q.ran}
  | [],_,seen => .ok ⟨seen,by simp⟩
  | p::ps,i,seen => do
    let mods := among full p.part.modules
    let mine := selection mods p
    let hs := H.parts[i]?.getD []
    match ok : compareVia directRecord test.val hs mods p.part.world none (readModules mods p) with
    | .error e => .error e
    | .ok () =>
      if joins then joined full w p
      let seen' ← recordKeys p keys mine seen
      let ⟨done,tail⟩ ← readParts keys test H full w joins ps (i+1) seen'
      return ⟨done,by
        intro q mem
        rcases List.mem_cons.mp mem with rfl | mem
        · exact ⟨hs,by rw [test.property] at ok; exact ok⟩
        · exact tail q mem⟩

private def trialsWith (test : Method) (H : Tables) (all : List Module) (b : Built) : Err Unit := do
  for ((ms,key,w),i) in b.trials.zipIdx do
    compareVia directRecord test.val (H.trials[i]?.getD []) (← w.written (among all ms)) w (some key)

def Whole (w : World) := w.env.kernel.module.items.all (·.body.isSome) = true

def wholePiece (ms : List Module) (w : World) := (placing ms w w.env.kernel {}).piece

def sourceOf (ms : List Module) (w : World) := Placing.sources ms (wholeOf ms w)

private def validate (test : Method) (ms : List Module) (b : Built) (done : Std.HashSet String) : Err Unit :=
  if b.world.env.kernel.module.items.all (·.body.isSome) then
    match valid? test b.world.env.kernel (sites ms b done) (sourceOf ms b.world) with
    | some _ => .ok ()
    | none => .error "the linked declarations do not account for the source"
  else .ok ()

-- Share one closed substitution across all parts, both as the destination
-- of the link and as the kernel of the public world.
private def sharedValidation (test : Method) (ms : List Module) (b : Built) (done : Std.HashSet String) :=
  let d := shareEntries b.world.env.kernel
  validate test ms {b with world := {b.world with env := b.world.env.reset d}} done

@[csimp] private theorem validation_eq : @validate = @sharedValidation := by
  funext test ms b done
  unfold sharedValidation
  simp only [shareEntries_eq,Env.reset_self]
  cases b with | mk w => cases w; rfl

theorem source_eq (all : List Module) (m : Module) :
    ((Index.groups Module.name all).get m.name).any m.same = all.any m.same := by
  rw [Index.groups_eq,Bool.eq_iff_iff,List.any_eq_true,List.any_eq_true]
  constructor
  · rintro ⟨x,i,h⟩; exact ⟨x,(List.mem_filter.mp i).1,h⟩
  · rintro ⟨x,i,h⟩
    refine ⟨x,List.mem_filter.mpr ⟨i,?_⟩,h⟩
    simp only [Module.same,Bool.and_eq_true] at h
    exact beq_iff_eq.mpr (eq_of_beq h.1.1.1.1.1.2).symm

#print axioms linkedKeys_eq
#print axioms source_eq

private def sameSources (all : List Module) (b : Built) : Err Unit := do
  let sources := Index.groups Module.name all
  for m in b.parts.flatMap (·.part.modules) do
    unless (sources.get m.name).any m.same do throw s!"{m.name} was checked with another source"

def everythingVia (record : RecordCheck) (test : Method) (H : Tables) (all : List Module) (b : Built) (joins := true) : Err Unit := do
  let resolved := oneName all
  sameSources resolved b
  let full ← b.world.writtenFrom resolved all
  let done ← readParts (linkedKeys b.world) test H full b.world joins b.parts 0 {}
  compareVia record test.val H.linked full b.world none {done := done.val}
  trialsWith test H all b
  validate test full b done.val

def everythingWith (H : Tables) (all : List Module) (b : Built) (joins := true) :=
  everythingVia directRecord normal H all b joins

def everything (all : List Module) (b : Built) (joins := true) : Err Unit :=
  everythingWith (Tables.ofBuilt b) all b joins

def cached (rows : Memo) (all : List Module) (b : Built) (joins := true) :=
  everythingVia (RecordTable.test rows.records) ⟨BodyTable.test rows.bodies,BodyTable.test_eq rows.bodies⟩ (Tables.ofBuilt b) all b joins

theorem cached_eq (rows) : @cached rows = @everything := by
  funext all b joins
  unfold cached
  rw [RecordTable.test_eq,show (⟨BodyTable.test rows.bodies,BodyTable.test_eq rows.bodies⟩ : Method)
    = normal from Subtype.ext (BodyTable.test_eq rows.bodies)]
  rfl

#print axioms cached_eq

variable {ms : List Module} {all : List Module} {b : Built} {H : Tables}

/-- 再読に成功した世界には、短縮形を展開した原文がある。 -/
theorem sourceWritten (ok : everything all b = .ok ()) :
    ∃ full, b.world.written all = .ok full := by
  unfold everything everythingWith everythingVia at ok
  obtain ⟨_,_,ok⟩ := passed ok
  obtain ⟨ms,h,_⟩ := passed ok
  exact ⟨ms,h⟩

#print axioms sourceWritten

private theorem readResult {joins} (written : b.world.written all = .ok ms)
    (ok : everythingWith H all b joins = .ok ()) :
    ∃ d, readParts (linkedKeys b.world) normal H ms b.world joins b.parts 0 {} = .ok d ∧
      compareWith H.linked ms b.world none {done := d.val} = .ok () ∧
      validate normal ms b d.val = .ok () := by
  unfold everythingWith everythingVia at ok
  unfold World.written at written
  dsimp only at ok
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

#print axioms everythingSingle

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

#print axioms programOfEverything

end Surface.Reread
