import JointResult
import RegionRun

/-! One checked output. Only the physical retirement policy changes. -/
namespace Fused
open UK2 UK3 CommonStep Yuta.Memory Yuta.Memory.Model Arena Arena.Pop Arena.Flow

def Output.runOwned (o : Output) (fuel : Nat) := RegionRun.evaluate o.program fuel

def executeOwned (d : Surface.Kernel) (x a : Expr) (fuel : Nat) :=
  (compile d x a).bind fun o => o.runOwned fuel

namespace Owned

variable {share : Nat → Prop} {f : Nat → List Nat} {bs : Blocks}
  {c e : Config} {s t last : Store} {marks : Transfer.Bits}

theorem finalParts (run : RegionRun.Run share f bs c s marks e last) :
    Partition.Parts share f e last := by
  induction run with
  | done p => exact p
  | next _ _ _ _ _ _ ih => exact ih

-- Compare control at every fuel, including insufficient fuel. No equality
-- of retained rows is required or true in general.
noncomputable def control {S : Type} (fr : Arena.Frame S) := (fr.stack,fr.code)

theorem sync {past : List Nat} {cut : Cut}
    (permit : Live.PermittedCut cut bs share f e.history) (law : Law share e.history f)
    (path : Path share bs c e) (stop : e.code = [])
    (run : RegionRun.Run share f bs c s marks e last)
    (slots : SlotsOK share c.stack) (bal : Balance share f c past)
    (valid : Arena.Valid c) (cov : Live.Sound c t) (n : Nat) :
    (RegionRun.loop bs (Transfer.atState s marks c) n).map control =
      (loopWith cut bs (Pop.frame t c) n).map control := by
  induction path generalizing s t marks past n with
  | nil =>
    cases n <;> simp [RegionRun.loop,loopWith,Transfer.atState,Pop.frame,stop,control]
  | @cons c d e rule nextSlots tail ih =>
    have more : c.code.isEmpty = false := by cases rule <;> rfl
    cases n with
    | zero => rfl
    | succ n =>
      cases run with
      | done => simp [stop] at more
      | next _ _ _ other step rest =>
        cases Option.some.inj ((tickRule rule).symm.trans (tickRule other))
        obtain ⟨mid,_,hit,sound⟩ := Live.advance rule cov
        have post := balanceStep law rule slots tail.grows bal
        have good := preserve rule valid
        have safe := Live.reclaimSafe (permit rule tail.grows post mid sound good).1 good
        rw [RegionRun.loop,loopWith,show (Transfer.atState s marks c).code.isEmpty = false from more,
          show (Pop.frame t c).code.isEmpty = false from more]
        unfold Pop.frame at hit
        simpa [step,Pop.advanceWith,hit,Pop.frame] using
          ih permit law stop rest nextSlots post good safe n


noncomputable def observe : Option (List Slot × List Op) → Option Value
  | some ([x],[]) => some x.val
  | _ => none

theorem observed (p : Program) (n : Nat) :
    (RegionRun.evaluate p n).map Prod.snd =
      observe ((RegionRun.loop p.blocks (Transfer.atState ⟨0,[]⟩ [] (start p)) n).map control) := by
  unfold RegionRun.evaluate
  simp only [Transfer.atState,start]
  cases z : RegionRun.loop p.blocks ⟨(⟨0,[]⟩,[]),[],p.entry⟩ n with
  | none => rfl
  | some fr =>
    obtain ⟨⟨s,b⟩,xs,ops⟩ := fr
    cases ops <;> cases xs with
    | nil => rfl
    | cons x xs => cases xs <;> rfl

theorem reference (cut : Cut) (p : Program) (n : Nat) :
    (evaluateWith cut p n).map Prod.snd =
      observe ((loopWith cut p.blocks (Pop.frame ⟨0,[]⟩ (start p)) n).map control) := by
  unfold evaluateWith
  simp only [Pop.frame,start]
  cases z : loopWith cut p.blocks ⟨⟨0,[]⟩,[],p.entry⟩ n with
  | none => rfl
  | some fr =>
    obtain ⟨s,xs,ops⟩ := fr
    cases ops <;> cases xs with
    | nil => rfl
    | cons x xs => cases xs <;> rfl

theorem sameValue {sig p b hist v} (book : SoundBook sig b)
    (rec : Records (shareAt sig b.ty) p b.objs hist)
    (path : Path (shareAt sig b.ty) p.blocks (start p) ⟨hist,[⟨linear,v⟩],[]⟩)
    (law : Law (shareAt sig b.ty) hist f)
    (run : RegionRun.Run (shareAt sig b.ty) f p.blocks (start p)
      ⟨0,[]⟩ [] ⟨hist,[⟨linear,v⟩],[]⟩ last) (n : Nat) :
    (RegionRun.evaluate p n).map Prod.snd =
      (Machine.run (Live.retire sig) p n).map Prod.snd := by
  rw [Machine.run,observed,reference]
  exact congrArg observe (sync (past := [])
    (fun r pre post => Live.permitted book.typed rec law r pre post)
    law path rfl run (by simp [SlotsOK,start]) (by simp [Balance,issued,held,vals,start])
    (by simp [Arena.Valid,start,Ordered,Arena.Below,vals])
    ⟨fun _ => False,⟨.nil,rfl,by simp⟩,by simp [Live.Holds,start,vals]⟩ n)

end Owned


-- One history, one book and one footprint function, including for
-- intermediate physical partitions. The expanded and source contexts
-- may differ, so their usage vectors are not identified.
def OwnedResult (d : Surface.Kernel) (x a : Expr) (o : Output) (s : Store) (v : Value) :=
  Valid d x a o ∧ Conserve.Scoped s v ∧
  ∃ w u tree hist, ∃ (b : Book), ∃ f,
    let sh := shareAt d.fams.sig b.ty
    let final : Config := ⟨hist,[⟨linear,v⟩],[]⟩
    Param.Spends (Param.flat d.fams.sig) [] (Generate.Entry d x) u ∧
    Paid (Param.flat d.fams.sig) [] (Generate.Entry d x) tree u ∧
    tree.lower.program = o.program ∧
    Star (Generate.Entry d x) w ∧ Star w (o.normalize ()) ∧
    SoundBook d.fams.sig b ∧ Points b v w ∧ Records sh o.program b.objs hist ∧
    Represents d.fams.sig o.program (Arena.image (finish hist v).arena) v w ∧
    Live.Sound final s ∧ OwnedStore s ∧
    Conserve.Conserved o.program hist sh f ∧ Origins b hist sh f ∧
    RegionRun.Run sh f o.program.blocks (start o.program) ⟨0,[]⟩ [] final s ∧
    Partition.Parts sh f final s

variable {d : Surface.Kernel} {x a : Expr} {o : Output}

theorem owned (h : compile d x a = some o) :
    (∀ n, (o.runOwned n).map Prod.snd = (o.run d n).map Prod.snd) ∧
    ∃ s v, OwnedResult d x a o s v ∧ ∃ n, ∀ m ≥ n, o.runOwned m = some (s,v) := by
  obtain ⟨u,tree,hist,v,b,f,w,nf,sp,paid,code,book,pt,red,last,⟨k,hk⟩,rep,rec,path,law,orig⟩ :=
    CommonStep.checked h
  obtain ⟨s,sound,own,run,done⟩ := RegionRun.fromPath rec path law.1
  have check := (projections h).1
  have normal := normalOfCompute h hk
  have res : Live.ResultOf d.fams.sig o.program s v w := ⟨hist,sound,rep⟩
  exact ⟨Owned.sameValue book rec path law.1 run,s,v,
    ⟨check,Conserve.scopedOf own res,w,u,tree,hist,b,f,sp,paid,code,red,normal ▸ last,
      book,pt,rec,rep,sound,own,law,orig,run,Owned.finalParts run⟩,done⟩

theorem jointOwned {s v n} (h : compile d x a = some o) (hit : o.runOwned n = some (s,v)) :
    OwnedResult d x a o s v := by
  obtain ⟨_,_,_,result,k,done⟩ := owned h
  have eq := RegionRun.stable (p := o.program) (n := n) hit k
  unfold Output.runOwned at done
  rw [done (n+k) (by omega)] at eq
  cases eq
  exact result


-- Dropping the extra projections is exactly the old depth-zero execution.
-- Even rejected inputs, fuel exhaustion and the complete sparse rows agree.
theorem owned_eq (d : Surface.Kernel) (x a : Expr) (n : Nat) :
    executeOwned d x a n = RegionRun.execute d x a n 0 := by
  have same : Returning.compile d x a 0 = Direct.compile d x a := rfl
  unfold RegionRun.execute
  rw [same,← compile_eq]
  unfold executeOwned
  cases compile d x a <;> rfl

theorem ownedTerminates (d : Surface.Kernel) (x a : Expr) :
    (∃ s v n, ∀ m ≥ n, executeOwned d x a m = some (s,v)) ↔
      OneContext.Whole d.module.items ∧ d.accepts x a = true := by
  simp only [owned_eq]
  exact RegionRun.terminates d x a 0

-- A prepared module cache can supply the same executable projection.
theorem cachedOwned (cache : Cache d) (x a : Expr) (n : Nat) :
    ((compileWith d cache x a).bind fun out => out.runOwned n) = executeOwned d x a n := by
  have eq := (cached_eq cache x a).trans (compile_eq d x a).symm
  unfold executeOwned
  cases h : compileWith d cache x a <;> cases k : compile d x a <;>
    simp [h,k,Output.runOwned] at eq ⊢
  rw [eq]

#print axioms owned
#print axioms jointOwned
#print axioms owned_eq
#print axioms ownedTerminates
#print axioms cachedOwned
end Fused
