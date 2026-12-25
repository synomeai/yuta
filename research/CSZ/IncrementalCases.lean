import research.CSZ.Incremental
import research.CSZ.SemanticType
import Tests.Link
import YutaLang.Open

namespace IncrementalCases
open Incremental YutaCore YutaUsage YutaLink YutaLink.Tests

def prior : Table 2 := fun i => if i = 0 then proofOf 20 direct else direct
def cache := populate 5 contract prior

def attemptCached (es : List Entry) (k : Nat) (c : Choice 2) : Result Unit := do
  let x ← client
  let p ← incremental es k x registry c empty
  let q ← (YutaCheck.check 8 .nil p.entry p.expected).mapError Problem.checker
  unless q == p.plan do throw .image

def trials := [(5,10,20),(5,11,21),(5,11,20),(5,12,22),(0,10,20),(5,10,23),
  (5,10,24),(5,27,20),(5,26,20),(5,13,28),(5,25,29),(5,30,20),(5,10,99)]

#guard trials.all fun (k,i,j) =>
  status (attemptCached cache k (choose i j)) == status (attempt k (choose i j))

#guard status (attemptCached cache 5 (choose 11 20)) == some .stale
#guard status (attemptCached cache 0 (choose 10 20)) == some (.checker .unknown)
#guard status (attemptCached cache 5 (choose 12 22)) == some (.checker (.rejected .mismatch))

-- The proof body did not change. Its instantiated type did.
def nextTable (d : Decl 2) : Table 2 := fun i => if i = 0 then proofOf 40 d else d
def oldProof := request 5 contract prior 0
def newProof := request 5 contract (nextTable noop) 0
#guard oldProof.body == newProof.body && oldProof.goal != newProof.goal
#guard (full oldProof).toOption.isSome && (full newProof).toOption.isNone
#guard !mentions (prior 0).source 1 && mentions (lookup contract 0) 1

def hits (k : Nat) (ds : Table 2) :=
  (List.finRange 2).filter fun i => cache.any fun e => e.req == request k contract ds i
#guard hits 5 prior == [0,1]
#guard hits 5 (nextTable (impl 44 update)) == [0,1]
#guard hits 5 (nextTable other) == []
#guard hits 0 prior == []
-- A change of proof alone leaves the operation available.
def badProof : Table 2 := fun i => if i = 0 then
  {proofOf 21 direct with source := .univ 0, stamp := ⟨21,.univ 0⟩} else direct
#guard hits 5 badProof == [1]
#guard (full (request 5 contract badProof 0)).toOption.isNone

def aliasesCached (a : Allocation) : Result Unit := do
  let sig := Term.sigma (n := 2) lin lin (.univ 1) (.univ 1)
  let x ← prepare 0 slots (.pack sig (.var 1) (.var 0)) sig
  let old ← link 0 x store (choose 1 2) (fun i => some ⟨0,i⟩)
  let es := populate 0 slots old.table
  let _ ← incremental es 0 x store (choose 1 2) a
  return ()

#guard status (aliasesCached (fun _ => some ⟨0,0⟩)) == some .collision
#guard status (aliasesCached (fun i => some ⟨0,i⟩)) == none

-- Actual consumer proof, with and without the public assumption.
open YutaLang
def flipSrc := include_str "../../Examples/B0/Flip.yuta"
def withoutLaw := (flipSrc.splitOn "  fn ghost law").head! ++ "}"
def consumer (src : String) (useLaw : Bool) : E CheckedModule := do
  let bs ← [src,include_str "../../Examples/B0/Restore.yuta",
    include_str "../../Examples/B0/Twice.yuta", include_str "../../Examples/B0/RoundTrip.yuta",
    include_str "../CSRoutes.yuta"].mapM parse
  prepareOpen 32 bs.flatten "Flip" "Restore"
    (if useLaw then ["Impl.Twice","Proof.RoundTrip"] else ["Impl.Skip","Proof.SkipLaw"])

def footprintLaw : E (Bool × Bool × Bool) := do
  let c ← consumer flipSrc true
  let some i := (List.finRange c.input.tel.n).find? (fun i => (c.input.tel.slots i).name == "law")
    | throw "no law"
  let some j := (List.finRange c.output.tel.n).find? (fun j => (c.output.tel.slots j).name == "roundTrip")
    | throw "no roundTrip"
  return (mentions (c.mapping.term j) i,(c.mapping.plan j).reads i,c.entry.plan.reads i)
#eval footprintLaw
#guard footprintLaw.toOption == some (true,true,false)
#guard (consumer withoutLaw true).toOption.isNone
#guard (consumer withoutLaw false).toOption.isSome
#guard (consumer flipSrc false).toOption.isSome

#print axioms Incremental.exactLink
#print axioms Incremental.sameRequest
#print axioms SemanticType.operation
#print axioms Recheck.minimal
end IncrementalCases

namespace IncrementalCases
open YutaCore YutaUsage YutaLink YutaLink.Tests Incremental SemanticType

-- A family of concrete tests for yuta's logical typing judgement.
def inhabits (t a : Term 0) := ∃ p, Accepted .nil t a p
theorem signature {t u a b : Term 0} (e : same inhabits t u)
    (ha : inhabits t a) (hb : inhabits u b) : Join a b := by
  obtain ⟨_,x⟩ := (e a).mp ha
  obtain ⟨_,y⟩ := hb
  exact (x.unique y).1

-- The same base type does not give the same guarantees.
def lawPass (t : Term 0) := (YutaCheck.check 5 .nil witness (law t)).toOption.isSome
#guard [update,wrapped,unchanged].all fun t => (YutaCheck.check 5 .nil t editTy).toOption.isSome
#guard [update,wrapped,unchanged].map lawPass == [true,true,false]

-- Change only the requested specification; the same body no longer works.
#guard (cached cache 5 update editTy).toOption.isSome
#guard (cached cache 5 update (.univ 0)).toOption.isNone

-- Keep a failed result, then increase the budget. A fresh request must succeed.
def small := warm (request 0 contract prior 0)
#guard small.result.toOption.isNone
#guard (cached [small] 5 oldProof.body oldProof.goal).toOption.isSome

-- Reuse of an open consumer under two providers is conditional on a new link.
def rebind : YutaLang.E Unit := do
  let c ← consumer flipSrc true
  for (file,name) in [(include_str "../../Examples/B0/Direct.yuta","Direct"),
      (include_str "../../Examples/B0/Rebuild.yuta","Rebuild")] do
    let [.provider i,.provider h] ← YutaLang.parse file | throw "provider"
    let out ← c.bind 32 [i,h] ["Impl." ++ name,"Proof." ++ name ++ "Law"]
    let p ← (YutaCheck.check 32 .nil out.term out.ty).mapError reprStr
    unless p == out.plan do throw "plan"
#guard rebind.toOption.isSome
#print axioms signature
#print axioms Recheck.global
#print axioms SemanticType.maximal
end IncrementalCases
