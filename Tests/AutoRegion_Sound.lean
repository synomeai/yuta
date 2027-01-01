import Yuta.Ownership_AuthorityCore
import Tests.AutoRegion_Extract

/-! Local soundness of the placement rules. A site is interpreted relative to
one activation. A whole child invocation contributes a single site at its
caller. Reach includes every field path, not only the returned pointer. -/
namespace AutoRegion
open Regions

abbrev Sites := List Nat
def Covers (h : Heap) (site : Ref → Nat) (p : Ref) (s : Sites) :=
  ∀ q, Reach h p q → site q ∈ s

variable {h : Heap} {site : Ref → Nat} {p q : Ref} {s t : Sites} {n : Node}

theorem project (ok : Covers h site p s) (atP : h p = some n) (field : q ∈ n.edges) :
    Covers h site q s := fun r path => ok r (.next atP field path)

theorem branches (ok : Covers h site p s ∨ Covers h site p t) :
    Covers h site p (s ++ t) := by
  intro r path
  exact List.mem_append.mpr (ok.imp (fun a => a r path) (fun a => a r path))

theorem construct (atP : h p = some n) (fields : Ref → Sites)
    (args : ∀ q ∈ n.edges, Covers h site q (fields q)) :
    Covers h site p (site p :: n.edges.flatMap fields) := by
  intro r path
  cases path with
  | here => simp
  | next eq mem tail =>
    cases Option.some.inj (eq.symm.trans atP)
    exact List.mem_cons.mpr (.inr (List.mem_flatMap.mpr ⟨_,mem,args _ mem r tail⟩))

-- The callee need only describe which parameters may reach its result.
def ReturnsFrom (h : Heap) (site : Ref → Nat) (root : Ref)
    (fresh : Nat) (inputs : Nat → Ref) (keep : List Nat) :=
  ∀ q, Reach h root q → site q = fresh ∨ ∃ i ∈ keep, Reach h (inputs i) q

theorem substitute {fresh inputs keep} (args : Nat → Sites)
    (summary : ReturnsFrom h site p fresh inputs keep)
    (actual : ∀ i, Covers h site (inputs i) (args i)) :
    Covers h site p (fresh :: keep.flatMap args) := by
  intro r path
  rcases summary r path with e|⟨i,mem,sub⟩
  · exact List.mem_cons.mpr (.inl e)
  · exact List.mem_cons.mpr (.inr (List.mem_flatMap.mpr ⟨i,mem,actual i _ sub⟩))

theorem afterReset (ok : Covers h site p s) {h' : Heap}
    (same : ∀ r, site r ∈ s → h' r = h r) (path : List Nat) :
    read h' p path = read h p path :=
  unchanged (fun r path => same r (ok r path)) path

theorem earlyReset {fresh inputs keep} (args : Nat → Sites)
    (summary : ReturnsFrom h site p fresh inputs keep)
    (actual : ∀ i, Covers h site (inputs i) (args i))
    (localSites : Sites) (separate : fresh ∉ localSites)
    (privateSites : ∀ i ∈ keep, ∀ k ∈ args i, k ∉ localSites)
    {h' : Heap} (reset : ∀ r, site r ∉ localSites → h' r = h r)
    (path : List Nat) : read h' p path = read h p path := by
  refine afterReset (substitute args summary actual) (fun r mem => reset r ?_) path
  rcases List.mem_cons.mp mem with e|e
  · rwa [e]
  · obtain ⟨i,mi,m⟩ := List.mem_flatMap.mp e
    exact privateSites i mi _ m

-- Combine the real binder proof and the escape side condition for a candidate.
-- The observation here is of other live roots, not identity of the new result.
theorem overwrite {d ctx k a body} (cert : Certified d ctx (.lam k (.linear) a body))
    (ok : Covers h site p s) (exclusive : site q ∉ s) (new : Node) :
    (∃ v, Yuta.Admission.Admit d (ctx.bind ⟨.linear,ctx.at_ a⟩) true body v ∧
      (v 0).get 1 = .once) ∧
    ∀ path, read (add h q new) p path = read h p path := by
  obtain ⟨v,sub,_,one⟩ := nextBinder cert
  refine ⟨⟨v,sub,one rfl⟩,fun path => afterReset ok ?_ path⟩
  intro r m
  have ne : r ≠ q := by intro e; subst r; contradiction
  simp [add,ne]

-- Root-only information cannot justify freeing even a single hidden field.
example : read bad parent [0] ≠ read (pop bad 1) parent [0] := by decide
#print axioms earlyReset
#print axioms overwrite
end AutoRegion

namespace AutoRegion
open Regions Infer

-- The contract is produced by Infer.analyze. The representation hypothesis
-- still has to be shown by a future Machine → heap simulation.
def Represents (h : Heap) (label : Ref → Nat) (root : Ref) (a : Origins) :=
  ∀ r, Reach h root r → a.possible (label r)

variable {heap next : Heap} {label : Ref → Nat} {root : Ref}

theorem resetCertified (a : Origins) (gone : List Nat)
    (safe : disjoint a gone = true) (rep : Represents heap label root a)
    (effect : ∀ r, (∀ i ∈ gone, label r ≠ Infer.site i) → next r = heap r)
    (path : List Nat) : Regions.read next root path = Regions.read heap root path := by
  apply afterReset (site := label) (s := a.ids) _ _ path
  · exact fun r h => (a.exactIds _).mpr (rep r h)
  · intro r mem
    apply effect
    intro i mi e
    rw [e] at mem
    exact cut a safe mi ((a.exactIds _).mp mem)

theorem atCall (c : Cut) (rep : Represents heap label root c.out)
    (effect : ∀ r, (∀ i ∈ c.locals, label r ≠ Infer.site i) → next r = heap r)
    (path : List Nat) : Regions.read next root path = Regions.read heap root path :=
  resetCertified c.out c.locals c.safe rep effect path

-- A plan can free both non-retained inputs and non-output allocation sites.
theorem atReturn (s : Summary) (rep : Represents heap label root s.result)
    (effect : ∀ r, next r ≠ heap r →
      (∃ i, i < s.modes.length ∧ i ∉ s.keep ∧ label r = param i) ∨
      (∃ i ∈ s.sites, i ∉ s.output ∧ label r = Infer.site i))
    (path : List Nat) : Regions.read next root path = Regions.read heap root path := by
  apply afterReset (site := label) (s := s.result.ids) _ _ path
  · exact fun r h => (s.result.exactIds _).mpr (rep r h)
  · intro r mem
    by_cases e : next r = heap r
    · exact e
    rcases effect r e with ⟨i,lt,dropped,eq⟩ | ⟨i,mi,dropped,eq⟩
    · rw [eq] at mem
      exact False.elim (dropped ((kept_iff ..).mpr ⟨lt,(s.result.exactIds _).mp mem⟩))
    · rw [eq] at mem
      exact False.elim (temporary s.result mi dropped ((s.result.exactIds _).mp mem))

theorem gatherSound (xs : List Origins) (h : ∃ a ∈ xs, Represents heap label root a) :
    Represents heap label root (gather xs) := by
  obtain ⟨a,m,rep⟩ := h
  exact fun r path => (gather_iff ..).mpr ⟨a,m,rep r path⟩

-- The same instantiate function is executed by the analyzer. The extra
-- origins may keep a reused destination live, never remove an input.
theorem instantiateSound {id : Nat} {inputs : Nat → Ref} {keep : List Nat}
    (args : List Arg) (extra : List Origins)
    (summary : ReturnsFrom heap label root (Infer.site id) inputs keep)
    (arguments : ∀ i ∈ keep, Represents heap label (inputs i) (actual args i)) :
    Represents heap label root (instantiate id keep args extra) := by
  intro r path
  rcases summary r path with e|⟨i,m,sub⟩
  · exact Or.inl e
  · exact Or.inr ((gather_iff ..).mpr ⟨actual args i,
      List.mem_append.mpr (.inl (List.mem_map.mpr ⟨i,m,rfl⟩)),arguments i m r sub⟩)

theorem callPreserves {id : Nat} {inputs : Nat → Ref} {keep : List Nat}
    (args : List Arg) (extra : List Origins) (gone : List Nat)
    (summary : ReturnsFrom heap label root (Infer.site id) inputs keep)
    (arguments : ∀ i ∈ keep, Represents heap label (inputs i) (actual args i))
    (test : disjoint (instantiate id keep args extra) gone = true)
    (effect : ∀ r, (∀ i ∈ gone, label r ≠ Infer.site i) → next r = heap r)
    (path : List Nat) : Regions.read next root path = Regions.read heap root path :=
  resetCertified _ gone test (instantiateSound args extra summary arguments) effect path

#print axioms callPreserves
#print axioms exactParams
#print axioms atCall
#print axioms atReturn
end AutoRegion
