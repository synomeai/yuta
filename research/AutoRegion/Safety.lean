import Sound

/-! Call boundaries. Site numbers are scoped to one activation. "Before"
describes the caller's frame, including already evaluated siblings. -/
namespace AutoRegion
open Regions Infer

variable {h h' : Heap} {label : Ref → Nat} {p q dst fresh : Ref} {base : Nat}

def Before (h : Heap) (label : Ref → Nat) (base : Nat) (p : Ref) :=
  ∀ r, Reach h p r → ∀ i, label r = Infer.site i → i ≤ base

-- Old immutable cells cannot acquire a path through newly allocated arguments.
theorem priorReach (ok : OK h) (live : Present h p)
    (ext : ∀ r, Present h r → h' r = h r) (path : Reach h' p q) :
    Reach h p q ∧ Present h q := by
  induction path with
  | here => exact ⟨.here,live⟩
  | next e m _ ih =>
    rw [ext _ live] at e
    obtain ⟨sub,last⟩ := ih (ok _ _ e _ m).2
    exact ⟨.next e m sub,last⟩

theorem beforeOfFrame (ok : OK h) (live : Present h p)
    (ext : ∀ r, Present h r → h' r = h r)
    (numbered : ∀ r, Present h r → ∀ i, label r = Infer.site i → i ≤ base) :
    Before h' label base p :=
  fun r path => numbered r (priorReach ok live ext path).2

-- One check on a Cut suffices for every old caller root and the immediate result.
theorem cutFrame (c : Cut) (rep : Represents h label p c.out)
    (effect : ∀ r, (∀ i ∈ c.locals, label r ≠ Infer.site i) → h' r = h r)
    (r : Ref) (live : r = p ∨ Before h label c.base r) (path : List Nat) :
    read h' r path = read h r path := by
  rcases live with e|old
  · subst r; exact atCall c rep effect path
  · apply unchanged _ path
    exact fun a reach => effect a fun i mi eq =>
      Nat.not_lt_of_ge (old a reach i eq) (c.localRange i mi).1

theorem reuseFrame (c : Reuse) (atDst : label dst = Infer.site c.dst)
    (old : Before h label c.base p) (n : Node) (path : List Nat) :
    read (add h dst n) p path = read h p path := by
  apply unchanged _ path
  intro r reach
  have ne : r ≠ dst := by
    intro e
    subst r
    exact Nat.not_lt_of_ge (old _ reach _ atDst) c.fresh.1
  simp [add,ne]

-- Compare writing a result node into the private argument with allocating it
-- at a vacant address. No field may point back to the overwritten box,
-- even indirectly. Sharing between fields is unrestricted.
theorem reuseResult (c : Reuse) (atDst : label dst = Infer.site c.dst)
    (ok : OK h) (free : h fresh = none) (n : Node)
    (fields : ∀ r ∈ n.edges, Present h r)
    (rep : Represents (add h fresh n) label fresh c.logical) (path : List Nat) :
    read (add h dst n) dst path = read (add h fresh n) fresh path := by
  have ext : ∀ r, Present h r → add h fresh n r = h r := by
    rintro r ⟨t,e⟩
    have ne : r ≠ fresh := by intro a; subst r; simp [free] at e
    simp [add,ne]
  cases path with
  | nil => simp [Regions.read,add]
  | cons i rest =>
    have a : add h dst n dst = some n := by simp [add]
    have b : add h fresh n fresh = some n := by simp [add]
    simp only [Regions.read,a,b]
    cases e : n.edges[i]? with
    | none => simp [e]
    | some r =>
      have m := List.mem_of_getElem? e
      suffices read (add h dst n) r rest = read (add h fresh n) r rest by simpa [e]
      apply unchanged _ rest
      intro t sub
      have ne : t ≠ dst := by
        intro eq
        subst t
        have bad := rep dst (.next b m sub)
        rw [atDst] at bad
        exact cut c.logical c.safe (by simp : c.dst ∈ [c.dst]) bad
      rw [ext t (priorReach ok (fields r m) ext sub).2]
      simp [add,ne]

-- To repeat the argument at the next boundary, the new edges must also
-- respect region depth. Equality of returned observations alone is weaker.
theorem reuseOK (ok : OK h) (n : Node)
    (fields : ∀ r ∈ n.edges, r.depth ≤ dst.depth ∧ Present h r) :
    OK (add h dst n) := by
  intro r t e q m
  have prior : q.depth ≤ r.depth ∧ Present h q := by
    by_cases eq : r = dst
    · subst r
      simp [add] at e
      subst t
      exact fields q m
    · exact ok r t (by simpa [add,eq] using e) q m
  refine ⟨prior.1,?_⟩
  by_cases eq : q = dst
  · exact ⟨n,by simp [add,eq]⟩
  · simpa [Present,add,eq] using prior.2

-- Negative controls: a fresh result alone says nothing about old roots.
-- Reusing a box that occurs in a field produces a self-reference.
private def boxHeap := add (fun _ => none) parent ⟨7,[]⟩
private def wrap : Node := ⟨9,[parent]⟩
example : read (add boxHeap parent wrap) parent [0] ≠
    read (add boxHeap child wrap) child [0] := by decide
example : within 3 6 [4,5] := by decide
example : ¬within 3 6 [3,4] := by decide
example : ¬within 3 6 [4,6] := by decide

#print axioms reuseOK
#print axioms cutFrame
#print axioms reuseFrame
#print axioms reuseResult
end AutoRegion
