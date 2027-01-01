import Tests.AutoRegion_ReadEnd

/-! Call-site proof. Inputs are in declaration order, slots in de Bruijn
order. A null/erased parameter contributes no physical root. -/
namespace AutoRegion
open Regions Yuta.Term Yuta.Admission Surface.Machine Infer

abbrev Inputs := List (Option Ref)
def inputSlots (xs : Inputs) : Slots := fun j => xs.reverse[j]?.join

-- Only the usual representation relation, argument layout, and the address
-- of the chosen outer box. No physical non-aliasing premise.
structure CallFrame (r : Reuse) (h : Heap) (label : Ref → Nat) (xs : Inputs) (dst : Ref) : Prop where
  arity : xs.length = r.modes.length
  chosen : xs[r.index]? = some (some dst)
  root : label dst = Infer.site r.dst
  inputs : ∀ j p, xs[j]? = some (some p) → Represents h label p (actual r.args j)

variable {r : Reuse} {h prior : Heap} {label : Ref → Nat} {xs : Inputs}
  {dst p : Ref} {box : Node}

theorem CallFrame.other (fr : CallFrame r h label xs dst) {j} (ne : j ≠ r.index)
    (arg : xs[j]? = some (some p)) : Independent h dst p := by
  intro path
  have mem := fr.inputs j p arg dst path
  rw [fr.root] at mem
  exact siblingAbsent r.clear ne mem

theorem slotOrigin {j : Nat} (atSlot : inputSlots xs j = some p) :
    j < xs.length ∧ xs[xs.length - 1 - j]? = some (some p) := by
  unfold inputSlots at atSlot
  by_cases lt : j < xs.length
  · rw [List.getElem?_reverse lt] at atSlot
    refine ⟨lt,?_⟩
    cases eq : xs[xs.length - 1 - j]? <;> simp_all
  · rw [List.getElem?_eq_none (by simpa using Nat.le_of_not_lt lt)] at atSlot
    contradiction

theorem CallFrame.isolated (fr : CallFrame r h label xs dst) :
    Isolated h dst (inputSlots xs) (ReuseSlot r) := by
  have lt := (List.getElem?_eq_some_iff.mp fr.chosen).choose
  have len := fr.arity
  unfold ReuseSlot
  constructor
  · unfold inputSlots
    rw [List.getElem?_reverse (by omega),
      show xs.length - 1 - (r.modes.length - 1 - r.index) = r.index by omega,fr.chosen]
    rfl
  · intro j ne q eq
    obtain ⟨bound,arg⟩ := slotOrigin eq
    exact fr.other (by omega) arg

-- Composes the existing binder and read-end proofs with actual arguments.
theorem matchNoReads {d items item t key routes m arms}
    (built : Built d items) (range : r.callee < items.length)
    (found : items[items.length - 1 - r.callee]? = some item)
    (body : item.body = some t) (live : item.mode.live = true)
    (modes : params t = r.modes)
    (shape : coreBody t = .elim key routes m arms (.var (ReuseSlot r)))
    (opened : OpenBox prior h dst box) (fr : CallFrame r h label xs dst) :
    ∃ ctx, ∀ arm ∈ arms, ∃ v, Admit d ctx true arm v ∧
      ∀ q, Available (inputSlots xs) box.edges (Asked ctx arm v) q →
        ∀ path, dst ∉ (traced h q path).1 := by
  obtain ⟨ctx,each⟩ := selectedFinished r built range found body live modes shape opened fr.isolated
  refine ⟨ctx,?_⟩
  intro arm mem
  obtain ⟨v,ad,done,_⟩ := each arm mem
  exact ⟨v,ad,fun _ avail => done.noReads avail⟩

-- No unconsumed parent in the callee frame. The child cursor is separate.
def captures (xs : Inputs) (i : Nat) : Slots := inputSlots (xs.set i none)

theorem descent (fr : CallFrame r h label xs dst) (opened : OpenBox prior h dst box)
    {child : Ref} (field : child ∈ box.edges) :
    Finished h dst (captures xs r.index) [child] (fun _ => True) := by
  rintro q (mem | ⟨j,_,arg⟩)
  · have eq : q = child := by simpa using mem
    subst q
    exact opened.older (opened.children _ field)
  · obtain ⟨_,eq⟩ := slotOrigin arg
    rw [List.getElem?_set] at eq
    split at eq
    · split at eq <;> cases eq
    · rename_i ne
      exact fr.other (Ne.symm ne) eq

-- Traversing fields cannot acquire a path to a box excluded at the root.
theorem Independent.below {q : Ref} (safe : Independent h dst p)
    (path : Reach h p q) : Independent h dst q := by
  induction path with
  | here => exact safe
  | next e m _ ih => exact ih fun sub => safe (.next e m sub)

-- Any number of descents on the immutable input spine. This concerns the
-- recursive frame, not just the name that disappeared in the first arm.
theorem descentBelow (fr : CallFrame r h label xs dst) (opened : OpenBox prior h dst box)
    {child cursor : Ref} (field : child ∈ box.edges) (below : Reach h child cursor) :
    Finished h dst (captures xs r.index) [cursor] (fun _ => True) := by
  have first := descent fr opened field
  rintro q (mem | slot)
  · have eq : q = cursor := by simpa using mem
    subst q
    exact (first child (.inl List.mem_cons_self)).below below
  · exact first q (.inr slot)

-- Returning a pointer from a nested call is safe if it is fresh for this
-- invocation or comes from its available arguments. The same lemma works
-- for a recursive result with every non-null argument retained.
theorem Finished.returned {env fields ask inputs keep id}
    (done : Finished h dst env fields ask)
    (summary : ReturnsFrom h label p id inputs keep) (fresh : label dst ≠ id)
    (args : ∀ i ∈ keep, Available env fields ask (inputs i)) :
    Finished h dst env (p::fields) ask := by
  intro q avail
  rcases avail with mem | slot
  · rcases List.mem_cons.mp mem with eq | old
    · subst q
      intro path
      rcases summary dst path with same | ⟨i,m,sub⟩
      · exact fresh same
      · exact done _ (args i m) sub
    · exact done _ (.inl old)
  · exact done _ (.inr slot)

theorem splitNoReads {d items item t motive body a b}
    (built : Built d items) (range : r.callee < items.length)
    (found : items[items.length - 1 - r.callee]? = some item)
    (decl : item.body = some t) (live : item.mode.live = true)
    (modes : params t = r.modes)
    (shape : coreBody t = .split (.var (ReuseSlot r)) motive body)
    (opened : OpenBox prior h dst box) (pair : box.edges = [a,b])
    (fr : CallFrame r h label xs dst) :
    ∃ ctx v, Admit d ctx true body v ∧
      ∀ q, Available (pairSlots (inputSlots xs) a b) [] (Asked ctx body v) q →
        ∀ path, dst ∉ (traced h q path).1 := by
  obtain ⟨s,u,ad,_,last⟩ := selectedEntry r built range found decl live modes
  rw [shape] at ad
  obtain ⟨ctx,v,ok,done,_⟩ := splitFinished ad last opened pair fr.isolated
  exact ⟨ctx,v,ok,fun _ avail => done.noReads avail⟩

-- Positive and negative controls: sharing a child is fine. Retaining the
-- selected box through a sibling is not, even if the result drops both.
private def boxArg (outer inner : Nat) : Arg :=
  ⟨{src := merge (single (site outer)) (single (site inner)), roots := [outer]},true,[outer]⟩
example : siblingsClear [boxArg 2 1,boxArg 3 1] 0 2 = true := by decide
example : siblingsClear [boxArg 2 1,boxArg 3 1] 1 3 = true := by decide
example :
    disjoint (instantiate 4 [] [boxArg 2 1,boxArg 3 2] []) [2] = true ∧
    siblingsClear [boxArg 2 1,boxArg 3 2] 0 2 = false := by decide

-- Exercise invoke itself on a corrupted argument summary. The artificial
-- callee keeps neither parameter and always constructs its result.
private def discardBoth : Summary :=
  ⟨[.linear,.reuse],single (site 1),[1],[1],[],[],
    by simp,by decide,by decide⟩

private def probe (inner : Nat) : String :=
  let w := advance (advance (advance startWork true) true) true
  match (invoke #[some discardBoth] 1 0 [boxArg 2 1,boxArg 3 inner]).run w with
  | .error msg => msg
  | .ok (_,z) => if z.val.reuse.length == 1 then "reuse" else "no reuse"

#guard probe 1 == "reuse"
#guard probe 2 == "destination reachable from another argument"

#print axioms splitNoReads
#print axioms descentBelow
#print axioms Finished.returned
#print axioms Reuse.excludes
#print axioms CallFrame.isolated
#print axioms matchNoReads
#print axioms descent
end AutoRegion
