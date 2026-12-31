import LastUse

/-! Reading a constructor into local pointers before entering a continuation.
The heap model uses only non-null edges. A missing slot has no pointer. -/
namespace AutoRegion
open Regions Yuta.Term Yuta.Admission Surface.Machine Infer

variable {prior h later : Heap} {dst p : Ref} {box : Node}

-- prior is the heap just before allocating the argument's outer box.
-- h may include other allocations made before the actual match.
structure OpenBox (prior h : Heap) (dst : Ref) (box : Node) : Prop where
  ok : OK prior
  free : prior dst = none
  children : ∀ p ∈ box.edges, Present prior p
  old : ∀ p, Present prior p → h p = prior p
  load : h dst = some box

theorem justBuilt (ok : OK prior) (free : prior dst = none)
    (fields : ∀ p ∈ box.edges, Present prior p) :
    OpenBox prior (add prior dst box) dst box := by
  refine ⟨ok,free,fields,?_,by simp [add]⟩
  rintro p ⟨n,e⟩
  have ne : p ≠ dst := by intro eq; subst p; simp [free] at e
  simp [add,ne]

-- The stronger fact is absence of a read, even if overwriting would have
-- happened to produce the same observable value.
def Independent (h : Heap) (dst p : Ref) := ¬Reach h p dst

theorem OpenBox.older (opened : OpenBox prior h dst box) (live : Present prior p) :
    Independent h dst p := by
  intro path
  obtain ⟨n,e⟩ := (priorReach opened.ok live opened.old path).2
  simp [opened.free] at e

theorem Independent.read (safe : Independent h dst p)
    (same : ∀ r, r ≠ dst → later r = h r) (path : List Nat) :
    Regions.read later p path = Regions.read h p path :=
  unchanged (fun r reach => same r (by intro e; subst r; exact safe reach)) path

-- Unlike a deferred cursor->field[i], the saved pointer no longer needs
-- cursor. Includes nested projections and repeated/shared child pointers.
theorem savedField (opened : OpenBox prior h dst box) {i : Nat}
    (saved : box.edges[i]? = some p) (replacement : Node) (path : List Nat) :
    Independent h dst p ∧
    read (add h dst replacement) p path = read h dst (i::path) := by
  have safe := opened.older (opened.children p (List.mem_of_getElem? saved))
  refine ⟨safe,?_⟩
  simpa [Regions.read,opened.load,saved] using
    safe.read (later := add h dst replacement) (fun _ ne => by simp [add,ne]) path

abbrev Slots := Nat → Option Ref

-- All other slots are either earlier pointers or separately known not to
-- reach dst (e.g. another argument built after this one).
def Isolated (h : Heap) (dst : Ref) (env : Slots) (i : Nat) :=
  env i = some dst ∧ ∀ j, j ≠ i → ∀ p, env j = some p → Independent h dst p

theorem OpenBox.isolated (opened : OpenBox prior h dst box) {env : Slots} {i : Nat}
    (atSlot : env i = some dst)
    (others : ∀ j, j ≠ i → ∀ p, env j = some p → Present prior p) :
    Isolated h dst env i :=
  ⟨atSlot,fun j ne p eq => opened.older (others j ne p eq)⟩

-- The roots of a continuation are the pointers it just saved and the
-- surrounding slots it can ask for. No restriction on sharing among them.
def Available (env : Slots) (fields : List Ref) (ask : Nat → Prop) (p : Ref) :=
  p ∈ fields ∨ ∃ j, ask j ∧ env j = some p

def Finished (h : Heap) (dst : Ref) (env : Slots) (fields : List Ref)
    (ask : Nat → Prop) :=
  ∀ p, Available env fields ask p → Independent h dst p

theorem finishedOfDead {env : Slots} {i : Nat} {s t u}
    (opened : OpenBox prior h dst box) (privateBox : Isolated h dst env i)
    (dead : (u i : YutaUsage.D).get 1 = .none) :
    Finished h dst env box.edges (Asked s t u) := by
  rintro p (field|⟨j,asked,eq⟩)
  · exact opened.older (opened.children p field)
  · exact privateBox.2 j (by intro e; subst j; exact asked.1 dead) p eq

-- split binds the right field at 0 and the left at 1. Remaining slot
-- numbers shift by two, just as in splitLast.
def pairSlots (env : Slots) (a b : Ref) : Slots
  | 0 => some b
  | 1 => some a
  | j+2 => env j

theorem splitFinished {env : Slots} {d s i motive body u a b}
    (term : Admit d s true (.split (.var i) motive body) u) (last : Last u i)
    (opened : OpenBox prior h dst box) (pair : box.edges = [a,b])
    (privateBox : Isolated h dst env i) :
    ∃ ctx v, Admit d ctx true body v ∧
      Finished h dst (pairSlots env a b) [] (Asked ctx body v) ∧
      ∀ bits g sub, Frame d true bits g ctx sub (Asked ctx body v) →
        Frame d true bits (g.set (i+2) .absent) ctx sub (Asked ctx body v) := by
  obtain ⟨ctx,v,ad,dead⟩ := splitLast term last
  refine ⟨ctx,v,ad,?_,fun _ _ _ fr => forgetSlot fr dead⟩
  rintro p (field|⟨j,asked,eq⟩)
  · contradiction
  match j with
  | 0 | 1 =>
    simp [pairSlots] at eq
    subst p
    exact opened.older (opened.children _ (by simp [pair]))
  | j+2 =>
    exact privateBox.2 j (by intro e; subst j; exact asked.1 dead) p eq

-- Bridge from the actual selected binder to each continuation. Branch
-- arguments here are the saved fields, before applying the arm lambdas.
theorem selectedFinished (r : Reuse) {env : Slots} {d items item t key routes m arms}
    (built : Built d items) (range : r.callee < items.length)
    (found : items[items.length - 1 - r.callee]? = some item)
    (body : item.body = some t) (live : item.mode.live = true)
    (modes : params t = r.modes)
    (shape : coreBody t = .elim key routes m arms (.var (ReuseSlot r)))
    (opened : OpenBox prior h dst box) (privateBox : Isolated h dst env (ReuseSlot r)) :
    ∃ ctx, ∀ arm ∈ arms, ∃ v, Admit d ctx true arm v ∧
      Finished h dst env box.edges (Asked ctx arm v) ∧
      ∀ bits g sub, Frame d true bits g ctx sub (Asked ctx arm v) →
        Frame d true bits (g.set (ReuseSlot r) .absent) ctx sub (Asked ctx arm v) := by
  obtain ⟨ctx,u,ad,_,last⟩ := selectedEntry r built range found body live modes
  rw [shape] at ad
  refine ⟨ctx,?_⟩
  intro arm mem
  obtain ⟨v,ok,dead⟩ := elimLast ad last arm mem
  exact ⟨v,ok,finishedOfDead opened privateBox dead,fun _ _ _ fr => forgetSlot fr dead⟩

variable {env : Slots} {fields : List Ref} {ask : Nat → Prop}

-- Instrument the existing field-path reader in the proof only. Include the
-- attempted address on a missing cell or field, not just successful reads.
def traced (h : Heap) (p : Ref) : List Nat → List Ref × Option Nat
  | [] => ([p],(h p).map Node.value)
  | i::is =>
    match h p with
    | none => ([p],none)
    | some n =>
      match n.edges[i]? with
      | none => ([p],none)
      | some q =>
        let t := traced h q is
        (p::t.1,t.2)

theorem traceRead (path : List Nat) :
    (traced h p path).2 = read h p path ∧
    ∀ q ∈ (traced h p path).1, Reach h p q := by
  induction path generalizing p with
  | nil => simp [traced,Regions.read,Reach.here]
  | cons i is ih =>
    cases e : h p with
    | none => simp [traced,Regions.read,e,Reach.here]
    | some n =>
      cases m : n.edges[i]? with
      | none => simp [traced,Regions.read,e,m,Reach.here]
      | some r =>
        obtain ⟨eq,reach⟩ := ih (p := r)
        constructor
        · simp [traced,Regions.read,e,m,eq]
        · intro q mem
          simp only [traced,e,m,List.mem_cons] at mem
          rcases mem with rfl|tail
          · exact .here
          · exact .next e (List.mem_of_getElem? m) (reach _ tail)

theorem noReads : Independent h dst p ↔ ∀ path, dst ∉ (traced h p path).1 := by
  constructor
  · exact fun safe path m => safe ((traceRead path).2 dst m)
  · intro avoid path
    induction path with
    | here => exact avoid [] List.mem_cons_self
    | next e m _ ih =>
      obtain ⟨i,eq⟩ := List.mem_iff_getElem?.mp m
      apply ih
      intro tail mem
      exact avoid (i::tail) (by simp [traced,e,eq,mem])

theorem Finished.noReads (done : Finished h dst env fields ask)
    (avail : Available env fields ask p) (path : List Nat) :
    dst ∉ (traced h p path).1 := AutoRegion.noReads.mp (done p avail) path

-- Can carry the certificate to a later write across immutable allocations.
theorem Finished.extend (done : Finished h dst env fields ask) (ok : OK h)
    (live : ∀ p, Available env fields ask p → Present h p)
    (ext : ∀ r, Present h r → later r = h r) : Finished later dst env fields ask :=
  fun p available path => done p available (priorReach ok (live p available) ext path).1

-- The same write preserves both the remaining input observations and the
-- logical output. Reuse the existing no-escape proof for the latter.
theorem Finished.commit (done : Finished h dst env fields ask)
    (r : Reuse) {label : Ref → Nat} {fresh : Ref} (atDst : label dst = Infer.site r.dst)
    (ok : OK h) (free : h fresh = none) (n : Node)
    (args : ∀ p ∈ n.edges, p.depth ≤ dst.depth ∧ Present h p)
    (rep : Represents (add h fresh n) label fresh r.logical) :
    OK (add h dst n) ∧
    (∀ p, Available env fields ask p → ∀ path, read (add h dst n) p path = read h p path) ∧
    ∀ path, read (add h dst n) dst path = read (add h fresh n) fresh path :=
  ⟨reuseOK ok n args,fun p avail => (done p avail).read (fun _ ne => by simp [add,ne]),
    reuseResult r atDst ok free n (fun p m => (args p m).2) rep⟩

-- A sibling built later may share all of the saved fields. It still cannot
-- introduce a path back to dst if its own fields were independent.
theorem newSibling {q : Ref} {n : Node} (ok : OK h) (empty : h q = none)
    (apart : q ≠ dst) (args : ∀ p ∈ n.edges, Present h p ∧ Independent h dst p) :
    Independent (add h q n) dst q := by
  intro path
  cases path with
  | here => exact apart rfl
  | next e m sub =>
    simp [add] at e
    rw [← e] at m
    have ext : ∀ r, Present h r → add h q n r = h r := by
      rintro r ⟨t,eq⟩
      have ne : r ≠ q := by intro a; subst r; simp [empty] at eq
      simp [add,ne]
    exact (args _ m).2 (priorReach ok (args _ m).1 ext sub).1

-- Two slots may alias even when the first name is completely dead.
example (h : Heap) (dst : Ref) :
    ¬Finished h dst (fun _ => some dst) [] (fun j => j = 1) := by
  intro done
  exact done dst (.inr ⟨1,rfl,rfl⟩) .here

-- A shared child survives an overwrite, but a deferred projection observes
-- the replacement instead. All three cells are at the same region depth.
private def left : Ref := ⟨0,1⟩
private def right : Ref := ⟨0,2⟩
private def baseHeap := add (add (fun _ => none) left ⟨7,[]⟩) right ⟨9,[]⟩
private def source := add baseHeap parent ⟨0,[left,left]⟩
private def target := add source parent ⟨0,[right,right]⟩
example : read source parent [1] = read target left [] ∧
    read source parent [1] ≠ read target parent [1] := by decide

#print axioms noReads
#print axioms newSibling
#print axioms savedField
#print axioms splitFinished
#print axioms selectedFinished
#print axioms Finished.commit
end AutoRegion
