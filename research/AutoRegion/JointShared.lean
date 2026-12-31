import JointRelease
import Yuta.Surface.Direct
import Yuta.Kernel.Dependencies

/-! A region is a group of addresses, independent of array order. The group
and the placement proofs are ghost data. Only context positions are used
to choose a destination, before looking at any runtime pointer. -/
namespace AutoRegion.Joint
open Yuta.Term Yuta.Metatheory Yuta.Admission Surface.Machine
open IssuedMemory (Mem Permits)
open Research.Ownership (Rights Trace)
open Authority.Ledger (HoldsAll retire returnAll)

variable {h s : Store} {ps : List Ptr} {g : List Value} {u v w : Uses}
  {xs is : List Nat} {z : Nat} {b : Box} {inside : Bool}
  {P S : Scope} {m : Mem} {a f : Rights} {D : Fams} {F : Uses → Uses}

-- Complete for exact source weakenings of already admissible terms.
-- This also covers permutations and annotations under arbitrarily many binders.
theorem rebase_complete (ok : Yuta.Typing.Ready D.sig) (caller : Known D P)
    (ρ : Ren) {t a u} (term : TermOK D P t a u) :
    (Direct.rebase ok caller ρ (Yuta.Metatheory.run ρ.sub t)).isSome = true := by
  have back : Direct.lowerNames ρ (Yuta.Metatheory.run ρ.sub t) = t := by
    unfold Direct.lowerNames
    rw [runRun]
    have inv : Yuta.Metatheory.run (fun j => .var ((ρ.back j).getD 0)) ∘ ρ.sub = Expr.var := by
      funext i
      simp [Ren.sub,ρ.hit]
    rw [inv,idRun]; rfl
  obtain ⟨r,e⟩ := Direct.issue_complete ok caller term
  unfold Direct.rebase
  simp [back]
  split
  · rfl
  · rename_i err h
    rw [back,e] at h
    contradiction

-- An explicitly rebased term with the same expansion can also run
-- under the ownership semantics, starting with no heap or rights.
open Research.Ownership (empty noneHeld) in
theorem standaloneClosed (T : Table D) {t ρ} (r : Direct.Rebased D (scope []) ρ t)
    (same : (scope []).at_ r.body = S.at_ t) :
    let code := r.issued.output.code []
    ∃ v, Holds D true v (S.at_ t) ∧ ∃ n, ∀ k ≥ n,
      evalAt k [] code = .ok v ∧ Result #[] empty noneHeld noneHeld v
        ((eval k [] code).run #[]) (run k [] code #[]) := by
  rw [← same]
  exact closed T r.issued

-- is lists positions which may point into xs. Shared aliases are allowed.
def Covers (xs is : List Nat) (ps : List Ptr) (u : Uses) :=
  ∀ i, used u i → ∀ j, ps[i]?.getD none = some j → j ∈ xs → i ∈ is

def needs (is : List Nat) (u : Uses) := is.any (Bridge.support u)

theorem needs_iff : needs is u = true ↔ ∃ i ∈ is, used u i := by
  simp [needs,List.any_eq_true,Bridge.support,used]

theorem needs_plus : needs is (plus v w) = (needs is v || needs is w) := by
  apply Bool.eq_iff_iff.mpr
  rw [Bool.or_eq_true,needs_iff,needs_iff,needs_iff]
  constructor
  · rintro ⟨i,mem,d⟩
    by_cases e : (v i).get 1 = 0
    · exact .inr ⟨i,mem,fun f => d (by change (v i).get 1 + (w i).get 1 = 0; rw [e,f]; rfl)⟩
    · exact .inl ⟨i,mem,e⟩
  · rintro (⟨i,m,d⟩|⟨i,m,d⟩)
    · exact ⟨i,m,d.left⟩
    · exact ⟨i,m,d.right⟩

-- Both provenance and placement constrain only non-null children.
theorem AllowedAll.some_iff {A : Nat → Prop} :
    AllowedAll A ps ↔ ∀ j, some j ∈ ps → A j :=
  ⟨fun all j mem => all _ mem j rfl,by rintro all _ mem j rfl; exact all j mem⟩

theorem AllowedAll.mono {A B : Nat → Prop} (all : AllowedAll A ps)
    (imp : ∀ j, A j → B j) : AllowedAll B ps :=
  fun p mem j eq => imp j (all p mem j eq)

-- Each field points to a root paid for by the construction's bill.
def FromSlots (ps : List Ptr) (u : Uses) (b : Box) :=
  AllowedAll (fun j => remainingRoots ps u (some j)) b.children

theorem FromSlots.fn {n body} :
    FromSlots ps u (.fn (project none (plan n u) ps) body) :=
  AllowedAll.some_iff.mpr fun _ => projectedRoot

theorem FromSlots.node {n key tag} :
    FromSlots ps u (.node key tag (project none (plan n u) ps)) :=
  AllowedAll.some_iff.mpr fun _ => projectedRoot

theorem FromSlots.pair {l r p q}
    (x : Allowed (fun j => remainingRoots ps v (some j)) p)
    (y : Allowed (fun j => remainingRoots ps w (some j)) q) :
    FromSlots ps (plus v w) (.pair l r p q) := by
  refine AllowedAll.cons ?_ (AllowedAll.cons ?_ (by simp [AllowedAll]))
  · intro j eq
    obtain ⟨i,d,k⟩ := x j eq
    exact ⟨i,d.left,k⟩
  · intro j eq
    obtain ⟨i,d,k⟩ := y j eq
    exact ⟨i,d.right,k⟩

-- The cover translates the same field property into a placement obligation.
def Routes (xs : List Nat) (inside : Bool) (b : Box) :=
  AllowedAll (fun j => j ∈ xs → inside = true) b.children

theorem Covers.route (cover : Covers xs is ps u) (fields : FromSlots ps u b) :
    Routes xs (needs is u) b := by
  refine AllowedAll.mono fields ?_
  rintro j ⟨i,d,e⟩ hit
  exact needs_iff.mpr ⟨i,cover i d j e hit,d⟩

-- The same static choice covers any sub-bill of an open reduct.
theorem Covers.substitute {t out : Expr} (T : Table D) (r : Issued D S t)
    (bounds : Bounds D S F) (steps : Star (S.at_ t) out)
    (cover : Covers xs is ps (F r.cost.den)) :
    Yuta.Typing.Types D.sig S.ctx out r.ty ∧
    ∃ bill, Yuta.Typing.Spends (Yuta.Typing.flat D.sig) S.ctx out bill ∧
      ∀ v w, bill = plus v w → ∀ b, FromSlots ps v b →
        Routes xs (needs is (F r.cost.den)) b := by
  obtain ⟨ty,bill,sp,le,_⟩ := IssuedMemory.substituted T r bounds steps
  refine ⟨ty,bill,sp,?_⟩
  intro v w eq box src
  apply cover.route
  refine AllowedAll.mono src ?_
  rintro j ⟨i,d,e⟩
  have read : used bill i := eq.symm ▸ d.left (v := w)
  exact ⟨i,fun zero => read (((le i 1).2 (by rw [zero]; decide)).trans zero),e⟩

-- A reusable capture can ignore all linear positions, even after substitution.
theorem captureOutside (bounds : Bounds D S F) (cap : Capture S.frame u)
    (linear : ∀ i ∈ is, ∃ binder, (Yuta.Typing.frame D.sig S.ctx)[i]? = some binder ∧
      binder.mode = .linear) : needs is (F u) = false := by
  apply Bool.eq_false_iff.mpr
  intro hit
  obtain ⟨i,mem,d⟩ := needs_iff.mp hit
  obtain ⟨_,e,l⟩ := linear i mem
  exact d (LinearMemory.noCapture (bounds.capture u cap) e l)

-- Proof-only update of the group when an address changes owners.
def assign (xs : List Nat) (z : Nat) (inside : Bool) :=
  if inside then z :: xs.erase z else xs.erase z

structure Region (h : Store) (xs : List Nat) : Prop where
  unique : xs.Nodup
  closed : Authority.Closed (graph h) (fun p => p.slot ∈ xs)

theorem Region.empty : Region h [] := ⟨by simp,by simp [Authority.Closed]⟩

theorem Region.member (r : Region h xs) {j : Nat} :
    j ∈ assign xs z inside ↔ (j = z ∧ inside = true) ∨ (j ≠ z ∧ j ∈ xs) := by
  cases inside <;> simp [assign,r.unique.mem_erase_iff]

-- Only edges crossing the boundary matter. A self-edge of the new box
-- is internal regardless of the placement. Representation and ticket
-- checks are separate obligations of save and closure below.
theorem Region.install (r : Region h xs) (route : Routes xs inside b)
    (atZ : s[z]? = some b) (same : ∀ i : Nat, i ≠ z → s[i]? = h[i]?)
    (free : ∀ {i : Nat} {old}, h[i]? = some old → some z ∉ old.children) : Region s (assign xs z inside) := by
  constructor
  · cases inside <;> simp [assign,r.unique.erase z,r.unique.not_mem_erase]
  intro p n read outside q edge hit
  unfold graph Cells.graph at read
  split at read <;> try contradiction
  obtain ⟨box,load,rfl⟩ := Option.map_eq_some_iff.mp read
  obtain ⟨ptr,child,eq⟩ := List.mem_filterMap.mp edge
  cases ptr with
  | none => contradiction
  | some j =>
    cases eq
    change p.slot ∉ assign xs z inside at outside
    change j ∈ assign xs z inside at hit
    rw [r.member] at hit outside
    by_cases e : p.slot = z
    · rw [e,atZ] at load
      cases load
      apply outside
      exact .inl ⟨e,hit.elim And.right fun h => route _ child j rfl h.2⟩
    · rw [same _ e] at load
      rcases hit with ⟨same,_⟩|⟨_,mem⟩
      · subst j; exact free load child
      · exact r.closed (ref p.slot) (payload p.slot box) (by simp [graph,Cells.graph,load])
          (fun k => outside (.inr ⟨e,k⟩)) (ref j) (List.mem_filterMap.mpr ⟨_,child,rfl⟩) mem

theorem Region.push (r : Region h xs) (base : Closed h)
    (route : Routes xs inside b) :
    Region (h.push b) (assign xs h.size inside) := by
  apply r.install route (by simp)
  · intro i ne
    simp [Array.getElem?_push,ne]
  · intro i old e mem
    have bound : h.size < h.size := base e _ mem
    exact Nat.lt_irrefl _ bound

theorem Region.reuse (r : Region h xs) (fit : Layout P ps u h m a f)
    (ticket : a z ≠ none) (route : Routes xs inside b) :
    Region (replace h z b) (assign xs z inside) := by
  obtain ⟨k,owned⟩ := Option.ne_none_iff_exists'.mp ticket
  obtain ⟨i,p,_,d,e,rfl⟩ := (fit.assigned z).mp ⟨k,owned⟩
  obtain ⟨_,read⟩ := fit.live i p d e
  unfold Cells.graph at read
  split at read <;> try contradiction
  obtain ⟨_,load,_⟩ := Option.map_eq_some_iff.mp read
  have lt := (Array.getElem?_eq_some_iff.mp load).choose
  apply r.install route (by simp [replace,lt]) (replace_other _ _ _)
  · intro j old get mem
    exact ticket (Cells.fieldShared fit get (p := ref p.slot) (List.mem_filterMap.mpr ⟨_,mem,rfl⟩))

-- A position is new exactly when the weakening has no preimage there.
-- n is the number of slots, including absent values.
def added (ρ : Ren) (n : Nat) :=
  (List.range n).filter fun i => (ρ.back i).isNone

variable {ρ : Ren} {n : Nat}

theorem added_iff {i : Nat} : i ∈ added ρ n ↔ i < n ∧ ρ.back i = none := by
  simp [added]

theorem needs_pull (ρ : Ren) (n : Nat) (u : Uses) :
    needs (added ρ n) (ρ.pull u) = false := by
  apply Bool.eq_false_iff.mpr
  intro hit
  obtain ⟨i,m,d⟩ := needs_iff.mp hit
  exact d (by rw [ρ.pullNo (added_iff.mp m).2]; rfl)

-- The outside context gains the binder only for an outside construction.
-- These are the renamings of Extends.fresh / Extends.add.
def extendRegion (ρ : Ren) (inside : Bool) :=
  if inside then ρ.then .fresh else ρ.up

theorem added_extend (ρ : Ren) (n : Nat) (inside : Bool) :
    added (extendRegion ρ inside) (n+1) =
      if inside then 0 :: (added ρ n).map Nat.succ else (added ρ n).map Nat.succ := by
  unfold added
  rw [List.range_succ_eq_map,List.filter_cons,List.filter_map]
  cases inside
  · have eq : (fun i => ((extendRegion ρ false).back i).isNone) ∘ Nat.succ =
        fun i => (ρ.back i).isNone := by
      funext i
      change ((ρ.back i).map Nat.succ).isNone = _
      cases ρ.back i <;> rfl
    rw [eq]; rfl
  · rfl

theorem Covers.empty : Covers [] (added Ren.same n) ps u := by simp [Covers]

-- The caller slots represented in the embedding are the only ones
-- requiring a physical premise. Newly introduced aliases are unrestricted.
theorem covers_iff :
    Covers xs (added ρ ps.length) ps u ↔
      ∀ i, used u (ρ.to i) → ∀ j, ps[ρ.to i]?.getD none = some j → j ∉ xs := by
  constructor
  · intro c i d j e mem
    have no := (added_iff.mp (c _ d _ e mem)).2
    rw [ρ.hit] at no
    contradiction
  · intro old k d j e mem
    refine added_iff.mpr ⟨?_,?_⟩
    · apply Classical.byContradiction; intro bad
      rw [List.getElem?_eq_none (Nat.le_of_not_gt bad)] at e
      cases e
    · cases eq : ρ.back k with
      | none => rfl
      | some i =>
        obtain rfl := ρ.only i k eq
        exact (old i d j e mem).elim

-- Extension may insert names anywhere. The first weakening protects
-- previous local bindings, the second one accounts for the new ones.
theorem Covers.weaken {old : List Ptr} {τ : Ren}
    (c : Covers xs (added ρ old.length) old u)
    (keep : ∀ i, used v (τ.to i) → used u i ∧
      ps[τ.to i]?.getD none = old[i]?.getD none) :
    Covers xs (added (ρ.then τ) ps.length) ps v := by
  apply covers_iff.mpr
  intro i d j e
  obtain ⟨read,eq⟩ := keep (ρ.to i) d
  exact covers_iff.mp c i read j (eq.symm.trans e)

-- The old names are evaluated in a caller view in which the region's
-- addresses are vacant. The new slots can contain arbitrary aliases.
theorem Covers.ofCaller {old : List Ptr}
    (env : RepOn h g old u)
    (vacant : ∀ j ∈ xs, h[j]? = none)
    (keep : ∀ i, used v (ρ.to i) → used u i ∧
      ps[ρ.to i]?.getD none = old[i]?.getD none) :
    Covers xs (added ρ ps.length) ps v := by
  apply covers_iff.mpr
  intro i d j eq mem
  obtain ⟨read,e⟩ := keep i d
  have bound := (env i read).bound
  rw [← e,eq] at bound
  have lt : j < h.size := bound
  have load := vacant j mem
  rw [Array.getElem?_eq_getElem lt] at load
  contradiction

-- For an actual checker hit, Extends supplies both the new bill and
-- zero demand on the added slots. Fits.live also works for sparse views:
-- the addresses can be arbitrary holes, including discharged operands.
theorem checkedExtension {t : Expr} {before : Yuta.Admission.Walk D S t}
    {T : Scope} {H : Regions.Heap} {old : List Ptr}
    (ok : Yuta.Typing.Ready D.sig) (ext : Extends D ρ S T)
    (hit : before.bill true = some u) (after : Yuta.Admission.Walk D T (Yuta.Metatheory.run ρ.sub t))
    (fit : IssuedMemory.Fits P (slots old) Regions.Ref.slot u H m a f)
    (vacant : ∀ j ∈ xs, H (ref j) = none)
    (keep : ∀ i, used u i → ps[ρ.to i]?.getD none = old[i]?.getD none) :
    after.bill true = some (ρ.pull u) ∧
    Covers xs (added ρ ps.length) ps (ρ.pull u) ∧
    needs (added ρ ps.length) (ρ.pull u) = false := by
  refine ⟨ext.bill ok hit after,covers_iff.mpr ?_,needs_pull ..⟩
  intro i d j eq mem
  have read : used u i := by
    unfold used at d
    rw [ρ.pullAt (ρ.hit i)] at d
    exact d
  have e := (keep i read).symm.trans eq
  obtain ⟨_,load⟩ := fit.live i (ref j) read (by simp [slots,e])
  rw [vacant j mem] at load
  contradiction

theorem Covers.bind {d : YutaUsage.D} (nd : xs.Nodup) (cover : Covers xs (added ρ ps.length) ps w)
    (away : ∀ i, used w i → ps[i]?.getD none ≠ some z) :
    Covers (assign xs z inside) (added (extendRegion ρ inside) (some z :: ps).length) (some z :: ps) (Yuta.Metatheory.push d w) := by
  rw [List.length_cons,added_extend]
  rintro (_|i) read j eq mem
  · change some z = some j at eq
    cases eq
    cases inside
    · exact (nd.not_mem_erase mem).elim
    · simp
  · have ne : j ≠ z := by rintro rfl; exact away i read eq
    have old : j ∈ xs := by
      cases inside <;> simpa [assign,ne,List.mem_erase_of_ne ne] using mem
    have pos := cover i read j eq old
    cases inside <;> simp [pos]

-- Scan the existing sparse account, including only runtime uses. An
-- already consumed operand is absent from the residual account.
def sparseNeeds (ρ : Ren) (n : Nat) (s : Sparse) (skip : Option Nat := none) :=
  (s.entries 0).any fun (i,d) =>
    i < n && (ρ.back i).isNone && skip != some i && d.get 1 != 0

theorem sparseNeeds_eq (ρ : Ren) (n : Nat) (s : Sparse) (skip : Option Nat) :
    sparseNeeds ρ n s skip =
      needs (added ρ n) (fun i => if skip = some i then 0 else s.den i) := by
  apply Bool.eq_iff_iff.mpr
  rw [needs_iff]
  simp only [sparseNeeds,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq,
    Option.isNone_iff_eq_none,bne_iff_ne,added_iff]
  constructor
  · rintro ⟨⟨j,d⟩,mem,⟨⟨⟨lt,no⟩,keep⟩,read⟩⟩
    obtain ⟨i,e,k⟩ := s.fromEntries 0 _ mem
    simp only [Nat.zero_add] at e
    change j = i at e
    subst j
    exact ⟨i,⟨lt,no⟩,by simp only [used,ite_eq_right keep]; rw [k]; exact read⟩
  · rintro ⟨i,⟨lt,no⟩,read⟩
    by_cases e : skip = some i
    · exact (read (by simp only [ite_eq_left e]; rfl)).elim
    have d : used s.den i := by simpa only [used,ite_eq_right e] using read
    exact ⟨(i,s.den i),by simpa using s.inEntries 0 i d.spent,⟨⟨lt,no⟩,e⟩,d⟩

variable {t k : Expr} {mode : YutaUsage.Grant}

-- A binder directly eliminated by the next rule starts a local group.
-- A mere transfer, even at count one, does not force a group.
def placeInside (ρ : Ren) (make : Issued D S t)
    (next : Issued D (S.bind ⟨mode,make.ty⟩) k) :=
  next.consume == some 0 || sparseNeeds ρ S.names.length make.cost

theorem placeInside_iff (make : Issued D S t)
    (next : Issued D (S.bind ⟨mode,make.ty⟩) k) :
    placeInside ρ make next = true ↔
      (subject k = some 0 ∧ mode = .linear) ∨
      ∃ i < S.names.length, ρ.back i = none ∧ used make.cost.den i := by
  simp only [placeInside,Bool.or_eq_true,beq_iff_eq,Issued.consume,Scope.consume_iff,
    Scope.bind,List.getElem?_cons_zero,Option.some.injEq,sparseNeeds_eq,reduceCtorEq,
    ite_false,needs_iff,added_iff,and_assoc]

-- If no runtime dependency forces an inside placement, choosing it
-- certifies that the continuation actually consumes the new shell.
theorem placeInside_last (make : Issued D S t)
    (next : Issued D (S.bind ⟨mode,make.ty⟩) k)
    (localBox : placeInside ρ make next = true)
    (independent : needs (added ρ S.names.length) make.cost.den = false) :
    Last next.cost.den 0 ∧ ¬used next.remaining 0 := by
  have hit : next.consume = some 0 := by
    simpa [placeInside,sparseNeeds_eq,independent] using localBox
  exact ⟨(next.consumption hit).2.1,fun d => d (by rw [next.remainingConsumed hit]; rfl)⟩

-- Local temporaries can start a group even with no inputs. Otherwise
-- the support of the construction suffices to decide the destination.
theorem Region.save {x : Value} {d : YutaUsage.D} (r : Region h xs)
    (cover : Covers xs (added ρ ps.length) ps u) (env : RepOn h g ps u) (base : Closed h)
    (new : Shell h x b) (part : u = plus v w) (src : FromSlots ps v b)
    (seed : Bool) :
    let dest := seed || needs (added ρ ps.length) v
    Closed (h.push b) ∧ Region (h.push b) (assign xs h.size dest) ∧
    Covers (assign xs h.size dest) (added (extendRegion ρ dest) (some h.size :: ps).length) (some h.size::ps) (Yuta.Metatheory.push d w) ∧
    RepOn (h.push b) (x::g) (some h.size::ps) (Yuta.Metatheory.push d w) := by
  intro dest
  have left : Covers xs (added ρ ps.length) ps v := fun j e => cover j (part.symm ▸ e.left (v := w))
  have right : Covers xs (added ρ ps.length) ps w := fun j e => cover j (part.symm ▸ e.right (u := v))
  have rest := (RepOn.split.mp (part ▸ env)).2
  have grow : Grows h (h.push b) := .push .refl b new.bound
  refine ⟨grow.closed base,r.push base ?_,right.bind r.unique ?_,
    (rest.move (live := fun _ => True) grow.preserves (fun _ _ => trivial)).cons
      (new.place (live := fun _ => True) (by simp) grow.preserves (fun _ _ => trivial))⟩
  · exact AllowedAll.mono (left.route src) fun _ localChild mem => by simp [dest,localChild mem]
  · intro i d eq
    have lt := (rest i d).bound
    rw [eq] at lt
    exact Nat.lt_irrefl h.size lt

-- The outside branch is exact for the runtime support. Erased type
-- dependencies need not descend along the same embedding.
theorem placeOutside_iff (make : Issued D S t)
    (next : Issued D (S.bind ⟨mode,make.ty⟩) k) :
    placeInside ρ make next = false ↔ next.consume ≠ some 0 ∧
      ∃ v, ∀ i < S.names.length, used make.cost.den i ↔ used (ρ.pull v) i := by
  simp only [placeInside,sparseNeeds_eq,reduceCtorEq,ite_false,Bool.or_eq_false_iff,
    beq_eq_false_iff_ne]
  apply and_congr_right
  intro _
  constructor
  · intro no
    refine ⟨fun i => make.cost.den (ρ.to i),?_⟩
    intro j lt
    unfold used
    cases e : ρ.back j with
    | none =>
      rw [ρ.pullNo e]
      exact ⟨fun d => (Bool.false_ne_true (no.symm.trans
        (needs_iff.mpr ⟨j,added_iff.mpr ⟨lt,e⟩,d⟩))).elim,fun d => (d rfl).elim⟩
    | some i => rw [ρ.pullAt e,ρ.only i j e]
  · rintro ⟨v,agree⟩
    apply Bool.eq_false_iff.mpr
    intro hit
    obtain ⟨i,m,d⟩ := needs_iff.mp hit
    obtain ⟨lt,no⟩ := added_iff.mp m
    exact (agree i lt).mp d (by rw [ρ.pullNo no]; rfl)

-- σ is the substitution of the dependent context, not the name
-- renaming ρ. Keep the caller's entries as well as the inferred type.
def typeRoots (outer : Ctx) (σ : Yuta.Metatheory.Sub) (ty : Expr) :=
  footprint ty ||| footprint.all ((List.range outer.length).map σ)

def outerType (outer inner : Ctx) (σ : Yuta.Metatheory.Sub) (ty : Expr) : Option Expr :=
  let (g,s) := Yuta.Typing.shrinkCtx inner (typeRoots outer σ ty)
  let a := Yuta.Metatheory.run s ty
  if g == outer && Yuta.Metatheory.run σ a == ty then some a else none

theorem outerType_iff {outer inner : Ctx} {σ : Yuta.Metatheory.Sub} {ty a : Expr} :
    let cut := Yuta.Typing.shrinkCtx inner (typeRoots outer σ ty)
    outerType outer inner σ ty = some a ↔
      cut.1 = outer ∧ Yuta.Metatheory.run σ a = ty ∧ Yuta.Metatheory.run cut.2 ty = a := by
  intro cut
  unfold outerType
  dsimp only
  split
  · rename_i good
    simp only [Bool.and_eq_true,beq_iff_eq] at good
    constructor
    · intro eq
      cases eq
      exact ⟨good.1,good.2,rfl⟩
    · exact fun h => congrArg some h.2.2
  · rename_i no
    simp only [Bool.and_eq_true,beq_iff_eq] at no
    constructor
    · intro e; contradiction
    · rintro ⟨g,eq,rfl⟩
      exact (no ⟨g,eq⟩).elim

theorem outerType_sound {outer inner : Ctx} {σ : Yuta.Metatheory.Sub} {ty a : Expr}
    (tidy : Yuta.Typing.Tidy D.sig)
    (formed : Yuta.Typing.TypeOf D.sig inner ty) (hit : outerType outer inner σ ty = some a) :
    Yuta.Typing.TypeOf D.sig outer a ∧ Yuta.Metatheory.run σ a = ty := by
  have mapped := Yuta.Typing.shrink_ren inner (typeRoots outer σ ty)
  have j := formed.renameOn tidy (On.union.mp mapped).1
  obtain ⟨ctx,eq,rfl⟩ := outerType_iff.mp hit
  rw [ctx] at j
  exact ⟨j,eq⟩

-- A successful projection leaves exactly as many dependencies as the
-- caller has entries, including those needed by retained annotations.
theorem outerType_count {outer inner : Ctx} {σ : Yuta.Metatheory.Sub} {ty a : Expr}
    (hit : outerType outer inner σ ty = some a) :
    (Yuta.Typing.dependencies inner (typeRoots outer σ ty)).length = outer.length := by
  rw [Yuta.Typing.dependencies_length,(outerType_iff.mp hit).1]

-- Use the existing dependency cut first. If the caller's order differs
-- or a dependency disappears by conversion, try the normal form in the
-- caller's order. The inverse is only a proposal, never trusted.
def projectType (ok : Yuta.Typing.Ready D.sig) {outer inner : Ctx}
    (wf : Yuta.Typing.Formed D.sig inner) (caller : Yuta.Typing.Formed D.sig outer)
    (σ : Yuta.Metatheory.Sub) (ty : Expr) (formed : Yuta.Typing.TypeOf D.sig inner ty) :
    Option {a : Expr // Yuta.Typing.TypeOf D.sig outer a ∧ Join (Yuta.Metatheory.run σ a) ty} :=
  match hit : outerType outer inner σ ty with
  | some a =>
    have h := outerType_sound ok.tidy formed hit
    some ⟨a,h.1,by rw [h.2]; exact .refl _⟩
  | none =>
    let sn := Yuta.Typing.typeSN ok wf formed
    let normal := Yuta.Decision.Total.nf ty sn
    let back := fun j => Expr.var (((List.range outer.length).find? (fun i => σ i == .var j)).getD 0)
    let a := Yuta.Metatheory.run back normal
    if eq : Yuta.Metatheory.run σ (still a) == normal then
      match typeWR ok caller a with
      | .isTrue h => some ⟨still a,h.1,normal,by rw [eq_of_beq eq]; exact .refl,
          (Yuta.Decision.Total.nfSpec sn).1⟩
      | .isFalse _ => none
    else none

-- The continuation keeps its original binder. Change just the head of
-- the context by conversion, with the identity substitution on names.
theorem bindConversion {a b : Expr} (wf : Yuta.Typing.Formed D.sig S.ctx)
    (ty : Yuta.Typing.TypeOf D.sig S.ctx b) (eq : Join a b) :
    Follows D (S.bind ⟨mode,a⟩) (S.bind ⟨mode,b⟩) := by
  have r : Renamed D Expr.var (⟨mode,a⟩::S.ctx) (⟨mode,b⟩::S.ctx) := by
    apply Renamed.same (formedOn wf ty)
    intro i c e
    cases i with
    | zero =>
      cases e
      refine ⟨_,rfl,rfl,?_⟩
      rw [← runShift]
      exact eq.symm.runBoth _
    | succ i => exact ⟨c,e,rfl,.refl _⟩
  have f := Follows.mk (S := S.bind ⟨mode,a⟩) r.moved
  simpa [Scope.map,Scope.bind,idRun] using f

section
variable {outer : Ctx} (ok : Yuta.Typing.Ready D.sig) (known : Known D S)
  (caller : Yuta.Typing.Formed D.sig outer) (σ : Yuta.Metatheory.Sub)

-- Keep the typing and conversion proofs on the chosen binder. The cheap
-- usage test runs first and skips normalization for local allocations.
def issuedOuter (ρ : Ren) (make : Issued D S t)
    (next : Issued D (S.bind ⟨mode,make.ty⟩) k) :=
  if placeInside ρ make next then none
  else projectType ok known.formed caller σ make.ty make.formed

def issuedRen (ρ : Ren) (make : Issued D S t)
    (next : Issued D (S.bind ⟨mode,make.ty⟩) k) :=
  extendRegion ρ (issuedOuter ok known caller σ ρ make next).isNone

theorem issuedOuter_iff (make : Issued D S t)
    (next : Issued D (S.bind ⟨mode,make.ty⟩) k) (a) :
    issuedOuter ok known caller σ ρ make next = some a ↔
      next.consume ≠ some 0 ∧
      (∃ v, ∀ i < S.names.length, used make.cost.den i ↔ used (ρ.pull v) i) ∧
      projectType ok known.formed caller σ make.ty make.formed = some a := by
  rw [← and_assoc,← placeOutside_iff]
  unfold issuedOuter
  cases placeInside ρ make next <;> simp
end

theorem issuedRen_extends {σ : Yuta.Metatheory.Sub} (make : Issued D S t)
    (next : Issued D (S.bind ⟨mode,make.ty⟩) k)
    (ok : Yuta.Typing.Ready D.sig) (known : Known D S)
    (move : Moved D σ P.ctx S.ctx) (wide : Wide ρ (P.map σ S.ctx) S)
    (caller : Yuta.Typing.Formed D.sig P.ctx) :
    let choice := issuedOuter ok known caller σ ρ make next
    Extends D (issuedRen ok known caller σ ρ make next)
      (choice.elim P (fun a => P.bind ⟨mode,a.val⟩)) (S.bind ⟨mode,make.ty⟩) := by
  unfold issuedRen
  cases hit : issuedOuter ok known caller σ ρ make next with
  | none =>
    have ext : Extends D ρ P S := ⟨_,.mk move,wide⟩
    refine ext.trans ok (q := .fresh) ?_
    refine ⟨_,.mk (shifted known.formed ⟨mode,make.ty⟩ make.formed).moved,
      fun _ => rfl,rfl,?_⟩
    funext j
    exact (congrFun (runShift 1) _).symm
  | some a =>
    obtain ⟨ty,eq⟩ := a.property
    have f := Follows.mk (S := P.bind ⟨mode,_⟩) (move.under ok (b := mode) ty)
    rw [mapBind,onBinder] at f
    exact Extends.follow ok ⟨_,f,wide.bind _⟩ (bindConversion known.formed make.formed eq)

theorem extendChecked (make : Issued D S t)
    (next : Issued D (S.bind ⟨mode,make.ty⟩) k)
    (ok : Yuta.Typing.Ready D.sig) (known : Known D S) (caller : Yuta.Typing.Formed D.sig P.ctx) (ext : Extends D ρ P S) :
    ∃ σ, Moved D σ P.ctx S.ctx ∧ Wide ρ (P.map σ S.ctx) S ∧
      Extends D (issuedRen ok known caller σ ρ make next)
        ((issuedOuter ok known caller σ ρ make next).elim P (fun a => P.bind ⟨mode,a.val⟩))
        (S.bind ⟨mode,make.ty⟩) := by
  obtain ⟨_,⟨move⟩,wide⟩ := ext
  rename_i σ h
  have eq : S.ctx = h := wide.ctx
  subst h
  exact ⟨σ,move,wide,issuedRen_extends make next ok known move wide caller⟩

-- Only the two judgments and the current embedding select the weakening.
-- The physical premises are unchanged from Region.save.
theorem Region.issuedSave {outer : Ctx} (ok : Yuta.Typing.Ready D.sig) (known : Known D S)
    (caller : Yuta.Typing.Formed D.sig outer) (σ : Yuta.Metatheory.Sub) {x : Value} (make : Issued D S t)
    (next : Issued D (S.bind ⟨mode,make.ty⟩) k)
    (r : Region h xs) (len : ps.length = S.names.length)
    (cover : Covers xs (added ρ ps.length) ps u) (env : RepOn h g ps u) (base : Closed h)
    (new : Shell h x b) (part : u = plus make.cost.den (tail next.cost.den))
    (src : FromSlots ps make.cost.den b) :
    let dest := (issuedOuter ok known caller σ ρ make next).isNone
    Closed (h.push b) ∧ Region (h.push b) (assign xs h.size dest) ∧
    Covers (assign xs h.size dest) (added (issuedRen ok known caller σ ρ make next) (ps.length+1))
      (some h.size::ps) next.cost.den ∧
    RepOn (h.push b) (x::g) (some h.size::ps) next.cost.den := by
  have eta : Yuta.Metatheory.push (next.cost.den 0) (tail next.cost.den) = next.cost.den := by
    funext i; cases i <;> rfl
  have result := r.save (d := next.cost.den 0) cover env base new part src
    (next.consume == some 0 || (projectType ok known.formed caller σ make.ty make.formed).isNone)
  dsimp only at result
  rw [eta] at result
  have choose : (issuedOuter ok known caller σ ρ make next).isNone =
      ((next.consume == some 0 || (projectType ok known.formed caller σ make.ty make.formed).isNone) ||
        needs (added ρ ps.length) make.cost.den) := by
    simp only [issuedOuter,placeInside,sparseNeeds_eq,reduceCtorEq,ite_false,len]
    cases next.consume == some 0 <;> cases needs (added ρ S.names.length) make.cost.den <;> simp
  simpa only [issuedRen,choose,List.length_cons] using result

-- Both the ownership and the lifetime of the new closure follow from the
-- same split. A variable can occur on both sides when its mode permits it.
theorem Region.closure {body : Code} {i : Nat} {d : YutaUsage.D}
    (r : Region h xs) (cover : Covers xs (added ρ ps.length) ps u)
    (env : RepOn h g ps u) (fit : Layout P ps u h m a f) (back : Backed h m)
    (perm : Permits P S) (part : u = plus v w) (cap : Capture S.frame w)
    (lin : P.names[i]? = some (.linear)) (last : Last u i)
    (paid : used v i) (atSlot : ps[i]?.getD none = some z) :
    let mask := plan S.names.length w
    let box := Box.fn (project none mask ps) body
    let val := Value.fn (project .absent mask g) body
    let localBox := needs (added ρ ps.length) w
    Trace m a (renewed m z) (renew m a z) ∧
    Closed (replace h z box) ∧
    Region (replace h z box) (assign xs z localBox) ∧
    Covers (assign xs z localBox) (added (extendRegion ρ localBox) (some z :: ps).length) (some z::ps) (Yuta.Metatheory.push d w) ∧
    RepOn (replace h z box) (val::g) (some z::ps) (Yuta.Metatheory.push d w) := by
  intro mask box val localBox
  have read : used u i := part.symm ▸ paid.left (v := w)
  have sub (j) (b : used w j) : used u j := part.symm ▸ b.right (u := v)
  have tailCover : Covers xs (added ρ ps.length) ps w := fun j e => cover j (sub j e)
  obtain ⟨new,shared⟩ := env.reusable (body := body) fit perm part cap z
  obtain ⟨tr,_,_,_,rep⟩ := recycle (d := d) env fit back lin part last paid atSlot new shared
  obtain ⟨k,t⟩ := (fit.assigned z).mpr
    ⟨i,ref z,lin,read,by simp [slots,atSlot],rfl⟩
  have ticket : a z ≠ none := by rw [t]; simp
  refine ⟨tr,new.closed (Cells.closed fit) z,r.reuse fit ticket (tailCover.route FromSlots.fn),tailCover.bind r.unique ?_,rep⟩
  intro j b
  exact (outside fit lin read atSlot (replace_other h z box)).2 j (sub j b) fun eq => by
    subst j; exact b (last _ _ part paid).2

-- A replacement closure stores the residual environment. Its consumed
-- operand must not count as a capture even when that operand was local.
def residualRen (ρ : Ren) (step : Issued D S t) :=
  extendRegion ρ (sparseNeeds ρ S.names.length step.cost step.consume)

theorem Region.issuedClosure {body : Code} {i : Nat} {d : YutaUsage.D}
    (step : Issued D S t) (r : Region h xs) (len : ps.length = S.names.length)
    (cover : Covers xs (added ρ ps.length) ps step.cost.den)
    (env : RepOn h g ps step.cost.den) (fit : Layout P ps step.cost.den h m a f)
    (back : Backed h m) (perm : Permits P S) (pick : P.consume t = some i)
    (cap : Capture S.frame step.remaining) (atSlot : ps[i]?.getD none = some z) :
    let mask := plan S.names.length step.remaining
    let box := Box.fn (project none mask ps) body
    let val := Value.fn (project .absent mask g) body
    let dest := sparseNeeds ρ S.names.length step.cost step.consume
    Trace m a (renewed m z) (renew m a z) ∧
    Closed (replace h z box) ∧
    Region (replace h z box) (assign xs z dest) ∧
    Covers (assign xs z dest) (added (residualRen ρ step) (ps.length+1))
      (some z::ps) (Yuta.Metatheory.push d step.remaining) ∧
    RepOn (replace h z box) (val::g) (some z::ps) (Yuta.Metatheory.push d step.remaining) := by
  have hit : step.consume = some i := perm.pick pick
  have part := step.partition
  rw [hit] at part
  have paid : used (delta i) i := by simp [used,delta]
  have result := r.closure (body := body) (d := d) cover env fit back perm
    part cap (Scope.consume_iff.mp pick).2 (step.consumption hit).2.1 paid atSlot
  have cost : sparseNeeds ρ S.names.length step.cost step.consume =
      needs (added ρ S.names.length) step.remaining := sparseNeeds_eq ..
  simpa only [residualRen,cost,List.length_cons,len] using result

-- After all local observations, the owner can return the whole group,
-- including mutually shared children. No global incoming-edge test here.
theorem Region.release (r : Region h xs) (cover : Covers xs is ps u)
    (out : needs is u = false) (env : RepOn h g ps u)
    (valid : Research.Ownership.Valid m a f) (own : HoldsAll a (· ∈ xs))
    (ok : Regions.OK (graph h)) :
    Trace m a (retire m (· ∈ xs)) (returnAll a (· ∈ xs)) ∧
    Research.Ownership.Valid (retire m (· ∈ xs)) (returnAll a (· ∈ xs)) f ∧
    Regions.OK (Authority.erase (graph h) (fun p => p.slot ∈ xs)) ∧
    ∀ {s : Store}, (∀ j : Nat, j ∉ xs → s[j]? = h[j]?) → RepOn s g ps u := by
  have tr := dispose (m := m) r.unique own
  refine ⟨tr,(Research.Ownership.traceValid tr valid).1,(Authority.okIff ok).mpr r.closed,?_⟩
  intro s same
  apply env.move (live := fun p => ∀ z, p = some z → z ∉ xs) (preservesOutside r.closed same)
  intro i d j e mem
  have hit := needs_iff.mpr ⟨i,cover i d j e mem,d⟩
  simp [out] at hit

#print axioms covers_iff
#print axioms Covers.weaken
#print axioms Covers.ofCaller
#print axioms checkedExtension
#print axioms Covers.substitute
#print axioms captureOutside
#print axioms Region.push
#print axioms placeInside_iff
#print axioms placeOutside_iff
#print axioms placeInside_last
#print axioms outerType_sound
#print axioms outerType_count
#print axioms Direct.Rebased.preserves
#print axioms rebase_complete
#print axioms standaloneClosed
#print axioms bindConversion
#print axioms issuedOuter_iff
#print axioms extendChecked
#print axioms issuedRen_extends
#print axioms Region.issuedSave
#print axioms Region.issuedClosure
#print axioms Region.save
#print axioms Region.closure
#print axioms Region.release
end AutoRegion.Joint
