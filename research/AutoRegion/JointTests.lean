import JointShared

namespace AutoRegion.Joint.Tests
open UK2 OneContext Surface.Machine
open UK2.Expr YutaUsage Param
private abbrev many : Mode := .pass .reuse
private def B := fam "B" []
private def tag (k : String) (j : Nat) := intro k j []
private def bits : Param.Decl := ⟨"B",0,some [],[],[⟨[],[]⟩,⟨[],[]⟩]⟩
private def table : Option ((D : Fams) × Log D) :=
  match dataR Log.nil.tabled.table.1 bits [] with
  | .isTrue ok => some ⟨_,Log.nil.push bits [] ok⟩
  | .isFalse _ => none

private structure Checked (D : Fams) (is : List OneContext.Item) where
  known : Known D (scope is)

private def checked {D : Fams} (ok : Ready D.sig) : (is : List OneContext.Item) → Option (Checked D is)
  | [] => some ⟨.empty⟩
  | i::is => do
    let c ← checked ok is
    match itemR ok c.known i with
    | .isFalse _ => none
    | .isTrue h =>
      let g := c.known.add ok i h
      some ⟨show Known D ((scope is).add i) from cast (by rw [g.eq]) g.known⟩

private def billed {D : Fams} {S : Scope} (ok : Ready D.sig) (n : Known D S) (t a : Expr) :
    Option (Billed D S t) :=
  match termR ok n t a, sharedWalk ok n t with
  | .isTrue yes, .yes g =>
    match paid : (g.use true).run with
    | none => none
    | some cost => some ⟨g,cost,paid,by
        obtain ⟨u,r⟩ := yes.2.2
        have hit := ((g.use true).iff_run _).mpr r.admit
        simp only [paid,Option.map_some,Option.some.injEq] at hit
        exact ⟨a,hit.symm ▸ r⟩⟩
  | _, _ => none

private def bit : Code := .node "B" 0 []
private def capture : Code := .call (.fn (.fn (.slot 1))) bit
private def returning : Code := .call capture bit
private def shared : Code := .call (.fn (.pair true true (.slot 0) (.slot 0))) bit
private def recursive : Code := .elim [[],[true]]
  [bit,.fn (.fn (.slot 0))] (.node "N" 1 [.node "N" 1 [.node "N" 0 []]])

-- Count actual pushes and retained cells, not logical occurrences.
private def counts (c : Code) (g : List Ptr := []) (s : Store := #[]) : Option (Nat × Nat) := do
  let (_,all) ← ((eval 32 g c).run s).toOption
  let (_,out) ← (run 32 g c s).toOption
  return (all.size,out.size)

#guard counts (.split (.pair true true bit bit) (.slot 1)) == some (3,1)
#guard counts capture == some (3,3)
-- The returned pointer is 1. Temporary 0 is below it and is retained.
#guard counts returning == some (4,2)
#guard counts shared == some (3,3)
#guard counts recursive == some (8,8)
#guard counts (.call (.fn (.slot 1)) bit) [some 0] #[.node "B" 0 []] == some (3,1)
#guard counts (.call (.fn .absent) bit) == some (2,0)
#guard (run 0 [] bit #[]).toOption.isNone
#guard (run 8 [some 5] (.call (.slot 0) bit) #[]).toOption.isNone

private def aliases : Bool :=
  match run 32 [] shared #[] with
  | .ok (some i,h) => match h[i]? with
    | some (.pair _ _ (some x) (some y)) => x == y && x == 1
    | _ => false
  | _ => false
#guard aliases

-- Real checker, dynamic function obtained from a pair, then a call.
private def checkedCall : Option Code := do
  let ⟨D,log⟩ ← table
  let ok := log.tabled.table.1.ready
  let ctx ← checked ok []
  let lin := YutaUsage.Mode.pass .linear
  let id := Expr.lam .many lin B (.var 0)
  let fn := Expr.pi .many lin B B
  let get := Expr.split (.pack (.sigma many many fn fn) id id) fn (.var 1)
  let t := Expr.app get (tag "B" 1)
  let _ ← billed ok ctx.known t B
  (genAt (families D.sig) 32 .var [] t).toOption

private def agrees : Bool := Id.run do
  let some c := checkedCall | return false
  match evalAt 32 [] c,run 32 [] c #[] with
  | .ok (.node k j []),.ok (some p,h) =>
    match h[p]? with
    | some (.node k' j' []) => k == k' && j == j' && j == 1
    | _ => false
  | _,_ => false
#guard agrees

-- An older pair at 1 has two identical fields. A later closure at 2
-- captures the same child at 0. Replacing 1 must not disturb either.
open Research.Ownership (ticket active)
private abbrev lin : YutaUsage.Mode := .pass .linear
private def P : Scope := { names := [lin,many] }
private def ptrs : List Ptr := [some 1,some 2]
private def store : Store := #[.node "B" 0 [],.pair true true (some 0) (some 0),
  .fn [some 0] (.slot 1)]
private def mem : Research.Ownership.Heap := fun i => ⟨0,if i < 3 then some i else none⟩
private def frame : Research.Ownership.Rights := fun i => if i = 1 then none else active mem i
private def bill := UK3.plus (UK3.delta 0) (UK3.delta 1)
private def fresh : Box := .node "B" 1 []
private def next := UK3.push 1 (UK3.delta 1)
private def call : Code := .call (.fn (.slot 0)) (.call (.slot 2) (.slot 0))

#guard project none (plan 3 next) (some 1 :: ptrs) == [some 1,none,some 2]
#guard (match continueAt 0 fresh (plan 3 next) ptrs store 12 call with
  | .ok (some 0,h) => h.size == 3 && match h[1]?,h[2]? with
    | some (Box.node "B" 1 []),some (Box.fn [some 0] _) => true
    | _,_ => false
  | _ => false)
#guard (match continueAt 0 fresh (plan 3 next) ptrs store 12 (.fn call) with
  | .ok (some 3,h) => match h[3]? with
    | some (Box.fn [some 1,none,some 2] _) => true
    | _ => false
  | _ => false)

private theorem only {i : Nat} (e : P.names[i]? = some lin) : i = 0 := by
  cases i with
  | zero => rfl
  | succ i => cases i <;> contradiction

private theorem boxed {p n} (e : graph store p = some n) :
    p.slot < 3 ∧ ∀ q ∈ n.edges, q = ref 0 := by
  unfold graph at e
  split at e <;> try contradiction
  obtain ⟨b,read,rfl⟩ := Option.map_eq_some_iff.mp e
  have lt : p.slot < 3 := (Array.getElem?_eq_some_iff.mp read).choose
  refine ⟨lt,?_⟩
  have cases' : p.slot = 0 ∨ p.slot = 1 ∨ p.slot = 2 := by omega
  rcases cases' with eq | eq | eq <;> rw [eq] at read <;>
    simp [store] at read <;> subst b <;> simp [payload,Box.children,ref]

private theorem layoutOK : Layout P ptrs bill store mem (ticket 1 0) frame := by
  constructor
  · intro i
    by_cases e : i = 1
    · subst i; exact .inr ⟨rfl,rfl⟩
    · exact .inl ⟨by simp [ticket,Research.Ownership.put,e,Research.Ownership.noneHeld],
        by simp [frame,e]⟩
  · intro x
    constructor
    · rintro ⟨k,e⟩
      by_cases eq : x = 1
      · subst x; exact ⟨0,ref 1,rfl,by unfold IssuedMemory.used bill; decide,rfl,rfl⟩
      · simp [ticket,Research.Ownership.put,Research.Ownership.noneHeld,eq] at e
    · rintro ⟨i,p,l,_,e,rfl⟩
      obtain rfl := only l
      change some (ref 1) = some p at e
      cases e; exact ⟨0,rfl⟩
  · intro p n e q edge
    obtain rfl := (boxed e).2 q edge
    exact ⟨Nat.zero_le _,⟨_,rfl⟩⟩
  · intro p n e
    have lt := (boxed e).1
    unfold graph at e
    split at e <;> try contradiction
    obtain ⟨b,_,rfl⟩ := Option.map_eq_some_iff.mp e
    simp [mem,payload,lt]
  · intro i p _ e
    rcases i with _|_|i
    · cases e; exact ⟨_,rfl⟩
    · cases e; exact ⟨_,rfl⟩
    · contradiction
  · intro i p l _ e j q _ eq same
    obtain rfl := only l
    cases e
    rcases j with _|_|j
    · rfl
    · cases eq; contradiction
    · contradiction
  · rintro p n e q edge ⟨i,b,l,_,load,same⟩
    obtain rfl := only l
    obtain rfl := (boxed e).2 q edge
    cases load; contradiction

private def b0 := Value.node "B" 0 []
private def b1 := Value.node "B" 1 []
private def vals : List Value := [.pair true true b0 b0,.fn [b0] (.slot 1)]

private theorem initialRep : Many store vals ptrs := by
  have first : Rep store b0 (some 0) := .node rfl .nil
  exact .cons (.pair rfl first first)
    (.cons (.fn rfl (.cons first .nil)) .nil)

-- No shrinking: return the middle pair while the closure at 2 still
-- observes the shared child at 0. Overwriting just the returned slot is safe.
theorem middle : Released P ptrs (UK3.delta 1) store mem (ticket 1 0) frame [1] := by
  apply releaseSplit (v := UK3.delta 0) layoutOK rfl
  intro i l
  obtain rfl := only l
  exact lastOfOnce (by unfold bill; decide)

example : RepOn (replace store 1 fresh) vals ptrs (UK3.delta 1) :=
  middle.keep (initialRep.onUses _) fun j ne =>
    replace_other store 1 fresh j (by simpa using ne)

-- Extending the same return to the consumed pair's shared field is unsound.
example : ¬ Authority.Closed (graph store) (fun p => p.slot ∈ [1,0]) := by
  intro closed
  exact closed (ref 2) (payload 2 (.fn [some 0] (.slot 1))) rfl
    (by simp) (ref 0) (by simp [payload,Box.children]) (by simp)

-- Same logical values and root addresses, but the closure captures a
-- separate copy. Closure of {1,0} now holds. This does not grant a ticket.
private def separateCopy : Store :=
  #[.node "B" 0 [],.pair true true (some 0) (some 0),.fn [some 3] (.slot 1),.node "B" 0 []]

theorem sameInputs : Many store vals ptrs ∧ Many separateCopy vals ptrs ∧
    Authority.Closed (graph separateCopy) (fun p => p.slot ∈ [1,0]) := by
  have first : Rep separateCopy b0 (some 0) := .node rfl .nil
  have other : Rep separateCopy b0 (some 3) := .node rfl .nil
  refine ⟨initialRep,.cons (.pair rfl first first) (.cons (.fn rfl (.cons other .nil)) .nil),?_⟩
  intro p n load keep
  unfold graph at load
  split at load <;> try contradiction
  obtain ⟨b,read,rfl⟩ := Option.map_eq_some_iff.mp load
  have lt : p.slot < 4 := (Array.getElem?_eq_some_iff.mp read).choose
  simp at keep
  have cases' : p.slot = 2 ∨ p.slot = 3 := by omega
  rcases cases' with eq | eq <;> rw [eq] at read <;>
    simp [separateCopy] at read <;> subst b <;> simp [payload,Box.children,ref]

#print axioms sameInputs

-- Out of order, non-contiguous, one shared input, one unboxed operand.
#guard gather (indices { names := [lin,many,lin,lin] }
  (UK3.plus (UK3.delta 0) (UK3.plus (UK3.delta 1) (UK3.plus (UK3.delta 2) (UK3.delta 3)))))
  [some 4,some 2,none,some 0] == [4,0]

#print axioms middle

-- Physical proof through the actual code, including reclamation of the
-- temporary closure allocated by the outer call.
theorem reuseThenRun :
    Research.Ownership.Trace mem (ticket 1 0) (renewed mem 1) (renew mem (ticket 1 0) 1) ∧
    Result (replace store 1 fresh) (renewed mem 1) (renew mem (ticket 1 0) 1) frame b0
      ((eval 12 (project none (plan 3 next) (some 1 :: ptrs)) call).run (replace store 1 fresh))
      (continueAt 0 fresh (plan 3 next) ptrs store 12 call) := by
  have one : OneContext.Last bill 0 := lastOfOnce (by unfold bill; decide)
  have new : Shell store b1 fresh := .node .nil
  obtain ⟨tr,_,valid,back,rest⟩ := recycle (i := 0) (z := 1) (d := 1)
    (initialRep.onUses bill) layoutOK (by intro i; rfl) rfl (v := UK3.delta 0) (w := UK3.delta 1)
    rfl one (by unfold used; decide) rfl new (by simp [payload,fresh,Box.children])
  refine ⟨tr,realize (c := call) (n := 12) (rest.project 3) (new.closed (layoutClosed layoutOK) 1) back valid ?_⟩
  rfl

-- A captured pointer to the proposed victim violates Fits.fields even
-- if no other top-level slot names it.
example : ¬ Layout P ptrs bill (store.setIfInBounds 2 (.fn [some 1] (.slot 1)))
    mem (ticket 1 0) frame := by
  intro bad
  exact bad.fields (ref 2) ⟨2,[ref 1]⟩ rfl (ref 1) (by simp)
    ⟨0,ref 1,rfl,by unfold IssuedMemory.used bill; decide,rfl,rfl⟩

#print axioms reuseThenRun

-- Reuse slot 1 for a pair whose two fields both point FORWARD to the
-- closure at 2. A temporary closure at 3 is dropped on returning 1.
private def forward : Box := .pair true true (some 2) (some 2)
private def captured := Value.fn [b0] (.slot 1)
private def forwardValue := Value.pair true true captured captured
private def identityCall := Code.call (.fn (.slot 0)) (.slot 0)

example : RepOn (replace store 1 forward) (forwardValue::vals) (some 1::ptrs) next := by
  have fn : Rep store captured (some 2) := initialRep.slot 1
  have new : Shell store forwardValue forward := .pair fn fn
  obtain ⟨_,_,_,rep,_⟩ := middle.refill (S := { names := lin :: P.names }) (d := 1)
    (z := 1) (by simp) (initialRep.onUses _) new rfl (by decide) (by
      intro q e
      simp [payload,forward,Box.children] at e
      subst q; exact ⟨by simp,rfl⟩)
  exact rep

theorem forwardRun :
    Research.Ownership.Trace mem (ticket 1 0) (renewed mem 1) (renew mem (ticket 1 0) 1) ∧
    Result (replace store 1 forward) (renewed mem 1) (renew mem (ticket 1 0) 1) frame forwardValue
      ((eval 12 (project none (plan 3 next) (some 1 :: ptrs)) identityCall).run (replace store 1 forward))
      (continueAt 0 forward (plan 3 next) ptrs store 12 identityCall) := by
  have one : Last bill 0 := lastOfOnce (by unfold bill; decide)
  have fn : Rep store captured (some 2) := initialRep.slot 1
  have new : Shell store forwardValue forward := .pair fn fn
  obtain ⟨tr,_,valid,back,rest⟩ := recycle (i := 0) (z := 1) (d := 1)
    (initialRep.onUses bill) layoutOK (by intro i; rfl) rfl (v := UK3.delta 0) (w := UK3.delta 1)
    rfl one (by unfold used; decide) rfl new (by
      intro q e
      simp [payload,forward,Box.children] at e
      subst q; rfl)
  refine ⟨tr,realize (c := identityCall) (n := 12) (rest.project 3)
    (new.closed (layoutClosed layoutOK) 1) back valid ?_⟩
  rfl

-- Read through the surviving pair to the closure and then its capture.
private def forwardCheck : Bool := Id.run do
  let .ok (some 1,h) := continueAt 0 forward (plan 3 next) ptrs store 12 identityCall | return false
  let .ok (some 0,_) := run 12 [some 1] (.split (.slot 0) (.call (.slot 1) .absent)) h | return false
  return h.size == 3
#guard forwardCheck

-- A cut at 2 would keep the root but lose both children.
example : ¬ Rep ((replace store 1 forward).shrink 2) forwardValue (some 1) := by
  intro r
  cases r with
  | pair e x _ =>
    change some forward = _ at e
    cases e
    have impossible : 3 ≤ 2 := x.bound
    contradiction

#print axioms forwardRun
-- Swap the first and last physical cells, including all stored pointers.
-- Logical argument order and the represented values remain unchanged.
private def reversed : Store :=
  #[.fn [some 2] (.slot 1),.pair true true (some 2) (some 2),.node "B" 0 []]

theorem reverseLayout : Many reversed vals [some 1,some 0] := by
  have change : Relocates (fun j => 2-j) store reversed (fun _ => True) := by
    intro j b load _
    refine ⟨?_,fun _ _ => trivial⟩
    have lt : j < 3 := (Array.getElem?_eq_some_iff.mp load).choose
    have cases' : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases cases' with rfl|rfl|rfl <;> simp [store] at load <;> subst b <;> rfl
  exact initialRep.rename (σ := fun j => 2-j) (live := fun _ => True) change (fun _ _ => trivial)

-- A reusable closure in the consumed slot 1 captures the closure at 2.
-- Its edge permission follows from Capture and the original usage sum.
private def fnBox : Box := .fn [none,some 2] (.slot 2)
-- Build from the empty context. A local constant is read twice into
-- the pair. Its destination follows from the two argument costs alone.
open UK3 in
theorem sharedPair :
    Region #[.node "B" 0 [],.pair true true (some 0) (some 0)] [1,0] := by
  let twice := plus (delta 0) (delta 0)
  have env : RepOn #[] [] [] zero := fun _ _ => .absent
  have seed : Shell #[] b0 (.node "B" 0 []) := .node .nil
  have base : Closed #[] := by intro i b e; simp at e
  obtain ⟨ok,r,c,e⟩ := Region.empty.save (ρ := .same) (d := 1+1)
    Covers.empty env base seed (v := zero) (w := zero) (plusZero _).symm
    (by simp [FromSlots,Box.children]) true
  have split : UK3.push (1+1) zero = plus twice zero := by
    rw [plusZero]
    funext j
    cases j with
    | zero => rfl
    | succ j => simp [UK3.push,twice,plus,delta,zero,YutaUsage.Rig.za]
  have child : Rep (#[.node "B" 0 []] : Store) b0 (some 0) := .node rfl .nil
  have field : ∀ j, some 0 = some j → ∃ i, used (delta 0) i ∧
      ([some 0] : List Ptr)[i]?.getD none = some j := by
    rintro j eq
    cases eq
    exact ⟨0,by unfold used; decide,rfl⟩
  have pair : Shell (#[.node "B" 0 []] : Store) (.pair true true b0 b0)
      (.pair true true (some 0) (some 0)) := .pair child child
  exact (r.save (d := 1) c e ok pair split (FromSlots.pair field field) false).2.1

#print axioms sharedPair

private theorem sharedClosure :
    Closed (replace store 1 fnBox) ∧ Region (replace store 1 fnBox) [1,2] ∧
    Rep (replace store 1 fnBox) (.fn [.absent,captured] (.slot 2)) (some 1) := by
  have base : Region store [2] := by
    refine ⟨by simp,?_⟩
    intro p n load _ q edge
    obtain rfl := (boxed load).2 q edge
    simp
  -- The caller has the pair. Weakening inserts a new slot underneath it.
  let old : Store := #[.node "B" 0 [],.pair true true (some 0) (some 0)]
  have first : Rep old b0 (some 0) := .node rfl .nil
  have caller : Many old [.pair true true b0 b0] [some 1] := .cons (.pair rfl first first) .nil
  have cover : Covers [2] (added Ren.fresh.up ptrs.length) ptrs bill := by
    apply Covers.ofCaller (caller.onUses (UK3.delta 0))
    · intro j mem
      simp at mem
      subst j; rfl
    · rintro (_|i) read
      · exact ⟨by unfold used; decide,rfl⟩
      · simp [used,bill,Ren.up,Ren.fresh,UK3.plus,UK3.delta,YutaUsage.Rig.za] at read
        exact (read rfl).elim
  have cap : UK3.Capture P.frame (UK3.delta 1) := by
    intro j b e
    rcases j with _|_|j
    · right; rfl
    · cases e; left; rfl
    · contradiction
  have one : Last bill 0 := lastOfOnce (by unfold bill; decide)
  obtain ⟨_,ok,region,_,rest⟩ := base.closure (i := 0) (z := 1) (d := 1)
    (body := .slot 2) cover (initialRep.onUses bill) layoutOK (by intro i; rfl)
    (S := P) (fun _ => id) (v := UK3.delta 0) rfl cap rfl one (by unfold used; decide) rfl
  exact ⟨ok,region,rest 0 (by change YutaUsage.Q.once ≠ .none; decide)⟩

theorem forwardCapture :
    Rep (replace store 1 fnBox) (.fn [.absent,captured] (.slot 2)) (some 1) :=
  sharedClosure.2.2

-- Capture accepts the shared slot, so keeping the new closure outside
-- the region would invalidate precisely the new incoming edge.
example : ¬ Region (replace store 1 fnBox) [2] := by
  intro bad
  exact bad.closed (ref 1) (payload 1 fnBox) rfl (by simp) (ref 2)
    (by simp [payload,fnBox,Box.children]) (by simp)

-- At the end of both observations the owner holds the whole group.
-- Change both cells arbitrarily. The retained input at 0 still reads B.
theorem sharedReturn :
    let after := renewed mem 1
    Research.Ownership.Trace after (active after)
      (Authority.Ledger.retire after (· ∈ [1,2])) (Authority.Ledger.returnAll (active after) (· ∈ [1,2])) ∧
    ∀ s : Store, (∀ j : Nat, j ∉ [1,2] → s[j]? = (replace store 1 fnBox)[j]?) →
      Rep s b0 (some 0) := by
  intro after
  obtain ⟨ok,region,_⟩ := sharedClosure
  let ρ := Ren.fresh.then .fresh
  let roots : List Ptr := [some 1,some 2,some 0]
  have caller : Many #[.node "B" 0 []] [b0] [some 0] := .cons (.node rfl .nil) .nil
  have cover : Covers [1,2] (added ρ roots.length) roots (ρ.pull (UK3.delta 0)) := by
    apply Covers.ofCaller (caller.onUses (UK3.delta 0))
    · intro j mem
      simp at mem
      rcases mem with rfl|rfl <;> rfl
    · intro i d
      unfold used at d
      rw [ρ.pullAt (ρ.hit i)] at d
      exact ⟨d,rfl⟩
  have env : RepOn (replace store 1 fnBox) [.absent,.absent,b0] roots (ρ.pull (UK3.delta 0)) := by
    rintro (_|_|_|i) read
    · exact (read rfl).elim
    · exact (read rfl).elim
    · exact .node rfl .nil
    · exact .absent
  have valid : Research.Ownership.Valid after (active after) Research.Ownership.noneHeld :=
    fun _ => .inr ⟨rfl,rfl⟩
  have own : Authority.Ledger.HoldsAll (active after) (· ∈ [1,2]) := by
    intro i mem
    simp at mem
    rcases mem with rfl|rfl <;> exact ⟨_,rfl⟩
  obtain ⟨tr,_,_,keep⟩ := region.release cover (needs_pull ..) env valid own ok.graphOK
  exact ⟨tr,fun _ same => keep same 2 (by unfold used ρ; decide)⟩

-- The same weakening, usage and logical value permit two layouts.
-- When the caller already aliases the region, weakening alone cannot help.
open UK3 in
example :
    let u := Ren.fresh.pull (delta 0)
    let is := added Ren.fresh 2
    let heap : Store := #[.node "B" 0 [],.node "B" 0 []]
    Many heap [b0,b0] [some 1,some 0] ∧ Many heap [b0,b0] [some 1,some 1] ∧
    Covers [1] is [some 1,some 0] u ∧ ¬ Covers [1] is [some 1,some 1] u := by
  intro u is heap
  have a : Rep heap b0 (some 0) := .node rfl .nil
  have b : Rep heap b0 (some 1) := .node rfl .nil
  refine ⟨.cons b (.cons a .nil),.cons b (.cons b .nil),?_,?_⟩
  · rintro (_|_|i) d j eq mem
    · exact (d rfl).elim
    · cases eq; contradiction
    · simp at eq
  · intro bad
    have hit := bad 1 (by unfold used u; decide) 1 rfl (by simp)
    exact (by decide : 1 ∉ added Ren.fresh 2) hit

#print axioms sharedReturn
#print axioms reverseLayout
#print axioms forwardCapture

-- The new binding is linear and used once in both continuations.
-- A direct application consumes the shell, returning it transfers it.
private def weakening (useLocal callNow : Bool) : Option (Option Nat × Option Nat) := do
  let ⟨_,log⟩ ← table
  let ok := log.tabled.table.1.ready
  let ctx ← checked ok [⟨many,B,none⟩]
  let ty := Expr.pi .many many B B
  let fn := Expr.lam .many many B (.var (if useLocal then 1 else 0))
  let made ← billed ok ctx.known fn ty
  let bound := ctx.known.bind ok ⟨lin,made.ty⟩ made.formed
  let term := if callNow then Expr.app (.var 0) (tag "B" 0) else .var 0
  let cont ← billed ok bound term (if callNow then B else ty)
  guard ((cont.cost.den 0).get 1 == .once)
  let ρ := issuedRen ok ctx.known .nil Ren.fresh.sub Ren.fresh made cont
  return (ρ.back 0,ρ.back 1)

#guard weakening false false == some (some 0,none)
#guard weakening false true == some (none,none)
#guard weakening true false == some (none,none)

-- The identity has no runtime capture. Its domain and codomain use A.
-- Moving past A fails. Moving past an unrelated later binder succeeds.
private def typeOnly (retain : Bool) : Option (Bool × Bool) := do
  let ⟨_,log⟩ ← table
  let ok := log.tabled.table.1.ready
  let outer : List OneContext.Item := [⟨.index,.univ 0,none⟩]
  let ctx ← checked ok (⟨many,B,none⟩ :: outer)
  let fn := Expr.lam .once lin (.var 1) (.var 0)
  let ty := Expr.pi .once lin (.var 1) (.var 2)
  let made ← billed ok ctx.known fn ty
  let bound := ctx.known.bind ok ⟨lin,made.ty⟩ made.formed
  let cont ← billed ok bound (.var 0) (UK2.lift 1 made.ty)
  let ρ := if retain then Ren.fresh else Ren.fresh.then .fresh
  let caller ← checked ok (if retain then outer else [])
  let ren := issuedRen ok ctx.known caller.known.formed ρ.sub ρ made cont
  return (placeInside ρ made cont,(ren.back 0).isNone)

#guard typeOnly false == some (false,true)
#guard typeOnly true == some (false,false)

-- A definition extends the names but not the dependent context. The
-- identity over a local abbreviation for B can be exported as B → B.
private def aliasType : Option Bool := do
  let ⟨_,log⟩ ← table
  let ok := log.tabled.table.1.ready
  let ctx ← checked ok [⟨.index,.univ 0,some B⟩]
  let made ← billed ok ctx.known (.lam .once lin (.var 0) (.var 0))
    (.pi .once lin (.var 0) (.var 1))
  let bound := ctx.known.bind ok ⟨lin,made.ty⟩ made.formed
  let cont ← billed ok bound (.var 0) (UK2.lift 1 made.ty)
  return (issuedOuter ok ctx.known .nil Expr.var Ren.fresh made cont).map Subtype.val == some (.pi .once lin B B)

#guard aliasType == some true

-- The type of x mentions A. Retaining x alone also retains A.
private def dependent : Ctx := [.index (.var 0),.index (.univ 0)]
#guard Param.dependencies dependent (UK3.footprint (.var 0)) == [0,1]
#guard (outerType [.index (.univ 0)] dependent Expr.var (.var 0)).isNone
#guard outerType dependent dependent Expr.var (.var 0) == some (.var 0)
-- Even identical binder types cannot justify swapping occurrences.
#guard (outerType [.index (.univ 0),.index (.univ 0)] [.index (.univ 0),.index (.univ 0)]
  (fun i => .var (1-i)) (.var 0)).isNone

-- The ordered cut rejects the swap. Restoring the proposed type in
-- the original context distinguishes two variables of identical type.
private def converted : Option (Option Expr × Option Expr) := do
  let ⟨D,log⟩ ← table
  let ok := log.tabled.table.1.ready
  let items : List OneContext.Item := [⟨.index,.univ 0,none⟩,⟨.index,.univ 0,none⟩]
  let ctx ← checked ok items
  let wf := ctx.known.formed
  let swap := fun i => Expr.var (1-i)
  have va : Param.Types D.sig (scope items).ctx (.var 0) (.univ 0) := by
    simpa only [Binder.index,← UK3.runShift,UK3.runUniv] using
      (Param.Types.var (d := D.sig) (g := (scope items).ctx) (b := .index (.univ 0)) (i := 0) rfl)
  let red := Expr.app (.lam .many .index (.univ 0) (.univ 0)) (.var 0)
  have beta : Param.TypeOf D.sig (scope items).ctx red := by
    have arg : Param.Types D.sig (scope items).ctx (.var 0) (subst [] (.univ 0)) := by
      rwa [← UK3.runPlug,UK3.runUniv]
    have app := Param.Types.app (k := .many) (b := .index) (a := .univ 0) (e := .univ 1)
      (f := .lam .many .index (.univ 0) (.univ 0)) (.lam .univ .univ) (.refl _)
      (.cons (b := .index (.univ 0)) (x := .var 0) arg .nil)
    rw [← UK3.runPlug,UK3.runUniv] at app
    exact ⟨1,app⟩
  guard (outerType [] (scope items).ctx Expr.var red).isNone
  return ((projectType ok wf wf swap (.var 0) ⟨0,va⟩).map Subtype.val,
    (projectType ok wf .nil Expr.var red beta).map Subtype.val)

#guard converted == some (some (.var 1),some (.univ 0))

-- Derive both choices from the actual checker. Linear and borrowed
-- physical inputs have the same logical usage and different permissions.
private def boundary (borrow : Bool) : Option (Option Nat × List (Option Nat) × List Nat × Bool × Bool) := do
  let ⟨_,log⟩ ← table
  let ok := log.tabled.table.1.ready
  let ty := Expr.pi .many many B B
  let items : List OneContext.Item := [⟨lin,.sigma many many B B,none⟩,⟨many,ty,none⟩]
  let ctx ← checked ok items
  let t := Expr.split (.var 0) ty (.var 3)
  let r ← billed ok ctx.known t ty
  let physical := if borrow then ({ names := [many,many] } : Scope) else scope items
  return (physical.consume t,plan 3 (UK3.push 1 r.remaining),gather (indices physical r.cost.den) ptrs,
    ((residualRen Ren.fresh r).back 0).isNone,
    ((residualRen Ren.fresh.up r).back 0).isNone)

#guard boundary false == some (some 0,[some 0,none,some 2],[1],false,true)
#guard boundary true == some (none,[some 0,none,some 2],[],false,true)
end AutoRegion.Joint.Tests
