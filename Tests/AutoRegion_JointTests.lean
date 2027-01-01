import Yuta.Ownership_AutoRegion_StaticRelease
import Yuta.Ownership_AutoRegion_ClosureReuse
import Yuta.Ownership_AutoRegion_JointShared
import Yuta.Ownership_AutoRegion_JointBranch
import Yuta.Surface_Direct
import Tests.Witnesses

namespace AutoRegion.Joint.Tests
open Yuta.Term Yuta.Admission Surface.Machine
open _root_.Tests.ContextExchange _root_.Tests.Witnesses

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

-- Arbitrary open test inputs lack the proof required by Entry.runAt.
-- Use its bounded reference for these examples (see linkOutput_ok and advance).
private def observeCall {D : Fams} {S : Scope} {t : Expr} (P : Scope) (q : Issued D S t) :=
  runIssued P q (S.names.map (·.live))

-- A second body applies a captured function in the presence of its own lambda.
private def linkedCapture : Option (Nat × Nat) := do
  let ⟨_,log⟩ ← table
  let ok := (founds log).2.ready
  let ty := Expr.pi .many many B B
  let x ← checked ok [⟨many,B,none⟩]
  let f ← checked ok [⟨many,ty,none⟩]
  let maker ← Direct.checked ok x.known (.lam .many many B (.var 1)) ty
  let user ← Direct.checked ok f.known
    (.app (.lam .once many B (.app (.var 1) (.var 0))) (tag "B" 0)) B
  let (p,s) ← (observeCall {} maker [some 0] 20 #[.node "B" 1 []]).toOption
  let (some i,out) ← (observeCall {} user [p] 20 s).toOption | none
  let .node "B" 1 [] ← out[i]? | none
  return (i,out.size)

#guard linkedCapture == some (0,2)

-- Use the surface checker and its physical projection, with the input
-- between its two children. Keep the original pair observable on loan.
private def checkedSwap (mode : YutaUsage.Grant) (loan : Bool) (fuel : Nat := 8) :
    Option (Option Nat × Nat × Nat × Ptr × Ptr × Ptr × Ptr) := do
  let d ← (default : Surface.Kernel).push
    (.data "Bit" true false ⟨[],[⟨[],[]⟩,⟨[],[]⟩]⟩ none)
  let once := YutaUsage.Grant.linear
  let ty := Expr.fam "Bit" []
  let pair := Expr.sigma once once ty ty
  let k ← d.push (.const "p" ⟨mode,pair⟩ none)
  let t := Expr.split (.global "p") pair (.pack pair (.var 0) (.var 1))
  let c ← k.compileCall t pair
  -- The logical operand is fixed even when a caller withholds the grant.
  guard (Release.operand c.issued == c.issued.consume)
  let active := c.issued.consume.isSome
  let effect := fun (i : Nat) => active && i == 0
  guard (Release.select c.issued (fun i b => effect i && b) == some c.issued.consume.toList)
  guard (Release.select c.issued (fun i b => effect i && !b) == some [])
  guard (Release.select c.issued (fun i _ => effect i) == if active then none else some [])
  let grants := if loan then ({} : Scope) else k.module.scope
  let h : Store := #[.node "Bit" 0 [],.pair true true (some 0) (some 2),.node "Bit" 1 []]
  -- Move the same checked term across a new slot. The grant follows
  -- the destination context, including when the input is borrowed.
  let shifted := ({names := many :: grants.names} : Scope)
  let grant := ((subject c.body).map Ren.fresh.to).filter fun i => shifted.names[i]? == some (.linear)
  let compare := execute grant (Code.rename .fresh c.program)
    (plan 2 (Ren.fresh.pull c.issued.cost.den)) [none,some 1] fuel h
  let (some z,s) ← (observeCall grants c.issued [some 1] fuel h).toOption | none
  let (some alt,other) ← compare.toOption | none
  guard (z == alt && s.size == other.size)
  let .pair true true x y ← s[z]? | none
  let .pair true true u v ← s[1]? | none
  return (c.issued.consume,z,s.size,x,y,u,v)

#guard checkedSwap (.linear) false 3 == some (some 0,1,3,some 2,some 0,some 2,some 0)
#guard checkedSwap (.linear) true == some (some 0,3,4,some 2,some 0,some 0,some 2)
#guard checkedSwap (.reuse) false == some (none,3,4,some 2,some 0,some 0,some 2)
#guard (checkedSwap (.linear) false 2).isNone
#guard (swapAt 0 [some 5] #[]).toOption.isNone
#guard (match swapAt 0 [some 0] #[.pair true true (some 1) (some 1),.node "B" 0 []] with
  | .ok (some 0,h) => h.size == 2 && match h[0]? with
    | some (Box.pair true true (some 1) (some 1)) => true
    | _ => false
  | _ => false)

private def aliases : Bool :=
  match run 32 [] shared #[] with
  | .ok (some i,h) => match h[i]? with
    | some (.pair _ _ (some x) (some y)) => x == y && x == 1
    | _ => false
  | _ => false
#guard aliases

-- An older pair at 1 has two identical fields. A later closure at 2
-- captures the same child at 0. Replacing 1 must not disturb either.
open Research.Ownership (ticket active)
private def P : Scope := { names := [lin,many] }
private def ptrs : List Ptr := [some 1,some 2]
private def store : Store := #[.node "B" 0 [],.pair true true (some 0) (some 0),
  .fn [some 0] (.slot 1)]
private def mem : Research.Ownership.Heap := fun i => ⟨0,if i < 3 then some i else none⟩
private def frame : Research.Ownership.Rights := fun i => if i = 1 then none else active mem i
private def bill := Yuta.Metatheory.plus (Yuta.Metatheory.delta 0) (Yuta.Metatheory.delta 1)
private def fresh : Box := .node "B" 1 []
private def next := Yuta.Metatheory.push 1 (Yuta.Metatheory.delta 1)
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
  unfold graph Cells.graph at e
  split at e <;> try contradiction
  obtain ⟨b,read,rfl⟩ := Option.map_eq_some_iff.mp e
  have lt : p.slot < 3 := (Array.getElem?_eq_some_iff.mp read).choose
  refine ⟨lt,?_⟩
  have cases' : p.slot = 0 ∨ p.slot = 1 ∨ p.slot = 2 := by omega
  rcases cases' with eq | eq | eq <;> rw [eq] at read <;>
    simp [store] at read <;> subst b <;> simp [Cells.payload,BoxOf.children,ref]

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
      · subst x; exact ⟨0,ref 1,rfl,by unfold used bill; decide,rfl,rfl⟩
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
    unfold Cells.graph at e
    split at e <;> try contradiction
    obtain ⟨b,_,rfl⟩ := Option.map_eq_some_iff.mp e
    simp [mem,Cells.payload,lt]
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
    (.cons (.fn rfl trivial (.cons first .nil)) .nil)

-- A checked visible application with a reusable input. Compare a
-- linear identity with a body that stores the input twice. The masks
-- are the known singleton demands on the two sides of this example.
private def checkedArgument (twice : Bool) : Option (YutaUsage.Grant × Ptr × Ptr × Nat × Nat) := do
  let ⟨_,log⟩ ← table
  let ok := (founds log).2.ready
  let items : List Item := [⟨many,B,none⟩]
  let ctx ← checked ok items
  let mode := if twice then many else lin
  let ty := if twice then Expr.sigma many many B B else B
  let body := if twice then Expr.pack ty (.var 0) (.var 0) else Expr.var 0
  let term := Expr.app (.lam .once mode B body) (.var 0)
  let q ← Direct.checked ok ctx.known term ty
  let .call (.fn code) arg := q.output.code [true] | none
  let h : Store := #[.node "B" 0 []]
  let (_,whole) ← (runIssued (scope items) q [true] [some 0] 12 h).toOption
  let (p,s) ← (execute none arg [some 0] [some 0] 12 h).toOption
  let nextMode := IssuedMemory.inheritMode (scope items) mode (.slot 0)
  let next := (scope items).bind ⟨nextMode,B⟩
  let (some z,out) ← (execute (next.consume body) code [some 0,none] [p,some 0] 12 s).toOption | none
  match ← out[z]? with
  | .node "B" 0 [] => return (nextMode,some z,none,out.size,whole.size)
  | .pair true true x y => return (nextMode,x,y,out.size,whole.size)
  | _ => none

#guard checkedArgument false == some (many,some 0,none,1,1)
#guard checkedArgument true == some (many,some 0,some 0,2,3)

-- Reading the reusable closure at 2 leaves the exclusive pair at 1
-- for the continuation. Its new logical name is linear, but no ticket
-- for the closure has been invented.
theorem readWithCaller (D : Fams) :
    Returned (P.bind ⟨many,B⟩) ptrs vals (Yuta.Metatheory.delta 0) store mem (ticket 1 0) frame 1
      (.fn [b0] (.slot 1))
      (execute (P.consume (.var 1)) (.slot 1) (plan 2 (Yuta.Metatheory.delta 1)) ptrs 1 store) := by
  have ad : Admit D P true (.var 1) (Yuta.Metatheory.delta 1) := .useVar (by change 1 < P.names.length; decide)
  have first : Layout P ptrs (Yuta.Metatheory.plus (Yuta.Metatheory.delta 1) (Yuta.Metatheory.delta 0)) store mem (ticket 1 0) frame :=
    by rw [Yuta.Metatheory.plusComm]; exact layoutOK
  refine layoutStep (P := P) (mode := lin) (c := .slot 1) (n := 1)
    ad (live := [true,true]) (by exact Generates.slot (o := Emission.instructions) (i := 1) (l := [true,true])) (fun _ e => e) ?_ (initialRep.onUses _) first (fun _ => rfl) (by decide) B ?_
  · intro i l
    obtain rfl := only l
    exact lastOfOnce (by decide)
  · rfl

-- The checker and both cached calls supply all code and masks. After a
-- nested identity or a captured return, use the inherited grant to swap
-- the pair. Without a grant the caller must preserve the original box.
private def returnedSwap (mode : YutaUsage.Grant) (loan capture : Bool) :
    Option (Root × Nat × Nat × Nat × Ptr × Ptr) := do
  let d ← (default : Surface.Kernel).push
    (.data "Bit" true false ⟨[],[⟨[],[]⟩,⟨[],[]⟩]⟩ none)
  let bit := Expr.fam "Bit" []
  let pair := Expr.sigma lin lin bit bit
  let k ← d.push (.const "p" ⟨mode,pair⟩ none)
  let ident := Expr.lam .once lin pair (.var 0)
  let t := if capture then Expr.app (.lam .once many bit (.global "p")) (.intro "Bit" 0 [])
    else Expr.app ident (.app ident (.global "p"))
  let call ← k.compileCall t pair
  let physical := if loan then ({ names := [many] } : Scope) else k.module.scope
  let h : Store := #[.node "Bit" 0 [],.pair true true (some 0) (some 2),.node "Bit" 1 []]
  let producer := Closure.IssuedRun.link physical call.issued
  let next := producer.bind physical ⟨lin,pair⟩
  let outMode ← next.names.head?
  let d' ← d.push (.const "result" ⟨lin,pair⟩ none)
  let use ← d'.compileCall (.split (.global "result") pair (.pack pair (.var 0) (.var 1))) pair
  let (some p,s) ← (observeCall physical call.issued [some 1] 12 h).toOption | none
  let (some q,out) ← (observeCall {names := [outMode]} use.issued [some p] 12 s).toOption | none
  let .pair true true x y ← out[1]? | none
  return (call.issued.output.root,p,q,out.size,x,y)

#guard returnedSwap lin false false == some (.slot 0,1,1,3,some 2,some 0)
#guard returnedSwap lin false true == some (.slot 0,1,1,3,some 2,some 0)
#guard returnedSwap lin true false == some (.slot 0,1,3,4,some 0,some 2)
#guard returnedSwap many false false == some (.slot 0,1,3,4,some 0,some 2)
#guard returnedSwap many false true == some (.slot 0,1,3,4,some 0,some 2)

-- A reusable argument can be stored twice inside a fresh pair. The
-- outer box is still eligible for transfer. A reusable receiver declines.
private def returnsPair (receiver : YutaUsage.Grant) :
    Option (Root × YutaUsage.Grant × Ptr × Ptr) := do
  let ⟨_,log⟩ ← table
  let ok := (founds log).2.ready
  let items : List Item := [⟨many,B,none⟩]
  let ctx ← checked ok items
  let ty := Expr.sigma many many B B
  let body := Expr.pack ty (.var 0) (.var 0)
  let t := Expr.app (.lam .once many B body) (.var 0)
  let q ← Direct.checked ok ctx.known t ty
  let p := Closure.IssuedRun.link (scope items) q
  let next := p.bind (scope items) ⟨receiver,ty⟩
  let b ← next.names.head?
  let (some z,s) ← (observeCall (scope items) q [some 0] 12 #[.node "B" 0 []]).toOption | none
  let .pair true true x y ← s[z]? | none
  return (q.output.root,b,x,y)

#guard returnsPair lin == some (.fresh,lin,some 0,some 0)
#guard returnsPair many == some (.fresh,many,some 0,some 0)

-- An actual counterexample to granting by the new binder alone.
-- Slots 0 and 2 would name the same closure, and both are demanded.
theorem duplicateGrantImpossible {s m a f} :
    ¬ Layout (P.bind ⟨lin,B⟩) (some 2::ptrs) next s m a f := by
  intro fit
  have eq : (2 : Nat) = 0 := fit.privateRoot 0 (ref 2) rfl (by unfold used next; decide)
    rfl 2 (ref 2) (by unfold used next; decide) rfl rfl
  contradiction

#print axioms readWithCaller
#print axioms duplicateGrantImpossible

-- No shrinking: return the middle pair while the closure at 2 still
-- observes the shared child at 0. Overwriting just the returned slot is safe.
theorem middle : Released P ptrs (Yuta.Metatheory.delta 1) store mem (ticket 1 0) frame [1] := by
  apply releaseSplit (v := Yuta.Metatheory.delta 0) layoutOK rfl
  intro i l
  obtain rfl := only l
  exact lastOfOnce (by unfold bill; decide)

example : RepOn (replace store 1 fresh) vals ptrs (Yuta.Metatheory.delta 1) :=
  middle.keep (initialRep.onUses _) fun j ne =>
    replace_other store 1 fresh j (by simpa using ne)

-- Extending the same return to the consumed pair's shared field is unsound.
example : ¬ Authority.Closed (graph store) (fun p => p.slot ∈ [1,0]) := by
  intro closed
  exact closed (ref 2) (payload 2 (.fn [some 0] (.slot 1))) rfl
    (by simp) (ref 0) (by simp [payload,Cells.payload,BoxOf.children]) (by simp)

-- Same logical values and root addresses, but the closure captures a
-- separate copy. Closure of {1,0} now holds. This does not grant a ticket.
private def separateCopy : Store :=
  #[.node "B" 0 [],.pair true true (some 0) (some 0),.fn [some 3] (.slot 1),.node "B" 0 []]

theorem sameInputs : Many store vals ptrs ∧ Many separateCopy vals ptrs ∧
    Authority.Closed (graph separateCopy) (fun p => p.slot ∈ [1,0]) := by
  have first : Rep separateCopy b0 (some 0) := .node rfl .nil
  have other : Rep separateCopy b0 (some 3) := .node rfl .nil
  refine ⟨initialRep,.cons (.pair rfl first first) (.cons (.fn rfl trivial (.cons other .nil)) .nil),?_⟩
  intro p n load keep
  unfold graph Cells.graph at load
  split at load <;> try contradiction
  obtain ⟨b,read,rfl⟩ := Option.map_eq_some_iff.mp load
  have lt : p.slot < 4 := (Array.getElem?_eq_some_iff.mp read).choose
  simp at keep
  have cases' : p.slot = 2 ∨ p.slot = 3 := by omega
  rcases cases' with eq | eq <;> rw [eq] at read <;>
    simp [separateCopy] at read <;> subst b <;> simp [Cells.payload,BoxOf.children,ref]

#print axioms sameInputs

-- Out of order, non-contiguous, one shared input, one unboxed operand.
#guard gather (indices { names := [lin,many,lin,lin] }
  (Yuta.Metatheory.plus (Yuta.Metatheory.delta 0) (Yuta.Metatheory.plus (Yuta.Metatheory.delta 1) (Yuta.Metatheory.plus (Yuta.Metatheory.delta 2) (Yuta.Metatheory.delta 3)))))
  [some 4,some 2,none,some 0] == [4,0]

#print axioms middle

-- Physical proof through the actual code, including reclamation of the
-- temporary closure allocated by the outer call.
theorem reuseThenRun :
    Research.Ownership.Trace mem (ticket 1 0) (renewed mem 1) (renew mem (ticket 1 0) 1) ∧
    Result (replace store 1 fresh) (renewed mem 1) (renew mem (ticket 1 0) 1) frame b0
      ((eval 12 (project none (plan 3 next) (some 1 :: ptrs)) call).run (replace store 1 fresh))
      (continueAt 0 fresh (plan 3 next) ptrs store 12 call) := by
  have one : Yuta.Admission.Last bill 0 := lastOfOnce (by unfold bill; decide)
  have new : Shell store b1 fresh := .node .nil
  obtain ⟨tr,_,valid,back,rest⟩ := recycle (i := 0) (z := 1) (d := 1)
    (initialRep.onUses bill) layoutOK (by intro i; rfl) rfl (v := Yuta.Metatheory.delta 0) (w := Yuta.Metatheory.delta 1)
    rfl one (by unfold used; decide) rfl new (by simp [payload,Cells.payload,fresh,BoxOf.children])
  refine ⟨tr,realize (c := call) (n := 12) (rest.project 3) (new.closed (Cells.closed layoutOK) 1) back valid ?_⟩
  rfl

-- A captured pointer to the proposed victim violates Fits.fields even
-- if no other top-level slot names it.
example : ¬ Layout P ptrs bill (store.setIfInBounds 2 (.fn [some 1] (.slot 1)))
    mem (ticket 1 0) frame := by
  intro bad
  exact bad.fields (ref 2) ⟨2,[ref 1]⟩ rfl (ref 1) (by simp)
    ⟨0,ref 1,rfl,by unfold used bill; decide,rfl,rfl⟩

-- Same input ledger, three possible endpoints. The captured child and
-- the later closure stay with the frame. Reuse consumes generation zero.
open Yuta.Minimality (Least) in
theorem minimumMiddle :
    Least (Release.possible mem mem) Release.owns Research.Ownership.noneHeld ∧
    Least (Release.possible mem (Authority.Ledger.retire mem (· ∈ [1]))) Release.owns (ticket 1 0) ∧
    Least (Release.possible mem (renewed mem 1)) Release.owns (ticket 1 0) := by
  have unchanged := Release.least .done layoutOK.valid
  have retired := Release.least middle.trace layoutOK.valid
  have reused := Release.least reuseThenRun.1 layoutOK.valid
  have a : Release.minimum mem mem = Research.Ownership.noneHeld := by
    funext i; simp [Release.minimum,Research.Ownership.noneHeld]
  have b : Release.minimum mem (Authority.Ledger.retire mem (· ∈ [1])) = ticket 1 0 := by
    funext i
    by_cases e : i = 1
    · subst i; rfl
    · simp [Release.minimum,Authority.Ledger.retire,ticket,Research.Ownership.put,
        Research.Ownership.noneHeld,e]
  have c : Release.minimum mem (renewed mem 1) = ticket 1 0 := by
    funext i
    by_cases e : i = 1
    · subst i; rfl
    · simp [Release.minimum,renewed,Research.Ownership.write,Research.Ownership.free,
        Research.Ownership.put,ticket,Research.Ownership.noneHeld,e]
  exact ⟨a ▸ unchanged,b ▸ retired,c ▸ reused⟩

#print axioms minimumMiddle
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
      simp [payload,Cells.payload,forward,BoxOf.children] at e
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
    (initialRep.onUses bill) layoutOK (by intro i; rfl) rfl (v := Yuta.Metatheory.delta 0) (w := Yuta.Metatheory.delta 1)
    rfl one (by unfold used; decide) rfl new (by
      intro q e
      simp [payload,Cells.payload,forward,BoxOf.children] at e
      subst q; rfl)
  refine ⟨tr,realize (c := identityCall) (n := 12) (rest.project 3)
    (new.closed (Cells.closed layoutOK) 1) back valid ?_⟩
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
open Yuta.Metatheory in
theorem sharedPair :
    Region #[.node "B" 0 [],.pair true true (some 0) (some 0)] [1,0] := by
  let twice := plus (delta 0) (delta 0)
  have env : RepOn #[] [] [] zero := fun _ _ => .absent
  have seed : Shell #[] b0 (.node "B" 0 []) := .node .nil
  have base : Closed #[] := by intro i b e; simp at e
  obtain ⟨ok,r,c,e⟩ := Region.empty.save (ρ := .same) (d := 1+1)
    Covers.empty env base seed (v := zero) (w := zero) (plusZero _).symm
    (by simp [FromSlots,AllowedAll,BoxOf.children]) true
  have split : Yuta.Metatheory.push (1+1) zero = plus twice zero := by
    rw [plusZero]
    funext j
    cases j with
    | zero => rfl
    | succ j => simp [Yuta.Metatheory.push,twice,plus,delta,zero,YutaUsage.Rig.za]
  have child : Rep (#[.node "B" 0 []] : Store) b0 (some 0) := .node rfl .nil
  have field : Allowed (fun j => remainingRoots [some 0] (delta 0) (some j)) (some 0) := by
    rintro j eq
    cases eq
    exact ⟨0,by unfold used; decide,rfl⟩
  have pair : Shell (#[.node "B" 0 []] : Store) (.pair true true b0 b0)
      (.pair true true (some 0) (some 0)) := .pair child child
  exact (r.save (d := 1) c e ok pair split (FromSlots.pair field field) false).2.1

#print axioms sharedPair

-- A self-edge cannot cross the region boundary, but it prevents constructing
-- the box from values represented by the original empty store.
example :
    let loop := Box.node "L" 0 [some 0]
    Region (#[].push loop) [0] ∧ ¬ ∃ x, Shell #[] x loop := by
  intro loop
  constructor
  · exact Region.empty.push (inside := true) (by intro i b hit; simp at hit)
      (by simp [Routes,AllowedAll,Allowed])
  · rintro ⟨x,shell⟩
    have bad : 1 ≤ 0 := shell.bound (some 0) (by simp [loop,BoxOf.children])
    contradiction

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
    apply Covers.ofCaller (caller.onUses (Yuta.Metatheory.delta 0))
    · intro j mem
      simp at mem
      subst j; rfl
    · rintro (_|i) read
      · exact ⟨by unfold used; decide,rfl⟩
      · simp [used,bill,Ren.up,Ren.fresh,Yuta.Metatheory.plus,Yuta.Metatheory.delta,YutaUsage.Rig.za] at read
        exact (read rfl).elim
  have cap : Yuta.Metatheory.Capture P.frame (Yuta.Metatheory.delta 1) := by
    intro j b e
    rcases j with _|_|j
    · exact YutaUsage.Rig.az _
    · cases e; rfl
    · contradiction
  have one : Last bill 0 := lastOfOnce (by unfold bill; decide)
  obtain ⟨_,ok,region,_,rest⟩ := base.closure (i := 0) (z := 1) (d := 1)
    (body := .slot 2) cover (initialRep.onUses bill) layoutOK (by intro i; rfl)
    (S := P) (fun _ => id) (v := Yuta.Metatheory.delta 0) rfl cap rfl one (by unfold used; decide) rfl
  exact ⟨ok,region,rest 0 (by change YutaUsage.Q.once ≠ .none; decide)⟩

theorem forwardCapture :
    Rep (replace store 1 fnBox) (.fn [.absent,captured] (.slot 2)) (some 1) :=
  sharedClosure.2.2

-- Capture accepts the shared slot, so keeping the new closure outside
-- the region would invalidate precisely the new incoming edge.
example : ¬ Region (replace store 1 fnBox) [2] := by
  intro bad
  exact bad.closed (ref 1) (payload 1 fnBox) rfl (by simp) (ref 2)
    (by simp [payload,Cells.payload,fnBox,BoxOf.children]) (by simp)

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
  have cover : Covers [1,2] (added ρ roots.length) roots (ρ.pull (Yuta.Metatheory.delta 0)) := by
    apply Covers.ofCaller (caller.onUses (Yuta.Metatheory.delta 0))
    · intro j mem
      simp at mem
      rcases mem with rfl|rfl <;> rfl
    · intro i d
      unfold used at d
      rw [ρ.pullAt (ρ.hit i)] at d
      exact ⟨d,rfl⟩
  have env : RepOn (replace store 1 fnBox) [.absent,.absent,b0] roots (ρ.pull (Yuta.Metatheory.delta 0)) := by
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
open Yuta.Metatheory in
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
  let ok := (founds log).2.ready
  let ctx ← checked ok [⟨many,B,none⟩]
  let ty := Expr.pi .many many B B
  let fn := Expr.lam .many many B (.var (if useLocal then 1 else 0))
  let made ← Direct.checked ok ctx.known fn ty
  let bound := ctx.known.bind ok ⟨lin,made.ty⟩ made.formed
  let term := if callNow then Expr.app (.var 0) (tag "B" 0) else .var 0
  let cont ← Direct.checked ok bound term (if callNow then B else ty)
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
  let ok := (founds log).2.ready
  let outer : List Item := [⟨.index,.univ 0,none⟩]
  let ctx ← checked ok (⟨many,B,none⟩ :: outer)
  let fn := Expr.lam .once lin (.var 1) (.var 0)
  let ty := Expr.pi .once lin (.var 1) (.var 2)
  let made ← Direct.checked ok ctx.known fn ty
  let bound := ctx.known.bind ok ⟨lin,made.ty⟩ made.formed
  let cont ← Direct.checked ok bound (.var 0) (Yuta.Term.lift 1 made.ty)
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
  let ok := (founds log).2.ready
  let ctx ← checked ok [⟨.index,.univ 0,some B⟩]
  let made ← Direct.checked ok ctx.known (.lam .once lin (.var 0) (.var 0))
    (.pi .once lin (.var 0) (.var 1))
  let bound := ctx.known.bind ok ⟨lin,made.ty⟩ made.formed
  let cont ← Direct.checked ok bound (.var 0) (Yuta.Term.lift 1 made.ty)
  return (issuedOuter ok ctx.known .nil Expr.var Ren.fresh made cont).map Subtype.val == some (.pi .once lin B B)

#guard aliasType == some true

-- The type of x mentions A. Retaining x alone also retains A.
private def dependent : Ctx := [.index (.var 0),.index (.univ 0)]
#guard Yuta.Typing.dependencies dependent (Yuta.Metatheory.footprint (.var 0)) == [0,1]
#guard (outerType [.index (.univ 0)] dependent Expr.var (.var 0)).isNone
#guard outerType dependent dependent Expr.var (.var 0) == some (.var 0)
-- Even identical binder types cannot justify swapping occurrences.
#guard (outerType [.index (.univ 0),.index (.univ 0)] [.index (.univ 0),.index (.univ 0)]
  (fun i => .var (1-i)) (.var 0)).isNone

-- The ordered cut rejects the swap. Restoring the proposed type in
-- the original context distinguishes two variables of identical type.
private def converted : Option (Option Expr × Option Expr) := do
  let ⟨D,log⟩ ← table
  let ok := (founds log).2.ready
  let items : List Item := [⟨.index,.univ 0,none⟩,⟨.index,.univ 0,none⟩]
  let ctx ← checked ok items
  let wf := ctx.known.formed
  let swap := fun i => Expr.var (1-i)
  have va : Yuta.Typing.Types D.sig (scope items).ctx (.var 0) (.univ 0) := by
    simpa only [Binder.index,← Yuta.Metatheory.runShift,Yuta.Metatheory.runUniv] using
      (Yuta.Typing.Derivation.var (d := D.sig) (g := (scope items).ctx) (b := .index (.univ 0)) (i := 0) rfl)
  let red := Expr.app (.lam .many .index (.univ 0) (.univ 0)) (.var 0)
  have beta : Yuta.Typing.TypeOf D.sig (scope items).ctx red := by
    have arg : Yuta.Typing.Types D.sig (scope items).ctx (.var 0) (subst [] (.univ 0)) := by
      rwa [← Yuta.Metatheory.runPlug,Yuta.Metatheory.runUniv]
    have app := Yuta.Typing.Derivation.app (conversion := true) (k := .many) (b := .index) (a := .univ 0) (e := .univ 1)
      (f := .lam .many .index (.univ 0) (.univ 0)) (.lam .univ .univ) (.refl _)
      (.cons (b := .index (.univ 0)) (x := .var 0) arg .nil)
    rw [← Yuta.Metatheory.runPlug,Yuta.Metatheory.runUniv] at app
    exact ⟨1,app⟩
  guard (outerType [] (scope items).ctx Expr.var red).isNone
  return ((projectType ok wf wf swap (.var 0) ⟨0,va⟩).map Subtype.val,
    (projectType ok wf .nil Expr.var red beta).map Subtype.val)

#guard converted == some (some (.var 1),some (.univ 0))

-- Erased local annotations prevent moving the whole expression, even
-- when unfolding the local definition makes its result type exportable.
private def moveBody (localType : Bool) : Option Bool := do
  let ⟨_,log⟩ ← table
  let ok := (founds log).2.ready
  let ctx ← checked ok [⟨.index,.univ 0,some B⟩]
  let a := if localType then Expr.var 0 else B
  let _ ← Direct.checked ok ctx.known (.lam .once lin a (.var 0)) (.pi .once lin B B)
  return (Direct.rebase ok (P := scope []) .empty Ren.fresh
    (.lam .once lin a (.var 0))).isSome

#guard moveBody false == some true
#guard moveBody true == some false

private def compiled (captureId : Bool) : Option Bool := do
  let d ← kernel
  let n := Expr.fam "N" []
  let body := if captureId then Expr.app (.global "id") (.var 0) else Expr.var 0
  let c ← d.compileCall (.lam .many many n body) (.pi .many many n n)
  if w : d.module.items.all (·.body.isSome) = true then
    match d.executeAt (List.all_eq_true.mp w) c 100 with
    | .ok _ => some (!c.roots.contains true)
    | .error _ => none
  else none

#guard compiled false == some true
#guard compiled true == some false

-- A type alias is a real slot in this module. Only the annotation
-- uses it. No special case for the source constructor is required.
private def erasedOnly : Option Bool := do
  let d ← kernel
  let d ← d.push (.const "alias" ⟨.index,.univ 0⟩ (some (.fam "N" [])))
  let a := Expr.global "alias"
  let c ← d.compileCall (.lam .once lin a (.var 0)) (.pi .once lin a a)
  guard ((Surface.Machine.free c.body).headD false)
  guard (!c.roots.contains true)
  guard ((c.issued.cost.den 0).get 1 == 0)
  if w : d.module.items.all (·.body.isSome) = true then
    match d.executeAt (List.all_eq_true.mp w) c 100 with
    | .ok (.fn env _) => some env.isEmpty
    | _ => none
  else none

#guard erasedOnly == some true

-- A call through a stored definition needs its older dependency too.
-- Extend the family table after both entries have been cached.
private def transit : Option Bool := do
  let d ← kernel
  let n := Expr.fam "N" []
  let d ← d.push (.const "one" ⟨many,n⟩ (some one_))
  let d ← d.push (.data "Extra" true false ⟨[],[⟨[],[]⟩]⟩ none)
  let c ← d.compileCall (.global "one") n
  let entry ← d.module.entries.head?
  guard (c.roots.headD false && (Direct.demand entry.cost).headD false)
  if w : d.module.items.all (·.body.isSome) = true then
    let run := d.executeAt (List.all_eq_true.mp w) c
    match run 100,run 200 with
    | .ok (.node k 1 _),.ok (.node l 1 _) => some (k == l)
    | _,_ => none
  else none

#guard transit == some true

-- Derive both choices from the actual checker. Linear and borrowed
-- physical inputs have the same logical usage and different permissions.
private def boundary (borrow : Bool) : Option (Option Nat × List (Option Nat) × List Nat × Bool × Bool) := do
  let ⟨_,log⟩ ← table
  let ok := (founds log).2.ready
  let ty := Expr.pi .many many B B
  let items : List Item := [⟨lin,.sigma many many B B,none⟩,⟨many,ty,none⟩]
  let ctx ← checked ok items
  let t := Expr.split (.var 0) ty (.var 3)
  let r ← Direct.checked ok ctx.known t ty
  let physical := if borrow then ({ names := [many,many] } : Scope) else scope items
  return (physical.consume t,plan 3 (Yuta.Metatheory.push 1 r.remaining),gather (indices physical r.cost.den) ptrs,
    ((residualRen Ren.fresh r).back 0).isNone,
    ((residualRen Ren.fresh.up r).back 0).isNone)

#guard boundary false == some (some 0,[some 0,none,some 2],[1],false,true)
#guard boundary true == some (none,[some 0,none,some 2],[],false,true)

-- The two cases produce the same pair. Only the second case can pass
-- the result to an in-place swap without overwriting the shared input.
private def branchSwap (j : Nat) (receiver : YutaUsage.Grant) : Option (Ptr × Ptr × Nat × Ptr × Ptr) := do
  let ⟨_,log⟩ ← table
  let ok := (founds log).2.ready
  let pair := Expr.sigma lin lin B B
  let items : List Item := [⟨lin,B,none⟩,⟨many,pair,none⟩]
  let ctx ← checked ok items
  let term := Expr.elim "B" [[],[]] (.lam .many .index B pair)
    [.var 1,.pack pair (tag "B" 0) (tag "B" 1)] (.var 0)
  let q ← Direct.checked ok ctx.known term pair
  guard (q.output.exits == [.slot 1,.fresh])
  let use := Expr.split (.var 0) pair (.pack pair (.var 0) (.var 1))
  let next ← checked ok [⟨lin,pair,none⟩]
  let swap ← Direct.checked ok next.known use pair
  let k := specialize (scope items) q.output.exits ⟨receiver,pair⟩ (fun after =>
    let go := runIssued { names := after.names.take 1 } swap [true]
    fun p s => do
      let (r,out) ← go [p] 12 s
      return (p,r,out))
  let h : Store := #[.node "B" 0 [],.pair true true (some 0) (some 2),.node "B" 1 [],.node "B" j []]
  let ps := project none (plan 2 q.cost.den) [some 3,some 1]
  let (p,r,out) ← (runWith 12 ps (q.output.code [true,true]) h k).toOption
  let .pair true true x y ← out[1]? | none
  return (p,r,out.size,x,y)

#guard branchSwap 0 lin == some (some 1,some 4,5,some 0,some 2)
#guard branchSwap 1 lin == some (some 6,some 6,7,some 0,some 2)
#guard branchSwap 1 many == some (some 6,some 7,8,some 0,some 2)

-- The same linear variable is used by both alternatives. The selected
-- arm returns it directly or embeds it exactly once in a new constructor.
private def linearArms (j : Nat) (borrow : Bool) : Option (Ptr × Nat × YutaUsage.Grant) := do
  let d ← (default : Surface.Kernel).push N
  let d ← d.push (.data "B" true false ⟨[],[⟨[],[]⟩,⟨[],[]⟩]⟩ none)
  let ty := Expr.fam "N" []
  let d ← d.push (.const "outer" ⟨lin,ty⟩ none)
  let d ← d.push (.const "flag" ⟨lin,B⟩ none)
  let t := Expr.elim "B" [[],[]] (.lam .many .index B ty)
    [.global "outer",.intro "N" 1 [.global "outer"]] (.global "flag")
  let call ← d.compileCall t ty
  guard (call.issued.output.exits == [.slot 1,.fresh])
  let physical := if borrow then ({names := [lin,many]} : Scope) else d.module.scope
  let next := specialize physical call.issued.output.exits ⟨lin,ty⟩ fun s p h =>
    pure (p,h.size,s.names.headD many)
  let ps := project none (plan 2 call.issued.cost.den) [some 1,some 0]
  (runWith 12 ps call.program #[.node "N" 0 [],.node "B" j []] next).toOption

#guard linearArms 0 false == some (some 0,2,lin)
#guard linearArms 0 true == some (some 0,2,many)
#guard linearArms 1 false == some (some 2,3,lin)
#guard linearArms 1 true == some (some 2,3,lin)

private def natBranch (recurs : Bool) (which : Nat) : Option (List Root × Ptr × Nat) := do
  let d ← (default : Surface.Kernel).push
    (.data "N" true false ⟨[],[⟨[],[]⟩,⟨[.child many []],[]⟩]⟩ none)
  let ty := Expr.fam "N" []
  let zero := Expr.intro "N" 0 []
  let k ← d.push (.const "outer" ⟨many,ty⟩ none)
  let ret := match which with
    | 0 => Expr.var 0
    | 1 => Expr.global "outer"
    | _ => zero
  let arm := Expr.lam .once many ty (if recurs then .lam .once many ty ret else ret)
  let t := Expr.elim "N" [[],[recurs]] (.lam .many .index ty ty)
    [zero,arm] (.intro "N" 1 [zero])
  let call ← k.compileCall t ty
  let roots := call.issued.output.exits
  let (p,s) ← (observeCall k.module.scope call.issued [some 0] 24 #[.node "N" 0 []]).toOption
  return (roots,p,s.size)

-- A field or recursive result, an outer capture, and a fresh allocation.
-- Both recursive and nonrecursive routes use the same root projection.
#guard natBranch false 0 == some ([.fresh,.unknown],some 1,2)
#guard natBranch false 1 == some ([.fresh,.slot 0],some 0,1)
#guard natBranch false 2 == some ([.fresh,.fresh],some 4,5)
#guard natBranch true 0 == some ([.fresh,.unknown],some 5,6)
#guard natBranch true 1 == some ([.fresh,.slot 0],some 0,1)
#guard natBranch true 2 == some ([.fresh,.fresh],some 6,7)
end AutoRegion.Joint.Tests

namespace AutoRegion.Joint.Counter
open Yuta.Term Yuta.Admission Surface.Machine
open _root_.Tests.ContextExchange _root_.Tests.Witnesses

-- Both results point to a valid cell in the final heap. The first pointer
-- was dangling at the time of return: only the second action allocates it.
-- Thus even successful whole-list simulation cannot recover Arguments.
theorem lateAllocation :
    let w := referenceModel (fun _ => True)
    let f : Bool → E Value := fun _ => .ok (.node "B" 0 [])
    let k : Bool → Run Ptr := fun b => if b then save (.node "B" 0 []) else pure (some 0)
    w.Rel (AllowedAll w.allow) #[] (ManyFor w.valid) ([false,true].mapM f) ([false,true].mapM k) ∧
      ¬ w.Arguments f k [false,true] #[] [] := by
  intro w f k
  have available (s : Store) : w.pre s :=
    ⟨fun _ _ => trivial,fun _ _ _ _ _ => trivial⟩
  constructor
  · intro v hit _
    cases hit
    refine ⟨[some 0,some 0],#[.node "B" 0 []],rfl,
      Grows.push .refl (.node "B" 0 []) (by simp [Below,BoxOf.children]),
      .cons (.node rfl .nil) (.cons (.node rfl .nil) .nil),fun _ _ _ _ => trivial,available _⟩
  · intro args
    obtain ⟨p,s,run,_,⟨⟨rep,_⟩,_⟩,_⟩ := args (.node "B" 0 []) rfl (available _)
    change Except.ok (some 0, (#[] : Store)) = Except.ok (p,s) at run
    cases run
    cases rep with
    | node read _ => cases read

private def arrow := Expr.pi .once lin B B
private def consumer := Expr.app (.var 0) (.var 1)
private def producer := Expr.lam .once lin B
  (.elim "B" [[],[]] (.lam .many .index B B) [.var 1,tag "B" 0] (.var 0))
private def checkedPair : Option (Code × Code) := do
  let ⟨_,log⟩ ← table
  let ok := (founds log).2.ready
  let c ← checked ok [⟨lin,arrow,none⟩,⟨lin,B,none⟩]
  let f ← checked ok [⟨many,B,none⟩]
  let q ← Direct.checked ok c.known consumer B
  let r ← Direct.checked ok f.known producer arrow
  guard (q.output.root == .unknown && r.output.root == .fresh &&
    r.output.exits == [.slot 1,.fresh] &&
    q.consume == some 0 && plan 2 q.cost.den == [some 0,some 1] &&
    plan 1 r.cost.den == [some 0])
  return (q.output.code [true,true],r.output.code [true])

#guard match checkedPair with
  | some (.call (.slot 0) (.slot 1),.fn (.elim [[],[]] [.slot 1,.node "B" 0 []] (.slot 0))) => true
  | _ => false

private def call : Code := .call (.slot 0) (.slot 1)
private def body : Code := .elim [[],[]] [.slot 1,.node "B" 0 []] (.slot 0)

private def inputs : List Ptr := [some 1,some 2]
private def bit : Box := .node "B" 0 []
private def before (j : Nat) : Store := #[bit,.fn [some 0] body,.node "B" j []]
private def step (j : Nat) :=
  execute (some 0) call [some 0,some 1] inputs 8 (before j)

-- Exactly the same function, argument type, two linear names and call site.
-- Only the tag of the argument changes. Both results denote B's first tag.
theorem sameCode :
    step 0 = .ok (some 0,before 0) ∧
    step 1 = .ok (some 3,(before 1).push bit) := by
  constructor <;> rfl

open Research.Ownership (Heap Rights Valid ticket active)
private def mem : Heap := fun i => ⟨0,if i < 3 then some i else none⟩
private def owned : Rights := fun i => if i = 0 then none else active mem i
private def held := ticket 0 0
private theorem ok : Valid mem owned held := by
  intro i
  by_cases zero : i = 0
  · subst i; exact .inl ⟨rfl,rfl⟩
  · exact .inr ⟨by simp [held,ticket,Research.Ownership.put,zero,Research.Ownership.noneHeld],
      by simp [owned,zero]⟩

private theorem closedInput (j : Nat) : Closed (before j) := by
  intro i b e p mem
  have lt : i < 3 := (Array.getElem?_eq_some_iff.mp e).choose
  have cases' : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases cases' with h|h|h <;> subst i <;>
    simp [before,bit] at e <;> subst b <;> simp [BoxOf.children] at mem
  subst p; change 1 ≤ 3; decide

private def vals (j : Nat) : List Value :=
  [.fn [.node "B" 0 []] body,.node "B" j []]
private theorem realized (j : Nat) (lt : j < 2) :
    Result (before j) mem owned held (.node "B" 0 [])
      ((eval 8 inputs call).run (before j)) (step j) := by
  have env : Many (before j) (vals j) inputs :=
    .cons (.fn rfl trivial (.cons (.node rfl .nil) .nil)) (.cons (.node rfl .nil) .nil)
  refine realize env (closedInput j) (fun _ => rfl) ok ?_
  have cases' : j = 0 ∨ j = 1 := by omega
  rcases cases' with h|h <;> subst j <;> rfl

-- Both exits preserve the old prefix. Even the exit returning a new
-- box needs no initial release rights, despite its fresh output grant.
theorem safeExits (j : Nat) (lt : j < 2) :
    ∃ p s n, step j = .ok (p,s) ∧
      Yuta.Minimality.Least (Release.safe (before j) mem s n) Release.owns
        Research.Ownership.noneHeld := by
  obtain ⟨p,s,n,b,hit,_,tr,_,_,old⟩ := (realized j lt).transition
  have back : Backed (before j) mem := fun _ => rfl
  exact ⟨p,s,n,hit,Release.noRelease back ok tr old⟩

#print axioms safeExits

private def Grant (j : Nat) (p : Ptr) (s : Store) :=
  ∃ m tickets, Transition (before j) mem owned s m tickets ∧
    Valid m tickets held ∧ Private s tickets p

private theorem fresh : Grant 1 (some 3) ((before 1).push bit) := by
  have r := realized 1 (by decide)
  rw [sameCode.2] at r
  obtain ⟨p,out,m,tickets,e,rep,tr,_,owns,_⟩ := r.transition
  cases e
  refine ⟨m,tickets,tr,(tr.frame (fun _ => rfl) ok).1,?_⟩
  intro z eq; cases eq
  exact ⟨owns 3 ⟨by decide,rep.bound⟩,r.freshRoot (by decide)⟩

theorem captureBlocked (tickets : Research.Ownership.Rights) :
    ¬ Private (before 0) tickets (some 0) := by
  intro priv
  exact (priv 0 rfl).2 (i := 1) (box := .fn [some 0] body) rfl (some 0) (by simp [BoxOf.children]) rfl

theorem noExactDecision :
    ¬ ∃ choose : Bool, ∀ j, j < 2 → ∀ p s, step j = .ok (p,s) →
      (choose = true ↔ Grant j p s) := by
  rintro ⟨choose,exactly⟩
  have yes := (exactly 1 (by decide) _ _ sameCode.2).mpr fresh
  obtain ⟨_,_,_,_,bad⟩ := (exactly 0 (by decide) _ _ sameCode.1).mp yes
  exact captureBlocked _ bad

-- Specialize the two exits of the checked producer above. The closure
-- receives the same argument, captures and code as in noExactDecision.
private def invoke {α : Type} (read move : Ptr → Store → E α) :=
  let roots := (Root.exits producer).map (callerRoot 1)
  let k := specialize {names := [lin,lin]} roots ⟨lin,B⟩
    (fun next => if next.names.head? == some lin then move else read)
  fun h => invokeWith 7 inputs 0 1 h k

theorem invokeExact {α : Type} (read move : Ptr → Store → E α) (j : Nat) (lt : j < 2) :
    ∃ p s, step j = .ok (p,s) ∧
      (Grant j p s → invoke read move (before j) = move p s) ∧
      (¬ Grant j p s → invoke read move (before j) = read p s) := by
  have cases' : j = 0 ∨ j = 1 := by omega
  rcases cases' with h|h <;> subst j
  · refine ⟨_,_,sameCode.1,?_,fun _ => rfl⟩
    rintro ⟨_,_,_,_,priv⟩
    exact (captureBlocked _ priv).elim
  · exact ⟨_,_,sameCode.2,fun _ => rfl,fun h => (h fresh).elim⟩

theorem invokeSame {α : Type} (k : Ptr → Store → E α) (j : Nat) (lt : j < 2) :
    invoke k k (before j) = (step j >>= fun (p,s) => k p s) := by
  obtain ⟨p,s,e,yes,no⟩ := invokeExact k k j lt
  rw [e]
  exact (Classical.em _).elim yes no

#print axioms invokeExact
#print axioms invokeSame

#print axioms noExactDecision
end AutoRegion.Joint.Counter

namespace AutoRegion.Joint.Closure.IssuedRun.Tests
open Yuta.Term Yuta.Admission Surface.Machine

-- Middle slot, earlier and later children. The old allocation order
-- invariant would have prohibited the edge from cell 1 to cell 2.
private def heap (p q : Ptr) : Heap :=
  #[.node "B" 0 [],.pair true true p q,.node "B" 1 []]

-- The newer slot reads the older one through the extended substitution.
-- Neither type has a physical cell. No exclusive grant is supplied.
example (D : Fams) (ready : Yuta.Typing.Ready D.sig) :
    let b : Binder := ⟨.reuse,.univ 1⟩
    let S := ({} : Scope).bind b
    let ρ := Yuta.Metatheory.Sub.put Expr.var (Yuta.Metatheory.run Expr.var (({} : Scope).at_ (.univ 0)))
    let u := Yuta.Metatheory.push 1 (Yuta.Metatheory.push 1 Yuta.Metatheory.zero)
    Suspended D #[] {} {} Expr.var Yuta.Metatheory.zero (S.bind b) (S.bind b)
      (Yuta.Metatheory.Sub.put ρ (Yuta.Metatheory.run ρ (S.at_ (.var 0)))) u [.absent,.absent] [none,none] ∧
    Nonempty (Known D (S.bind b)) := by
  intro b S ρ u
  have first : Suspended D #[] {} {} Expr.var Yuta.Metatheory.zero S S ρ
      (Yuta.Metatheory.push 1 Yuta.Metatheory.zero) [.absent] [none] :=
    .bind (d := 1) (mode := .reuse) (A := .univ 1) (t := .univ 0) .unknown
      (.nil : Suspended D #[] {} {} Expr.var Yuta.Metatheory.zero {} {} Expr.var Yuta.Metatheory.zero [] [])
      .univ ⟨2,.univ⟩ (.type .refl (by simp [Scope.at_,place,former])) .absent (by decide)
  have both : Suspended D #[] {} {} Expr.var Yuta.Metatheory.zero (S.bind b) (S.bind b)
      (Yuta.Metatheory.Sub.put ρ (Yuta.Metatheory.run ρ (S.at_ (.var 0)))) u [.absent,.absent] [none,none] :=
    .bind (d := 1) (mode := .reuse) (A := .univ 1) (t := .var 0) .unknown first
      (by simpa [S,b,lift,mapVars,Scope.at_,Scope.bind,place,Yuta.Metatheory.up] using
        (Yuta.Typing.Derivation.var (d := D.sig) (g := S.ctx) (i := 0) (b := b) rfl))
      ⟨2,.univ⟩ (.type .refl (by simp [S,ρ,Scope.bind,Scope.at_,place,Yuta.Metatheory.up,Yuta.Metatheory.Sub.put,former]))
      .absent (by decide)
  exact ⟨both,both.known ready .empty⟩

-- The recursive field survives its first call, and can die before the
-- induction result is supplied. A non-recursive field has no second call.
example : HeapModel.pending [(.unknown,true),(.unknown,false)] [some 1,some 3] =
    [[some 1,some 3],[some 3],[]] := rfl

-- The function and the recursive tail can share a pointer. The
-- outer continuation reads slot 1, not the overwritten slot 0.
example (p : Ptr) :
    remainingRoots ([some 0,some 0] ++ [some 1,some 2])
      (waiting [some 0,some 0] (Yuta.Metatheory.delta 1)) p ↔ p = some 0 ∨ p = some 2 := by
  rw [remainingRoots.waiting_iff]
  have old : remainingRoots [some 1,some 2] (Yuta.Metatheory.delta 1) p ↔ p = some 2 := by
    constructor
    · rintro ⟨j,d,rfl⟩
      by_cases e : 1 = j
      · subst j; rfl
      · exact (d (by rw [show Yuta.Metatheory.delta 1 j = 0 by simp [Yuta.Metatheory.delta,e]]; rfl)).elim
    · rintro rfl
      exact ⟨1,by simp [used,Yuta.Metatheory.delta],rfl⟩
  simp [old,or_comm]

-- If a live binder is removed from the bill, retaining its pointer
-- can no longer be inferred from the outer context.
example : ¬ remainingRoots [some 0,some 1] (Yuta.Metatheory.push 0 (Yuta.Metatheory.delta 0)) (some 0) := by
  rintro ⟨_|(_|j),d,e⟩
  · exact d rfl
  · cases e
  · simp at e

-- Preserving the two children permits overwriting their parent. Conversely,
-- keeping just the parent's address cannot hide a write through an edge.
private theorem childrenKept : Retains (fun p => p = some 0 ∨ p = some 2)
    (heap (some 0) (some 2)) (heap (some 2) (some 0)) := by
  refine ⟨_,fun _ d => d,?_⟩
  intro i b hit live
  rcases live with e | e <;> cases e <;> cases hit <;>
    exact ⟨rfl,by simp [heap,BoxOf.children]⟩

-- Argument 1 returns a child. Argument 2 overwrites its parent. The
-- accumulator protects the child without requiring the parent to survive.
section
noncomputable local instance : Monad Action where
  pure := Action.ret
  bind := Action.bind

private noncomputable def testModel := entryModel (fun _ => False)

private def values (swap : Bool) : E Logical.V :=
  if swap then .ok (.pair true true (.node "B" 1 []) (.node "B" 0 []))
  else .ok (.node "B" 0 [])

private def operations (swap : Bool) : HeapModel.Act Emission.Closure.Fn Action Ptr :=
  if swap then (pairInto 0 true true 0 1).runAt [some 1]
  else fun h => Action.ret (some 0,h)

example : testModel.Rel (AllowedAll testModel.allow) (heap (some 0) (some 2))
    (ManyFor testModel.valid) ([false,true].mapM values) ([false,true].mapM operations) := by
  apply HeapModel.arguments
  intro v e _
  cases e
  refine ⟨some 0,heap (some 0) (some 2),testModel.unit _,testModel.refl,
    ⟨⟨.node rfl .nil,?_⟩,Retains.refl⟩,fun _ _ => trivial,trivial⟩
  intro v e _
  cases e
  have kept : Retains (· ∈ [some 0]) (heap (some 0) (some 2)) (heap (some 2) (some 0)) :=
    childrenKept.restrict (by simp)
  exact ⟨some 1,heap (some 2) (some 0),testModel.unit _,kept.restrict (by simp),
    ⟨⟨.pair rfl (.node rfl .nil) (.node rfl .nil),trivial⟩,kept⟩,fun _ _ => trivial,trivial⟩
end

example : ¬ Retains (fun p => p = some 1) (heap (some 0) (some 2))
    (replace (heap (some 0) (some 2)) 2 (.node "B" 0 [])) := by
  rintro ⟨frame,root,keep⟩
  have edge := (keep (i := 1) (b := .pair true true (some 0) (some 2)) rfl (root _ rfl)).2
  have bad := (keep (i := 2) (b := .node "B" 1 []) rfl (edge _ (by simp [BoxOf.children]))).1
  change some (Cell.node "B" 0 []) = some (Cell.node "B" 1 []) at bad; cases bad

open _root_.Tests.ContextExchange _root_.Tests.Witnesses

-- Exercise the actual checker and entry, including a reusable *field*
-- inside an exclusive container. A non-linear container cannot be spent.
private def checkedPair (j k : Fin 2) : Option (Nat × Nat × Ptr × Ptr) := do
  let ⟨_,log⟩ ← table
  let ok := (founds log).2.ready
  let ty := Expr.sigma many many B B
  let items : List Item := [⟨lin,ty,none⟩]
  let ctx ← checked ok items
  let t := Expr.split (.var 0) ty (.pack ty (.var j.val) (.var k.val))
  let q ← Direct.checked ok ctx.known t ty
  let entry := directEntry (scope items) (.ofIssued q)
  let run := entry.runAt [some 1] (heap (some 0) (some 2))
  have valid : run.valid := by
    unfold run entry
    rw [pairEntry j k q (by rfl)]
    trivial
  let (some z,out) := run.get valid | none
  let some (.pair _ _ p r) := out[z]? | none
  return (z,out.size,p,r)

#guard checkedPair 0 1 == some (1,3,some 2,some 0)
#guard checkedPair 1 0 == some (1,3,some 0,some 2)
#guard checkedPair 0 0 == some (1,3,some 2,some 2)
#guard checkedPair 1 1 == some (1,3,some 0,some 0)

-- Either spend a second linear input or spend the newly bound result.
-- Its middle slot becomes the new binder while the old name is dead.
private def twoWrites (second : Bool) : Option (Ptr × Ptr × Nat × Ptr × Ptr) := do
  let ⟨_,log⟩ ← table
  let ok := (founds log).2.ready
  let ty := Expr.sigma many many B B
  let item : Item := ⟨lin,ty,none⟩
  let items := [item,⟨if second then lin else many,ty,none⟩]
  let ctx ← checked ok items
  let swap := Expr.split (.var 0) ty (.pack ty (.var 0) (.var 1))
  let q ← (Start.piece ok ctx.known swap).toOption
  let ctx' ← checked ok (item::items)
  let again := Expr.split (.var (if second then 2 else 0)) ty (.pack ty (.var 0) (.var 1))
  let next ← (Start.piece ok ctx'.known again).toOption
  -- Check both splits on every slot, including the dead name.
  let later := if second then Yuta.Metatheory.delta 1 else Yuta.Metatheory.zero
  let future := if second then Yuta.Metatheory.delta 0 else Yuta.Metatheory.zero
  let total := Yuta.Metatheory.plus q.cost.den later
  let residual := Yuta.Metatheory.push 1 ((scope items).remaining swap total)
  guard ([0,1,2].all fun i => [0,1].all fun c =>
    decide ((residual i).get c = (Yuta.Metatheory.plus next.cost.den future i).get c))
  let ps : List Ptr := [some 1,some 3]
  let h := (heap (some 0) (some 2)).push (.pair true true (some 2) (some 0))
  let action := ((directEntry (scope items) q).runAt ps h).bind fun (p,s) =>
    (directEntry (scope (item::items)) next).runAt (p::ps) s
  have valid : action.valid := by cases second <;> exact ⟨trivial,trivial⟩
  let (r,out) : Ptr × Heap := action.get valid
  let some (Cell.pair _ _ x y) := out[1]? | none
  let some (Cell.pair _ _ z _) := out[3]? | none
  return (r,z,out.size,x,y)

#guard twoWrites true == some (some 3,some 0,4,some 2,some 0)
#guard twoWrites false == some (some 1,some 2,4,some 0,some 2)

example : Gives ((pairInto 0 true false 0 1).runAt [some 1] (heap (some 0) (some 2)))
    (some 1,#[.node "B" 0 [],.pair true false (some 2) none,.node "B" 1 []]) :=
  ⟨trivial,rfl⟩

private def reverse : Emission.Closure.Fn :=
  ops.split (ops.var 0) (ops.pair true true (ops.var 0) (ops.var 1))

-- The abstract binders are distinct even when real addresses alias.
#guard comparisonSlot none reverse == none
#guard comparisonSlot (some 0) reverse == some 0
#guard comparisonSlot (some 0) (ops.split (ops.var 0)
  (ops.pair true true (ops.var 0) (ops.var 0))) == none
#guard comparisonSlot (some 0) (ops.split (ops.var 0)
  (ops.pair true true (ops.var 0) (ops.var 2))) == none
#guard comparisonSlot (some 0) (ops.split (ops.var 0)
  (ops.pair true false (ops.var 0) ops.empty)) == none

-- The shared primitive also accepts another constructor and repeated
-- fields. No read after the write is needed to recover the old child.
example : rebuildAt 0 [some 1] (heap (some 0) (some 2)) (fun
    | .pair _ _ _ y => some (.node "D" 0 [y,y])
    | _ => none) =
    (some 1,#[.node "B" 0 [],.node "D" 0 [some 2,some 2],.node "B" 1 []]) := rfl

example : Gives ((make (some 0) [] .fresh reverse).runAt [some 1] (heap (some 0) (some 2)))
    (some 1,heap (some 2) (some 0)) := ⟨trivial,rfl⟩

example : Gives ((make (some 0) [] .fresh reverse).runAt [some 1] (heap (some 2) (some 2)))
    (some 1,heap (some 2) (some 2)) := ⟨trivial,rfl⟩

-- A capture pointing back to the candidate root rules out a grant.
example {P : Scope} {u : Uses} {m a f} (lin : P.names[0]? = some (.linear))
    (paid : used u 0) :
    ¬ Logical.Layout P [some 0] u
      #[.pair true true none none,.fn [some 0] ops.empty] m a f := by
  intro fit
  have edge := fit.fields (ref 1) (Cells.payload BoxOf.children 1 (.fn [some 0] ops.empty))
    rfl (ref 0) (List.mem_filterMap.mpr ⟨some 0,by simp [BoxOf.children],rfl⟩)
  exact edge ⟨0,ref 0,lin,paid,rfl,rfl⟩

end AutoRegion.Joint.Closure.IssuedRun.Tests
