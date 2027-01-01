import Yuta.Ownership_JointUse

/-! A checked open term, a logical evaluation and an execution with
pointers. Reuse is selected at the rule boundary, before seeing the store.
The existing machine handles every other instruction. -/

namespace AutoRegion.Joint
open Yuta.Term Yuta.Metatheory Yuta.Admission Surface.Machine
open IssuedMemory (Mem Permits)
open Research.Ownership (Rights Trace Valid)

variable {h s : Store} {m : Mem} {a f : Rights} {g : List Value}
  {ps : List Ptr} {u : Uses} {x : Value} {i z : Nat}
  {D : Fams} {P S : Scope} {t : Expr} {c : Code}

-- A generation change is how a recycled address is distinguished
-- from the original box. No generation appears in Box or Ptr.
theorem Transition.recycled (fit : Layout P ps u h m a f)
    (lin : P.names[i]? = some (.linear)) (paid : used u i)
    (slot : ps[i]?.getD none = some z)
    (same : ∀ j : Nat, j ≠ z → s[j]? = h[j]?)
    (tr : Trace m a (renewed m z) (renew m a z))
    (back : Backed s (renewed m z)) (base : Closed s) :
    Transition h m a s (renewed m z) (renew m a z) := by
  have keep : Preserves h s (fun p => p ≠ some z) := (outside fit lin paid slot same).1
  refine ⟨tr,back,base,?_⟩
  intro j box load live
  have ne : some j ≠ some z := by
    intro eq
    have impossible := live z eq
    simp [renewed,Research.Ownership.write,Research.Ownership.free,
      Research.Ownership.put] at impossible
  obtain ⟨read,children⟩ := keep load ne
  refine ⟨read,?_⟩
  rintro _ child k rfl
  have away : k ≠ z := fun e => children _ child (congrArg some e)
  simp [renewed,Research.Ownership.write,Research.Ownership.free,
    Research.Ownership.put,away]

/-- Save both fields before replacing the pair at
the statically selected operand, without allocating another array cell. -/
def swapAt (i : Nat) (ps : List Ptr) (h : Store) : E (Ptr × Store) := do
  let some z := ps[i]?.getD none | return (none,h)
  let (some (.pair _ _ p q),s) ← (load (some z)).run h | return (none,h)
  return (some z, replace s z (.pair true true q p))

/-- The heap step for a checked direct consumption. The caller justifies
the choice of a swap using the source expression and evaluation rule. -/
theorem swapAt_safe {l r : Bool} {y : Value}
    {w : Uses} (ty : Expr) (pick : P.consume t = some i) (part : u = plus (delta i) w)
    (last : ∀ j, P.names[j]? = some (.linear) → Last u j)
    (env : RepOn h g ps u) (fit : Layout P ps u h m a f) (back : Backed h m)
    (slot : ps[i]?.getD none = some z) (input : Rep h (.pair l r x y) (some z)) :
    ∃ out, swapAt i ps h = .ok (some z,out) ∧ out.size = h.size ∧
      Rep out (.pair true true y x) (some z) ∧ RepOn out g ps w ∧
      Transition h m a out (renewed m z) (renew m a z) ∧
      Layout (P.bind ⟨.linear,ty⟩) (some z::ps) (Yuta.Metatheory.push 1 w)
        out (renewed m z) (renew m a z) f ∧
      ∀ {A}, Available A h → Available A out := by
  obtain ⟨p,q,read,left,right⟩ : ∃ p q,
      h[z]? = some (.pair l r p q) ∧ Rep h x p ∧ Rep h y q := by
    cases input with
    | pair read left right => exact ⟨_,_,read,left,right⟩
  let b := Box.pair true true q p
  have shell : Shell h (.pair true true y x) b := .pair right left
  have shared : ∀ r ∈ (payload z b).edges, a r.slot = none := by
    intro r mem
    apply Cells.fieldShared fit read
    obtain ⟨j,member,e⟩ := List.mem_filterMap.mp mem
    exact List.mem_filterMap.mpr ⟨j,by simpa [b,BoxOf.children,or_comm] using member,e⟩
  obtain ⟨tr,_,_,bk,repr⟩ := recycle (d := 1) env fit back (Scope.consume_iff.mp pick).2
    part (last i (Scope.consume_iff.mp pick).2) (by simp [used,delta]) slot shell shared
  have layout := Cells.nextLayoutOf (edges := BoxOf.children) (b := b) (S := P.bind ⟨.linear,ty⟩) (d := 1)
    pick part last fit slot shell.bound shared rfl (by decide)
  refine ⟨replace h z b,?_,?_,repr 0 (by change YutaUsage.Q.once ≠ .none; decide),
    fun j d => repr (j+1) d,.recycled fit (Scope.consume_iff.mp pick).2 ?_ slot
      (replace_other h z b) tr bk (Cells.closed layout),layout,?_⟩
  · simp [swapAt,slot,load,StateT.run,read,b]; rfl
  · simp [replace]
  · rw [part]; exact used.left (by simp [used,delta])

  · intro A world
    refine ⟨by simpa [replace] using world.fresh,?_⟩
    intro j box e
    by_cases eq : j = z
    · subst j
      have lt := (Array.getElem?_eq_some_iff.mp read).choose
      simp [replace,lt] at e
      subst box
      simpa [AllowedAll,b,BoxOf.children,or_comm] using world.edges read
    · rw [replace_other h z b j eq] at e
      exact world.edges e

/-- A single postcondition for append/shrink and in-place execution. -/
def Preserved (h : Store) (m : Mem) (a : Rights) (g : List Value) (ps : List Ptr)
    (rest : Uses) (x : Value) (answer : E (Ptr × Store)) : Prop :=
  ∃ p s m' b, answer = .ok (p,s) ∧ Rep s x p ∧ RepOn s g ps rest ∧
    Transition h m a s m' b

/-- The same run works with any initially valid caller frame. -/
theorem Preserved.valid {rest answer} (r : Preserved h m a g ps rest x answer)
    (ok : Valid m a f) :
    ∃ p s m' b, answer = .ok (p,s) ∧ Rep s x p ∧ RepOn s g ps rest ∧
      Transition h m a s m' b ∧ Valid m' b f := by
  obtain ⟨p,s,m',b,done,rep,env,tr⟩ := r
  exact ⟨p,s,m',b,done,rep,env,tr,(Research.Ownership.traceValid tr.trace ok).1⟩

/-- Recognize just the current split and its two bound variables. -/
def destination (pick : Option Nat) : Code → Option Nat
  | .split (.slot i) (.pair true true (.slot 0) (.slot 1)) =>
    if pick = some i then some i else none
  | _ => none

theorem selected {pick : Option Nat} (eq : destination pick c = some i) :
    pick = some i ∧ c = .split (.slot i) (.pair true true (.slot 0) (.slot 1)) := by
  unfold destination at eq
  split at eq
  · split at eq
    · cases eq; exact ⟨by assumption,rfl⟩
    · contradiction
  · contradiction

/-- Specialize the physical operation once. The fallback uses the
original fuel and only captures slots paid for by the checked term. -/
def execute (pick : Option Nat) (c : Code) (mask : List (Option Nat)) :
    List Ptr → Nat → Store → E (Ptr × Store) :=
  let ordinary := fun ps n => Joint.run n (project none mask ps) c
  match destination pick c with
  | none => ordinary
  | some i => fun ps n => match n with
    | _+3 => swapAt i ps
    | _ => ordinary ps n

private def flipped : Value → Value
  | .pair _ _ l r => .pair true true r l
  | _ => .absent

private theorem evalSwap (n : Nat) :
    evalAt (n+3) g (.split (.slot i) (.pair true true (.slot 0) (.slot 1))) =
      .ok (flipped (g[i]?.getD .absent)) := by
  simp only [evalAt,evalWith,Code.layer,lookupSlot,Eval.split]
  cases g[i]?.getD .absent <;> rfl

-- Below the swap threshold a successful fallback can only have
-- returned the erased value. There is no physical root to transfer.
private theorem smallSwap {n : Nat} (lt : n < 3)
    (ev : evalAt n g (.split (.slot i) (.pair true true (.slot 0) (.slot 1))) = .ok x) :
    x = .absent := by
  match n with
  | 0 | 1 => contradiction
  | 2 =>
    have eq : evalAt 2 g (.split (.slot i) (.pair true true (.slot 0) (.slot 1))) =
        match g[i]?.getD .absent with
        | .pair .. => .error tooDeep
        | _ => .ok .absent := by
      simp only [evalAt,evalWith,Code.layer,lookupSlot,Eval.split]
      cases g[i]?.getD .absent <;> rfl
    rw [eq] at ev
    split at ev <;> cases ev
    rfl
  | _+3 => omega

/-- A fresh escaping root is the final retained allocation. Older boxes
may use any addresses in the initial store, but cannot point to this root. -/
theorem Result.freshRoot {raw} (r : Result h m a f x raw (.ok (some z,s)))
    (fresh : h.size ≤ z) :
    ∀ {i : Nat} {box : Box}, s[i]? = some box → ∀ p ∈ box.children, p ≠ some z := by
  obtain ⟨p,_,out,_,eq,grow,_,size,_⟩ := r.trimmed
  cases eq
  change s.size = max h.size (z+1) at size
  rw [Nat.max_eq_right (Nat.le.step fresh)] at size
  cases grow with
  | refl => omega
  | @push prev g b edges =>
    have len : prev.size = z := Nat.succ.inj (by simpa only [Array.size_push] using size)
    rintro i box read _ mem rfl
    have bound : Below box.children prev.size := by
      rw [Array.getElem?_push] at read
      split at read
      · cases read; exact edges
      · exact g.closed r.closed read
    have lt : z < prev.size := bound _ mem
    omega

/-- A root may be handed to the next exclusive binder only with its
ticket and a proof that no field or capture already points at it. -/
def Private (s : Store) (a : Rights) (p : Ptr) : Prop :=
  ∀ z, p = some z → (∃ k, a z = some k) ∧
    ∀ {i : Nat} {box : Box}, s[i]? = some box → ∀ q ∈ box.children, q ≠ some z

theorem privateOf (fit : Layout P ps u h m a f)
    (ticket : ∃ k, a z = some k) : Private h a (some z) := by
  intro _ eq; cases eq
  refine ⟨ticket,?_⟩
  rintro i b read _ child rfl
  obtain ⟨k,e⟩ := ticket
  cases e.symm.trans (Cells.fieldShared fit read (p := ref z) (List.mem_filterMap.mpr ⟨_,child,rfl⟩))

-- In-place execution changes the destination, while ordinary execution
-- returns the root calculated by the checker. Both use the same grant.
def delivered (pick : Option Nat) (c : Code) (r : Root) : Root :=
  (destination pick c).elim r Root.slot

open IssuedMemory (allows inheritMode inherit_linear)

/-- An exit may refine the common result using the selected equation.
The hypothesis is proof-only and is never a test on the returned pointer. -/
def Origin (n : Nat) (h : Store) (ps : List Ptr) (c : Code) (src : Root) : Prop :=
  ∀ {p s}, Joint.run n ps c h = .ok (p,s) → Produced (fun _ => True) h ps c p → Tracks h ps src p

theorem Result.privateRoot {l : Nat} {p : Ptr} {b : Rights} {raw} {root : Root}
    (r : Result h m a f x raw (.ok (p,s))) (fit : Layout P ps u h m a f)
    (own : OwnRange h.size s.size b)
    (old : ∀ i, i < h.size → b i = a i)
    (src : Tracks h (project none (plan l u) ps) root p)
    (grant : allows P root) : Private s b p := by
  rintro z rfl
  rcases Nat.lt_or_ge z h.size with lt|fresh
  · have slot := src z rfl lt
    cases root with
    | unknown | fresh => contradiction
    | slot j =>
      have lin := of_decide_eq_true grant
      change (project none (plan l u) ps)[j]?.getD none = some z at slot
      rw [projected] at slot
      split at slot <;> try contradiction
      split at slot <;> try contradiction
      rename_i paid
      change ps[j]?.getD none = some z at slot
      obtain ⟨rfl,_⟩ := r.borrowed lt
      have tk := (fit.assigned z).mpr ⟨j,ref z,lin,paid,by simp [slots,slot],rfl⟩
      exact ⟨by rw [old z lt]; exact tk,(privateOf fit tk z rfl).2⟩
  · exact ⟨own z ⟨fresh,r.rep.bound⟩,r.freshRoot fresh⟩

-- The local bill and the caller's demand have separate roles. A can
-- exclude an arbitrary set of caller-owned addresses from all new edges.
def Local (A : Nat → Prop) (P : Scope) (t : Expr) (u : Uses)
    (h : Store) (m : Mem) (a : Rights) (g : List Value) (ps : List Ptr)
    (x : Value) (grant : Prop) (answer : E (Ptr × Store)) : Prop :=
  ∃ p s m' b, answer = .ok (p,s) ∧ Rep s x p ∧ Transition h m a s m' b ∧
    Allowed A p ∧ Available A s ∧ (grant → Private s b p) ∧
    ∀ j, used u j → P.consume t ≠ some j → Rep s (g[j]?.getD .absent) (ps[j]?.getD none)

theorem simulateOn {A : Nat → Prop} {n : Nat} {src : Root}
    (ad : Admit D S true t u) (perm : Permits P S)
    (last : ∀ j, P.names[j]? = some (.linear) → Last u j)
    (env : RepOn h g ps u) (fit : Layout P ps u h m a f) (back : Backed h m)
    (roots : ∀ j, used u j → Allowed A (ps[j]?.getD none)) (world : Available A h)
    (ev : evalAt n (project .absent (plan S.names.length u) g) c = .ok x)
    (origin : Origin n h (project none (plan S.names.length u) ps) c src) :
    Local A P t u h m a g ps x (allows P (delivered (P.consume t) c src))
      (execute (P.consume t) c (plan S.names.length u) ps n h) := by
  have base : Closed h := Cells.closed fit
  have fallback (skip : 3 ≤ n → destination (P.consume t) c = none) :
      Local A P t u h m a g ps x (allows P (delivered (P.consume t) c src))
        (Joint.run n (project none (plan S.names.length u) ps) c h) := by
    have projectedRoots : AllowedAll A (project none (plan S.names.length u) ps) := by
      rintro _ mem z rfl
      obtain ⟨j,d,e⟩ := projectedRoot mem
      exact roots j d z e
    obtain ⟨r,p,s,step,produced,avail⟩ :=
      realizeOn (env.project _) base back fit.valid ev projectedRoots world
    rw [step] at r
    obtain ⟨_,_,final,rights,done,rep,tr,grow,own,old⟩ := r.transition
    cases done
    refine ⟨p,s,final,rights,step,rep,tr,produced.1,avail,?_,
      fun j d _ => (env j d).keep grow⟩
    intro grant
    cases hit : destination (P.consume t) c with
    | none =>
      exact r.privateRoot fit own old (origin step ⟨fun _ _ => trivial,produced.2⟩)
        (by simpa [delivered,hit] using grant)
    | some i =>
      have lt : n < 3 := Nat.lt_of_not_ge fun ge => by rw [skip ge] at hit; contradiction
      obtain ⟨_,rfl⟩ := selected hit
      obtain rfl := smallSwap lt ev
      cases rep
      simp [Private]
  unfold execute
  cases hit : destination (P.consume t) c with
  | none => exact fallback fun _ => hit
  | some i =>
    obtain ⟨pick,rfl⟩ := selected hit
    match n with
    | 0 | 1 | 2 => exact fallback (by omega)
    | k+3 =>
      obtain ⟨atSlot,lin⟩ := Scope.consume_iff.mp (perm.pick pick)
      obtain ⟨w,part⟩ := ad.useSplit atSlot
      have paid : used u i := part.symm ▸ used.left (by simp [used,delta])
      have lt := (List.getElem?_eq_some_iff.mp lin).choose
      rw [evalSwap,projected,ite_eq_left lt,ite_eq_left paid] at ev
      cases ev
      have idle (grant : Prop) : Local A P t u h m a g ps .absent grant (.ok (none,h)) :=
        ⟨none,h,m,a,rfl,.absent,.refl back base,by simp [Allowed],world,
          by simp [Private],fun j d _ => env j d⟩
      have input := env i paid
      generalize val : g[i]?.getD .absent = v at input ⊢
      generalize slot : ps[i]?.getD none = p at input
      cases input with
      | absent => simp only [swapAt,slot,flipped]; exact idle _
      | fn load _ | node load _ =>
        simp [swapAt,slot,Joint.load,StateT.run,load,flipped]
        exact idle _
      | pair load left right =>
        obtain ⟨out,step,_,rep,rest,tr,layout,avail⟩ :=
          swapAt_safe t pick part last env fit back slot (.pair load left right)
        refine ⟨_,out,_,_,step,rep,tr,?_,avail world,
          fun _ => privateOf layout (by simp [renew,Research.Ownership.put]),?_⟩
        · rw [← slot]; exact roots i paid
        · intro j d ne
          apply rest j
          have diff : i ≠ j := by intro e; exact ne (e ▸ pick)
          simpa [part,used,plus,delta,diff,YutaUsage.Rig.za] using d

/-- One physical simulation, including the borrowed case. The value
environment is projected only in the proof. No alias test is performed. -/
theorem simulate (q : Issued D S t) (perm : Permits P S)
    (env : RepOn h g ps q.cost.den) (fit : Layout P ps q.cost.den h m a f)
    (back : Backed h m) {n : Nat}
    (ev : evalAt n (project .absent (plan S.names.length q.cost.den) g) c = .ok x) :
    Preserved h m a g ps q.remaining x
      (execute (P.consume t) c (plan S.names.length q.cost.den) ps n h) := by
  obtain ⟨p,out,final,b,step,rep,tr,_,_,_,rest⟩ :=
    simulateOn (A := fun _ => True) (src := .unknown) q.admit perm (fun _ l => linearLast q.budget (perm _ l))
      env fit back (fun _ _ _ _ => trivial) ⟨fun _ _ => trivial,fun _ _ _ _ _ => trivial⟩ ev
      (fun _ _ _ _ _ => trivial)
  refine ⟨p,out,final,b,step,rep,?_,tr⟩
  intro j d
  apply rest j (q.partition.symm ▸ d.right)
  intro pick
  exact d (by rw [q.remainingConsumed (show q.consume = some j from perm.pick pick)]; rfl)

/-- The checked bill determines the roots. Its term determines the
consumed slot, and its emitted instructions determine the value. -/
def runIssued (P : Scope) (q : Issued D S t) (live : List Bool) :=
  execute (P.consume t) (q.output.code live) (plan S.names.length q.cost.den)

/-- Without a grant the full prefix guarantee still holds, even when
the term consumes a linear name. The same proof also covers sharing. -/
theorem borrowed (q : Issued D S t) {live : List Bool} {n : Nat}
    (loan : P.consume t = none) (env : RepOn h g ps q.cost.den)
    (base : Closed h) (back : Backed h m) (ok : Valid m a f)
    (ev : evalAt n (project .absent (plan S.names.length q.cost.den) g)
      (q.output.code live) = .ok x) :
    Result h m a f x
      ((eval n (project none (plan S.names.length q.cost.den) ps) (q.output.code live)).run h)
      (runIssued P q live ps n h) := by
  have skip : destination none (q.output.code live) = none := by
    unfold destination
    split <;> simp
  unfold runIssued execute
  rw [loan,skip]
  exact realize (env.project _) base back ok ev

/-- Typed and emitted subterms share the closing substitution. No
exact budget for the subterm in isolation is required. -/
theorem typedEvaluation (ready : Yuta.Typing.Ready D.sig) {ty : Expr}
    (typed : Yuta.Typing.Types D.sig S.ctx (S.at_ t) ty) (ad : Admit D S true t u)
    {live : List Bool} {ρ : Yuta.Metatheory.Sub}
    (fr : Frame D true live g S ρ (Asked S t u))
    (emits : Emits D.sig S live t c) :
    let T := Yuta.Metatheory.run ρ (S.at_ t)
    let args := project .absent (plan S.names.length u) g
    ∃ w v, Star T w ∧ Compute.settled w = true ∧
      Yuta.Typing.Types D.sig [] w (Yuta.Metatheory.run ρ ty) ∧ Holds D true v T ∧
      (∀ l y, viewAt (families D.sig) l v = .ok y ↔ Yuta.Observation.payload (families D.sig) l w = .ok y) ∧
      ∃ n, ∀ k ≥ n, computeAt k T = .ok w ∧
        evalAt k args c = .ok v ∧
        ShortCircuit.evalAt k args c = .ok v := by
  have ty := Yuta.Typing.substitution ready.tidy typed fr.typed
  have ran := projectedRuns (R := reference) ready ty ad fr (runPlace ρ S.sub t).symm emits
  obtain ⟨v,w,hv,steps,normal,view,_,⟨l,ev⟩,n,endAt⟩ := ran.projections (Yuta.Typing.rawSN ready .nil ty)
  refine ⟨w,v,steps,normal,Yuta.Typing.multiType ready.tidy ty steps,hv,view,max n l,?_⟩
  intro k ge
  have done := ev k (Nat.le_trans (Nat.le_max_right _ _) ge)
  have fast := (ShortCircuit.simulate k k).1 _ _ v done
  exact ⟨endAt k (Nat.le_trans (Nat.le_max_left _ _) ge),done,
    fast.resolve_right (fun e => e.1 (Nat.le_refl k))⟩

/-- Any closing substitution is allowed. The same witness connects
kernel reduction, the value held by the machine and the physical result. -/
theorem preservation (ready : Yuta.Typing.Ready D.sig) (q : Issued D S t)
    {live : List Bool} {ρ : Yuta.Metatheory.Sub}
    (fr : Frame D true live g S ρ (Asked S t q.cost.den))
    (perm : Permits P S) (env : RepOn h g ps q.cost.den)
    (fit : Layout P ps q.cost.den h m a f) (back : Backed h m) :
    let T := Yuta.Metatheory.run ρ (S.at_ t)
    let args := project .absent (plan S.names.length q.cost.den) g
    ∃ w v, Star T w ∧ Compute.settled w = true ∧
      Yuta.Typing.Types D.sig [] w (Yuta.Metatheory.run ρ q.ty) ∧ Holds D true v T ∧
      (∀ l y, viewAt (families D.sig) l v = .ok y ↔ Yuta.Observation.payload (families D.sig) l w = .ok y) ∧
      ∃ n, ∀ k ≥ n, computeAt k T = .ok w ∧
        evalAt k args (q.output.code live) = .ok v ∧
        ShortCircuit.evalAt k args (q.output.code live) = .ok v ∧
        Preserved h m a g ps q.remaining v (runIssued P q live ps k h) := by
  obtain ⟨w,v,steps,normal,ty,hv,view,n,ev⟩ :=
    typedEvaluation ready q.typed q.admit fr (q.output.emits live)
  refine ⟨w,v,steps,normal,ty,hv,view,n,?_⟩
  intro k ge
  obtain ⟨endAt,done,fast⟩ := ev k ge
  exact ⟨endAt,done,fast,simulate q perm env fit back done⟩

open Research.Ownership (empty initial noneHeld)

/-- At the empty context all physical premises follow from the empty
store. The checker output alone suffices once the signature is ready. -/
theorem closedPreservation (ready : Yuta.Typing.Ready D.sig) (q : Issued D {} t) :
    ∃ w v, Star (({} : Scope).at_ t) w ∧ Yuta.Typing.Types D.sig [] w q.ty ∧
      Holds D true v (({} : Scope).at_ t) ∧
      ∃ n, ∀ k ≥ n, computeAt k (({} : Scope).at_ t) = .ok w ∧
        evalAt k [] (q.output.code []) = .ok v ∧
        Preserved #[] empty noneHeld [] [] q.remaining v
          (runIssued {} q [] [] k #[]) := by
  have fr : Frame D true [] [] {} .var (Asked {} t q.cost.den) := emptyFrame
  have fit : Layout {} [] q.cost.den #[] empty noneHeld noneHeld := by
    refine ⟨initial,?_,?_,?_,?_,?_,?_⟩
    · simp [IssuedMemory.Assigned,noneHeld,IssuedMemory.Holds]
    · simp [Regions.OK,Cells.graph]
    · simp [Cells.graph]
    · simp [slots]
    · simp [slots]
    · simp [Cells.graph]
  obtain ⟨w,v,p,_,ty,hv,_,n,ev⟩ := preservation ready q fr (fun _ e => e)
    (ManyFor.onUses .nil _) fit (by simp [Backed,BackedSize,empty])
  simp only [idRun,id_eq] at p ty hv ev
  exact ⟨w,v,p,ty,hv,n,fun k ge => ⟨(ev k ge).1,(ev k ge).2.1,(ev k ge).2.2.2⟩⟩

/-- Cached calls already carry the live slots. Preserve the de Bruijn
positions, including any trailing slots omitted by the sparse demand. -/
def rootPlan (n : Nat) (bits : List Bool) :=
  List.ofFn fun i : Fin n => if bits.getD i.val false then some i.val else none

variable {d : Surface.Kernel} {ty : Expr}

theorem rootPlan_eq (call : d.Call t) :
    rootPlan d.module.scope.names.length call.roots =
      plan d.module.scope.names.length call.issued.cost.den := by
  unfold rootPlan plan
  rw [call.paid]
  congr 1
  funext i
  have eq := Direct.demand_iff call.issued.cost i.val
  simp only [eq,Bridge.support,used,bne_iff_ne]

/-- Execute from a prepared call. No type checking or demand calculation
takes place here. The caller can withhold a physical grant. -/
def runCall (P : Scope) (call : d.Call t) :=
  execute (P.consume call.body) call.program (rootPlan d.module.scope.names.length call.roots)

theorem call_eq (call : d.Call t) :
    runCall P call = runIssued P call.issued (d.module.scope.names.map (·.live)) := by
  rw [runCall,rootPlan_eq]
  rfl

/-- The annotation accepted by the surface checker is preserved as well
as the inferred type. Both use the very same closing substitution. -/
theorem checkedCall {call : d.Call t} (compiled : d.compileCall t ty = some call)
    {ρ : Yuta.Metatheory.Sub}
    (fr : Frame d.fams true (d.module.scope.names.map (·.live)) g d.module.scope ρ
      (Asked d.module.scope call.body call.issued.cost.den))
    (perm : Permits P d.module.scope) (env : RepOn h g ps call.issued.cost.den)
    (fit : Layout P ps call.issued.cost.den h m a f) (back : Backed h m) :
    let T := Yuta.Metatheory.run ρ (d.module.scope.at_ (d.entry t))
    let args := project .absent (rootPlan d.module.scope.names.length call.roots) g
    ∃ w v, Star T w ∧ Compute.settled w = true ∧
      Yuta.Typing.Types d.fams.sig [] w (Yuta.Metatheory.run ρ (d.module.scope.at_ (d.entry ty))) ∧
      Holds d.fams true v T ∧
      (∀ l y, viewAt (families d.fams.sig) l v = .ok y ↔
        Yuta.Observation.payload (families d.fams.sig) l w = .ok y) ∧
      ∃ n, ∀ k ≥ n, computeAt k T = .ok w ∧
        ShortCircuit.evalAt k args call.program = .ok v ∧
        Preserved h m a g ps call.issued.remaining v (runCall P call ps k h) := by
  have ready := d.log.tabled.table.2.ready
  obtain ⟨_,ok⟩ := d.acceptedTerm ((d.compileCall_iff t ty).mp (by rw [compiled]; rfl))
  obtain ⟨w,v,steps,normal,_,hv,view,n,ev⟩ :=
    preservation ready call.issued fr perm env fit back
  rw [call.eq] at steps hv
  have typed := Yuta.Typing.multiType ready.tidy (Yuta.Typing.substitution ready.tidy ok.typed fr.typed) steps
  rw [call_eq,rootPlan_eq]
  exact ⟨w,v,steps,normal,typed,hv,view,n,fun k ge =>
    ⟨by simpa only [call.eq] using (ev k ge).1,(ev k ge).2.2⟩⟩

variable {ρ : Yuta.Metatheory.Sub} {live : List Bool} {motive body : Expr}

/-- A live direct split must find a real pair. The caller supplies no
address, shell, shape witness or proof about either field. -/
theorem splitValue {B : Type} {R : Execution B} {g : List (WithBody B)} (ready : Yuta.Typing.Ready D.sig)
    (ad : Admit D S true (.split (.var i) motive body) u)
    (fr : FrameFor R D true live g S ρ (Asked S (.split (.var i) motive body) u))
    (lt : i < S.names.length) :
    live[i]? = some true ∧ used u i ∧ ∃ l r x y, g[i]?.getD .absent = .pair l r x y := by
  obtain ⟨_,part⟩ := ad.useSplit (i := i) rfl
  have paid : used u i := part.symm ▸ used.left (by simp [used,delta])
  have ask : Asked S (.split (.var i) motive body) u i :=
    ⟨paid,readsSplit.mpr (.inl (readsVar.mpr rfl)),lt⟩
  refine ⟨(fr.slot i rfl ask).1,paid,?_⟩
  have read := List.getElem?_eq_getElem (fr.slot i rfl ask).2
  have val := fr.full _ _ rfl ask read
  rw [read] at ⊢
  cases ad with
  | useSplit tx _ _ _ _ _ =>
    have j := Yuta.Typing.substitution ready.tidy tx fr.typed
    dsimp only [Yuta.Typing.Accounting.act] at j
    rw [Scope.at_,place,runSigma] at j
    simp only [Option.getD_some] at ⊢
    generalize g[i]'((fr.slot i rfl ask).2) = v at val ⊢
    cases val with
    | type p h => exact (noType ready.tidy p h j (.refl _) rfl (by simp)).elim
    | node p =>
      obtain ⟨_,_,_,_,_,q⟩ := (Yuta.Typing.multiType ready.tidy j p).form
      cases Canonical.Join.head q rfl rfl
    | fn p =>
      rw [place] at p
      obtain ⟨_,_,q⟩ := (Yuta.Typing.multiType ready.tidy j p).form
      cases Canonical.Join.head q rfl rfl
    | pair => exact ⟨_,_,_,_,rfl⟩

open YutaUsage (Grant)
variable {b : Grant} {A B : Expr}

def swapTerm (i : Nat) (motive : Expr) (b c : Grant) (A B : Expr) : Expr :=
  .split (.var i) motive (.pack (.sigma b c A B) (.var 0) (.var 1))

theorem generatesSwap {α} {o : Emission.Ops α} {c : Grant} {out : α}
    (e : Generates o D.sig S live (swapTerm i motive b c A B) out)
    (on : live[i]? = some true) (l : b.live = true) (r : c.live = true) :
    out = o.split (o.var i) (o.pair true true (o.var 0) (o.var 1)) := by
  cases e with
  | unpack _ arg body =>
    cases arg
    cases body with
    | pack eq x y =>
      cases x
      cases y
      simp only [Scope.at_,Scope.bind,place] at eq
      obtain ⟨rfl,rfl,_,_⟩ := eq.sigma
      simp [on,l,r]

#print axioms borrowed
#print axioms Transition.trans
#print axioms Transition.frame
#print axioms preservation
#print axioms closedPreservation
#print axioms checkedCall
end AutoRegion.Joint
