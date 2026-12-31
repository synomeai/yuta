import JointLayout
import ClosureInduction

/-! The same eliminator selects a method and the continuation of its result.
Only the latter depends on the physical permissions of the caller. -/
namespace AutoRegion.Joint
open Yuta.Term Yuta.Metatheory Yuta.Admission Surface.Machine
open IssuedMemory (Mem Permits inheritMode)
open Research.Ownership (Rights)
open YutaUsage (Mode)

variable {D : Fams} {S P : Scope} {key : String} {rs : Routes} {motive subject : Expr}
  {bs : List Expr} {live : List Bool} {g : List Value} {ps : List Ptr} {h : Store}
  {cs : List Code} {c : Code} {n : Nat} {v : Value} {p : Ptr}

def exitRoot (roots : List Root) : Option Nat → Root
  | some j => roots[j]?.getD .unknown
  | none => .unknown

/-- Use the ordinary load and dispatch once. The continuation receives
the same trimmed region as an unspecialized return. -/
def runWith {α : Type} (fuel : Nat) (ps : List Ptr) (c : Code) (h : Store)
    (k : Option Nat → Ptr → Store → E α) : E α := do
  match fuel,c with
  | n+2,.elim rs cs x =>
    let (p,s) ← (eval (n+1) ps x).run h
    let (b,z) ← (load p).run s
    withArm (eval n) (dispatch n ps rs cs) ps rs cs (fun j work => do
      let (q,out) ← work.run z
      k j q (trim h q out)) b
  | _,_ =>
    let (p,s) ← Joint.run fuel ps c h
    k none p s

private theorem armChoice {d σ l}
    (env : Many h g ps) (rep : Rep h v p) (len : cs.length = bs.length)
    (arms : ∀ (i : Nat) b c, bs[i]? = some b → cs[i]? = some c → Emits d σ l b c)
    (rs : Routes) (n : Nat) :
    ∃ box j work, (load p).run h = .ok (box,h) ∧
      (∀ (α : Type) (k : Option Nat → Run Ptr → α),
        withArm (eval n) (dispatch n ps rs cs) ps rs cs k box = k j work) ∧
      (match j with
        | none => work = pure none
        | some i => ∃ arm bits, bs[i]? = some arm ∧ rs[i]? = some bits) ∧
      Sim (fun _ => True)
        (Tracks h ps (exitRoot (Root.exits (.elim key rs motive bs subject)) j)) h Rep
        (dispatchAt (n+1) g rs cs v) work := by
  have idle : Sim (fun _ => True) (Tracks h ps .unknown) h Rep (pure .absent) (pure none) :=
    Sim.ret RepFor.absent (fun _ _ _ => trivial)
  have read {i : Nat} {b : Box} (e : h[i]? = some b) :
      (load (some i)).run h = .ok (some b,h) := by simp [StateT.run,load,e]
  rw [dispatchAt,dispatchWith.eq_def]
  cases rep with
  | absent => exact ⟨none,none,pure none,rfl,fun _ _ => rfl,rfl,idle⟩
  | fn e _ _ | pair e _ _ =>
    exact ⟨_,none,pure none,read e,fun _ _ => rfl,rfl,idle⟩
  | @node i vs qs name j e m =>
    have loadEq := read e
    cases route : rs[j]? with
    | none =>
      refine ⟨_,none,pure none,loadEq,by simp [withArm,Eval.select,route],rfl,?_⟩
      simp only [Eval.select,route]; exact idle
    | some bits =>
      cases tag : cs[j]? with
      | none =>
        refine ⟨_,none,pure none,loadEq,by simp [withArm,Eval.select,route,tag],rfl,?_⟩
        simp only [Eval.select,route,tag]; exact idle
      | some arm =>
        have lt := (List.getElem?_eq_some_iff.mp tag).choose
        have pick := List.getElem?_eq_getElem (l := bs) (i := j) (by omega)
        have sim := armSim (A := fun _ => True) env (fun _ _ _ _ => trivial) m
          (fun _ _ _ _ => trivial) (arms j _ _ pick tag) bits rs cs n
        refine ⟨_,some j,Eval.applyArm (eval n ps)
          (Val.strictFields (applyFn (eval n)) (dispatch n ps rs cs)) arm qs bits,loadEq,?_,?_,?_⟩
        · intro α k
          simp only [withArm,Eval.select,route,tag]
        · exact ⟨_,_,pick,route⟩
        · simp only [Eval.select,exitRoot,Root.exits,List.getElem?_zipWith,route,pick,tag,Option.getD_some]
          exact sim.weaken fun _ out => out.2

/-- A proof witness for a control-flow edge. It never becomes part of the answer. -/
def Follows (fuel : Nat) (ps : List Ptr) (c : Code) (h : Store) (j : Option Nat) :=
  ∀ (α : Type) (k : Option Nat → Ptr → Store → E α),
    runWith fuel ps c h k = (Joint.run fuel ps c h >>= fun (q,s) => k j q s)

theorem branchOrigin {d σ l}
    (env : Many h g ps) (em : Emits d σ l (.elim key rs motive bs subject) c)
    (ev : evalAt (n+2) g c = .ok v) :
    ∃ j, Follows (n+2) ps c h j ∧
      (match j with
        | none => v = .absent
        | some i => ∃ arm bits, bs[i]? = some arm ∧ rs[i]? = some bits) ∧
      ∀ {q s}, Joint.run (n+2) ps c h = .ok (q,s) →
        Tracks h ps (exitRoot (Root.exits (.elim key rs motive bs subject)) j) q := by
  cases em with
  | elim len arms arg =>
    rename_i cs x
    dsimp only [Native.instructions]
    rw [evalAt,evalWith.eq_def] at ev
    obtain ⟨w,subj,result⟩ := bindOK.mp ev
    have ok : Available (fun _ => True) h := ⟨fun _ _ => trivial,fun _ _ _ _ _ => trivial⟩
    obtain ⟨p,s,step,grow,rep,_,world⟩ := (joint (n+1)).1 env
      (fun _ _ _ _ => trivial) _ w subj ok
    obtain ⟨box,j,work,read,choose,selected,sim⟩ :=
      armChoice (key := key) (motive := motive) (subject := subject) (env.keep grow) rep len arms rs n
    obtain ⟨q,z,done,_,val,track,_⟩ := sim v result world
    have plain : (eval (n+2) ps (.elim rs cs x)).run h = .ok (q,z) := by
      rw [eval.eq_def]
      change ((eval (n+1) ps x) >>= dispatch (n+1) ps rs cs).run h = _
      rw [StateT.run_bind,step]
      change (dispatch (n+1) ps rs cs p).run s = _
      rw [dispatch.eq_def,StateT.run_bind,read]
      simp only [Bind.bind,Except.bind,choose,done]
    refine ⟨j,?_,?_,?_⟩
    · intro α k
      unfold Joint.run
      rw [plain,runWith,step]
      simp only [Bind.bind,Except.bind,read,choose,done]
      rfl
    · cases j with
      | some => exact selected
      | none =>
        change work = pure none at selected
        rw [selected] at done
        cases done; cases val; rfl
    · intro p out hit
      unfold Joint.run at hit
      rw [plain] at hit
      cases hit
      exact fun i eq lt => track i eq (Nat.lt_of_lt_of_le lt grow.size)

/-- The selected arm and recursive calls preserve the original checked
bill on both channels at every exact grade. -/
theorem selectedWithin {D S live key p m bs x u arm} {j : Nat}
    (ad : Admit D S live (.elim key p m bs x) u) (pick : bs[j]? = some arm) :
    ∃ w v k ms, Admit D S live x w ∧ Admit D S live arm v ∧ u = plus w k ∧
      Yuta.Metatheory.Pays ms v k ∧ Within (plus v (plus w (Yuta.Metatheory.calls k ms))) u := by
  cases ad with
  | useElim _ lp lb _ subj arms =>
    have lt := (List.getElem?_eq_some_iff.mp pick).choose
    obtain ⟨v,ms,ha,pay⟩ := armPayment arms (fun _ h => (spentBill _).pays h)
      (List.mem_of_getElem? (zipAt (i := j) (List.getElem?_eq_getElem (by simp; omega))
        (zipAt (List.getElem?_eq_getElem (by omega)) pick)))
    exact ⟨_,v,_,ms,subj,ha,rfl,pay,withinCharge pay _⟩

/-- Build the continuations before running the scrutinee. The lookup uses
only its ordinary tag. The original modes of the logical scope are unchanged. -/
def specialize {α : Type} (P : Scope) (roots : List Root) (b : Binder)
    (k : Scope → Ptr → Store → E α) : Option Nat → Ptr → Store → E α :=
  let next := fun r => k (P.bind ⟨inheritMode P b.mode r,b.ty⟩)
  let exits := roots.map next
  let fallback := next .unknown
  fun j => (j.bind fun i => exits[i]?).getD fallback

theorem specialize_eq {α : Type} (roots : List Root) (b : Binder)
    (k : Scope → Ptr → Store → E α) (j : Option Nat) :
    specialize P roots b k j = k (P.bind ⟨inheritMode P b.mode (exitRoot roots j),b.ty⟩) := by
  cases j with
  | none => rfl
  | some i =>
    simp only [specialize,exitRoot,Option.bind_some,List.getElem?_map]
    cases roots[i]? <;> rfl

variable {ρ : Yuta.Metatheory.Sub} {m : Mem} {a f : Rights} {mode : Mode} {d : YutaUsage.D}

/-- A selected method, subject and recursive hypotheses share the original
bill. There is no sum over mutually exclusive alternatives. -/
def Selected (D : Fams) (S : Scope) (subject : Expr) (rs : Routes) (bs : List Expr)
    (u : Uses) (roots : List Root) (x : Value) : Option Nat → Prop
  | none => x = .absent
  | some i => ∃ arm bits w v k ms, bs[i]? = some arm ∧ rs[i]? = some bits ∧
      roots[i]? = some (Root.after (Root.arity bits) arm) ∧
      Admit D S true subject w ∧ Admit D S true arm v ∧ u = plus w k ∧
      Yuta.Metatheory.Pays ms v k ∧ Within (plus v (plus w (Yuta.Metatheory.calls k ms))) u

/-- The type checker supplies all the exit roots. A single witness chooses
both the post-layout of the ordinary machine and the actual continuation.
Neither a post-layout nor a choice of branch is an input. -/
theorem issuedBranches (ready : Yuta.Typing.Ready D.sig)
    (q : Issued D S (.elim key rs motive bs subject))
    (fr : Frame D true live g S ρ (Asked S (.elim key rs motive bs subject) q.cost.den))
    (perm : Permits P S) (env : RepOn h g ps q.cost.den)
    (fit : Layout P ps q.cost.den h m a f) (back : Backed h m)
    (head : YutaUsage.Fits mode d) :
    let t := Expr.elim key rs motive bs subject
    let inputs := project none (plan S.names.length q.cost.den) ps
    let out := q.output
    ∃ x, Holds D true x (Yuta.Metatheory.run ρ (S.at_ t)) ∧ ∃ n, ∀ fuel ≥ n, ∃ j,
      let next := P.bind ⟨inheritMode P mode (exitRoot out.exits j),q.ty⟩
      let answer := runIssued P q live ps fuel h
      Selected D S subject rs bs q.cost.den out.exits x j ∧
      (∃ v, Discriminant fuel (project Value.absent (plan S.names.length q.cost.den) g) rs (out.code live) v ∧
        ∀ {p out}, answer = .ok (p,out) → Earlier h inputs rs bs v p) ∧
      Permits next (S.bind ⟨mode,q.ty⟩) ∧
      (∀ i, next.names[i]? = some (.pass .linear) → Last (Yuta.Metatheory.push d zero) i) ∧
      Returned next ps g zero h m a f d x answer ∧
      ∀ (α : Type) (k : Scope → Ptr → Store → E α),
        runWith fuel inputs (out.code live) h (specialize P out.exits ⟨mode,q.ty⟩ k) =
          (answer >>= fun (p,s) => k next p s) := by
  have em := q.output.emits live
  obtain ⟨_,x,_,_,_,hv,_,n,ev⟩ := typedEvaluation ready q.typed q.admit fr em
  have last : ∀ i, P.names[i]? = some (.pass .linear) → Last (plus q.cost.den zero) i := by
    rw [plusZero]; exact fun _ l => linearLast q.budget (perm _ l)
  refine ⟨x,hv,n+2,?_⟩
  rintro (_|_|fuel) ge <;> try omega
  have value := (ev (fuel+2) (by omega)).2.1
  obtain ⟨j,follow,pick,src⟩ := branchOrigin (env.project _) em value
  obtain ⟨val,discr,path⟩ := branchSources (env.project _) em value
  rw [← q.output.exits_eq] at src
  have ret := layoutFrom (src := exitRoot q.output.exits j) q.admit (fun hit _ => src hit) perm last
    (by rw [plusZero]; exact env) (by rw [plusZero]; exact fit) back head q.ty value
  have plain : destination (P.consume (.elim key rs motive bs subject)) (q.output.code live) = none := by
    generalize q.output.code live = ins at em ⊢
    cases em; rfl
  refine ⟨j,?_,⟨val,discr,?_⟩,resultPermits perm,lastNext last head,?_,?_⟩
  · cases j with
    | none => exact pick
    | some i =>
      obtain ⟨arm,bits,tag,route⟩ := pick
      obtain ⟨w,v,k,ms,subj,ad,eq,pay,le⟩ := selectedWithin q.admit tag
      exact ⟨arm,bits,w,v,k,ms,tag,route,by
        simp only [q.output.exits_eq,Root.exits,List.getElem?_zipWith,tag,route],
        subj,ad,eq,pay,le⟩
  · unfold runIssued execute
    rw [plain]
    exact fun hit => path hit
  · simp only [receive,delivered,plain,Option.elim_none] at ret
    exact ret
  · intro α k
    rw [follow,specialize_eq]
    unfold runIssued execute
    rw [plain]

/-- Translate the callee's parameter back to the caller's slot. A captured
slot is still referenced by the stored closure, even when used once. -/
def callerRoot (arg : Nat) : Root → Root
  | .slot 0 => .slot arg
  | .slot (_+1) => .unknown
  | r => r

theorem Tracks.caller {r : Root} {captures : List Ptr} (arg : Nat)
    (src : Tracks h (ps[arg]?.getD none :: captures) r p) :
    Tracks h ps (callerRoot arg r) p := by
  cases r with
  | slot i => cases i with
    | zero => exact src
    | succ => exact fun _ _ _ => trivial
  | fresh | unknown => exact src

/-- Enter the stored function using the existing closure load. -/
def invokeWith {α : Type} (n : Nat) (ps : List Ptr) (fn arg : Nat) (h : Store)
    (k : Option Nat → Ptr → Store → E α) : E α := do
  match (← (load (ps[fn]?.getD none)).run h).1 with
  | some (.fn captures body) => runWith n (ps[arg]?.getD none :: captures) body h k
  | _ => k none none h

private theorem storedOrigin {fn arg : Nat} {captures : List Value} {d σ l}
    (env : Many h g ps) (known : g[fn]?.getD .absent = .fn captures c)
    (em : Emits d σ l (.elim key rs motive bs subject) c)
    (ev : evalAt (n+3) g (.call (.slot fn) (.slot arg)) = .ok v) :
    let call := Code.call (.slot fn) (.slot arg)
    let roots := (Root.exits (.elim key rs motive bs subject)).map (callerRoot arg)
    ∃ j, Origin (n+3) h ps call (exitRoot roots j) ∧
      ∀ (α : Type) (k : Option Nat → Ptr → Store → E α),
        invokeWith (n+2) ps fn arg h k =
          (Joint.run (n+3) ps call h >>= fun (p,s) => k j p s) := by
  change enter (evalAt (n+2)) (g[fn]?.getD .absent) (g[arg]?.getD .absent) = .ok v at ev
  rw [known] at ev
  have fnRep := env.slot fn
  rw [known] at fnRep
  generalize hit : ps[fn]?.getD none = addr at fnRep
  cases fnRep with
  | fn read _valid args =>
    rename_i i saved
    obtain ⟨j,follow,_,track⟩ := branchOrigin (n := n) (.cons (env.slot arg) args) em ev
    have loaded : (load (ps[fn]?.getD none)).run h = .ok (some (.fn saved c),h) := by
      simp [hit,load,StateT.run,read]
    have eq : Joint.run (n+3) ps (.call (.slot fn) (.slot arg)) h =
        Joint.run (n+2) (ps[arg]?.getD none :: saved) c h := by
      have step : (eval (n+3) ps (.call (.slot fn) (.slot arg))).run h =
          (eval (n+2) (ps[arg]?.getD none :: saved) c).run h := by
        change (applyFn (eval (n+2)) (ps[fn]?.getD none) (ps[arg]?.getD none)).run h = _
        unfold applyFn
        rw [StateT.run_bind,loaded]
        rfl
      unfold Joint.run
      rw [step]
    refine ⟨j,?_,?_⟩
    · intro p out answer _
      rw [eq] at answer
      have src := (track answer).caller arg (ps := ps)
      cases j with
      | none => exact src
      | some i =>
        simp only [exitRoot,List.getElem?_map] at src ⊢
        generalize (Root.exits (.elim key rs motive bs subject))[i]? = y at src ⊢
        cases y <;> exact src
    · intro α k
      rw [eq,invokeWith,loaded]
      exact follow α k

/-- A checked call through two slots. Only the callee's emission needs
to be linked. Its captures need no exclusive authority. -/
theorem issuedStored {fn arg : Nat} {captures : List Value} {sig σ calls b ty l}
    (ready : Yuta.Typing.Ready D.sig) (q : Issued D S (.app (.var fn) (.var arg)))
    (code : q.output.code live = .call (.slot fn) (.slot arg))
    (impl : Surface.Machine.Direct.Output sig σ
      (.lam calls b ty (.elim key rs motive bs subject)))
    (body : impl.code l = .fn c)
    (known : (project .absent (plan S.names.length q.cost.den) g)[fn]?.getD .absent = .fn captures c)
    (fr : Frame D true live g S ρ (Asked S (.app (.var fn) (.var arg)) q.cost.den))
    (perm : Permits P S) (env : RepOn h g ps q.cost.den)
    (fit : Layout P ps q.cost.den h m a f) (back : Backed h m)
    (head : YutaUsage.Fits mode d) :
    let inputs := project none (plan S.names.length q.cost.den) ps
    let roots := impl.exits.map (callerRoot arg)
    ∃ x, Holds D true x (Yuta.Metatheory.run ρ (S.at_ (.app (.var fn) (.var arg)))) ∧
      ∃ n, ∀ fuel ≥ n, ∃ j,
        let next := P.bind ⟨inheritMode P mode (exitRoot roots j),q.ty⟩
        let answer := runIssued P q live ps (fuel+1) h
        Returned next ps g zero h m a f d x answer ∧
        ∀ (α : Type) (k : Scope → Ptr → Store → E α),
          invokeWith fuel inputs fn arg h (specialize P roots ⟨mode,q.ty⟩ k) =
            (answer >>= fun (p,s) => k next p s) := by
  have em := impl.emits l
  rw [body] at em
  cases em with
  | lam arm =>
    obtain ⟨_,x,_,_,_,hv,_,n,ev⟩ :=
      typedEvaluation ready q.typed q.admit fr (q.output.emits live)
    refine ⟨x,hv,n+2,?_⟩
    rintro (_|_|fuel) ge <;> try omega
    have value := (ev (fuel+3) (by omega)).2.1
    rw [code] at value
    obtain ⟨j,src,follow⟩ := storedOrigin (env.project _) known arm value
    have exits : impl.exits = Root.exits (.elim key rs motive bs subject) := impl.exits_eq
    rw [← exits] at src
    have last : ∀ i, P.names[i]? = some (.pass .linear) → Last (plus q.cost.den zero) i := by
      rw [plusZero]; exact fun _ l => linearLast q.budget (perm _ l)
    have ret := layoutFrom q.admit src perm last (by rw [plusZero]; exact env)
      (by rw [plusZero]; exact fit) back head q.ty value
    refine ⟨j,?_,?_⟩
    · unfold runIssued
      rw [code]
      exact ret
    · intro α k
      unfold runIssued
      rw [code,follow,specialize_eq]
      rfl

private theorem inheritSlot (P P' : Scope) (m : Mode) (i i' : Nat) :
    inheritMode P' m (.slot i') = inheritMode P m (.slot i) ↔
      m = .pass .linear → (P'.names[i']? = some (.pass .linear) ↔
                           P.names[i]? = some (.pass .linear)) := by
  by_cases e : m = .pass .linear
  · subst m
    by_cases a : P.names[i]? = some (.pass .linear) <;>
      by_cases b : P'.names[i']? = some (.pass .linear) <;>
      simp [inheritMode,IssuedMemory.allows,a,b]
  · simp [inheritMode,e]

/-- Exactly the permission tested by a return matters. There is no
requirement on unused slots, new allocations or borrowed results. -/
theorem inherit_rename_iff (P P' : Scope) (r : Ren) (m : Mode) (q : Root) :
    inheritMode P' m (q.rename r) = inheritMode P m q ↔
      ∀ i, m = .pass .linear → q = .slot i →
        (P'.names[r.to i]? = some (.pass .linear) ↔ P.names[i]? = some (.pass .linear)) := by
  cases q with
  | slot i => simp only [Root.rename,inheritSlot,Root.slot.injEq]; grind
  | _ => simp [Root.rename,inheritMode,IssuedMemory.allows]

private theorem exitMap (f : Root → Root) (xs : List Root) (j : Option Nat)
    (h : f .unknown = .unknown) : exitRoot (xs.map f) j = f (exitRoot xs j) := by
  cases j with
  | none => exact h.symm
  | some j => simp only [exitRoot,List.getElem?_map]; cases xs[j]? <;> first | rfl | exact h.symm

/-- Returning a newly constructed box or an unknown root needs no
permission comparison. A partially applied function is included. -/
theorem issuedReturn_iff {r : Ren} {S' P' : Scope} {t : Expr}
    {a : Issued D S t} {b : Issued D S' (Yuta.Metatheory.run r.sub t)}
    (moved : Issued.Transports r a b) (m : Mode) (n : Nat) :
    inheritMode P' m (Direct.result b.output.head n) =
      inheritMode P m (Direct.result a.output.head n) ↔
      ∀ i, m = .pass .linear → Direct.result a.output.head n = .slot i →
        (P'.names[r.to i]? = some (.pass .linear) ↔ P.names[i]? = some (.pass .linear)) := by
  rw [moved.2.2.2.1,inherit_rename_iff]

/-- The decision made by specialize commutes at every branch, including
an absent or out-of-range tag. -/
theorem issuedBranch_iff {r : Ren} {S' P' : Scope} {t : Expr}
    {a : Issued D S t} {b : Issued D S' (Yuta.Metatheory.run r.sub t)}
    (moved : Issued.Transports r a b) (m : Mode) (j : Option Nat) :
    inheritMode P' m (exitRoot b.output.exits j) = inheritMode P m (exitRoot a.output.exits j) ↔
      ∀ i, m = .pass .linear → exitRoot a.output.exits j = .slot i →
        (P'.names[(Root.inside r t).to i]? = some (.pass .linear) ↔
         P.names[i]? = some (.pass .linear)) := by
  rw [moved.2.2.2.2,exitMap (Root.rename _) _ _ rfl,inherit_rename_iff]

/-- The callee and the caller can be relocated independently. Stored
captures are borrowed. Only a return of the argument can require agreement. -/
theorem storedBranch_iff {r : Ren} {S' P' : Scope} {i : Item} {a b : EntryCode}
    {calls bind ty} (body : i.body = some (.lam calls bind ty (.elim key rs motive bs subject)))
    (before : EntryCode.Valid D S i a) (after : EntryCode.Valid D S' (i.rename r) b)
    (arg arg' : Nat) (m : Mode) (j : Option Nat) :
    inheritMode P' m (exitRoot (b.exits.map (callerRoot arg')) j) =
      inheritMode P m (exitRoot (a.exits.map (callerRoot arg)) j) ↔
      m = .pass .linear → exitRoot a.exits j = .slot 0 →
        (P'.names[arg']? = some (.pass .linear) ↔ P.names[arg]? = some (.pass .linear)) := by
  have x := (before _ body).2.2.2.1
  have y := (after (Yuta.Metatheory.run r.sub (.lam calls bind ty (.elim key rs motive bs subject)))
    (by simp only [Item.rename,body,Option.map_some])).2.2.2.1
  rw [Root.exitsRename,← x] at y
  rw [y,exitMap (callerRoot _) _ _ rfl,exitMap (callerRoot _) _ _ rfl,
    exitMap (Root.rename _) _ _ rfl]
  cases exitRoot a.exits j with
  | slot k =>
    cases k with
    | zero => simpa only [forall_const,Root.inside,Root.rename,Ren.up,callerRoot] using inheritSlot P P' m arg arg'
    | succ => simp [Root.inside,Root.rename,Ren.up,callerRoot,inheritMode,IssuedMemory.allows]
  | _ => simp [Root.rename,callerRoot,inheritMode,IssuedMemory.allows]

#print axioms issuedReturn_iff
#print axioms issuedBranch_iff
#print axioms storedBranch_iff

#print axioms branchOrigin
#print axioms issuedBranches
#print axioms issuedStored
end AutoRegion.Joint
