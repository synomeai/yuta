import ClosureEntry

/-! Exact return permissions as propositions. No ticket map is executable. -/
namespace AutoRegion.Joint.Closure.IssuedRun
open Yuta.Term Yuta.Metatheory Yuta.Admission Surface.Machine
open Research.Ownership (Rights active noneHeld Join)
open IssuedMemory (Mem allows inheritMode)
open DirectHeap (Input)

variable {D : Fams} {S P : Scope} {u v : Uses} {g : List Value} {ps : List Ptr}
  {h s : Store} {m : Mem} {a f : Rights} {ρ : Sub} {live : List Bool}
  {z n : Nat} {c : Code} {x : Value}

/-- Move every local ticket to the frame without changing the logical
context, bill, environment, addresses, or even the backing memory. -/
theorem borrowAll (seed : Input D S P u g ps h m a f ρ live) :
    Input D S {} u g ps h m noneHeld (active m) ρ live := by
  have off : ∀ i : Nat, ({} : Scope).names[i]? ≠ some (.pass .linear) := by
    intro i; change ([] : List YutaUsage.Mode)[i]? ≠ _; simp
  refine ⟨seed.fr,fun i e => (off i e).elim,fun i e => (off i e).elim,seed.env,
    ⟨fun _ => .inl ⟨rfl,rfl⟩,?_,seed.fit.ok,seed.fit.stored,seed.fit.live,
      fun i _ e => (off i e).elim,?_⟩,seed.back⟩
  · intro i
    exact ⟨by rintro ⟨_,e⟩; contradiction,by rintro ⟨j,_,e,_⟩; exact (off j e).elim⟩
  · rintro _ _ _ _ _ ⟨j,_,e,_⟩; exact off j e

/-- Even a decision specialized to one derivation, value, address and
heap cannot recover ownership if the physical split is hidden. -/
theorem noUsageDecision (seed : Input D S P u g ps h m a f ρ live)
    (held : ∃ k, a z = some k) :
    ¬ ∃ answer : Prop, ∀ P' a' f', Input D S P' u g ps h m a' f' ρ live →
      (answer ↔ ∃ k, a' z = some k) := by
  rintro ⟨_,test⟩
  obtain ⟨_,bad⟩ := (test _ _ _ (borrowAll seed)).mp ((test _ _ _ seed).mpr held)
  contradiction

/-- A slot witness names a paid root, not an arbitrary old address. -/
def ExactRoot (P : Scope) (ps : List Ptr) (u : Uses) (h : Store) (a f : Rights) (z : Nat) : Root → Prop
  | .fresh => h.size ≤ z
  | .unknown => ∃ k, f z = some k
  | .slot i => P.names[i]? = some (.pass .linear) ∧ used u i ∧
      ps[i]?.getD none = some z ∧ ∃ k, a z = some k

/-- Apply first to the selected arm versus subject and recursive calls,
then to any enclosing split of the recursive calls. No other part of
the bill can consume the same input, including the continuation. -/
theorem ExactRoot.route {i : Nat} {left right : Uses}
    (root : ExactRoot P ps u h a f z (.slot i))
    (last : ∀ j, P.names[j]? = some (.pass .linear) → Last (plus u v) j)
    (part : Within (plus left right) u) :
    (v i).get 1 = .none ∧
      (((left i).get 1 = .once ∧ (right i).get 1 = .none) ∨
       ((left i).get 1 = .none ∧ (right i).get 1 = .once)) := by
  obtain ⟨lin,paid,_⟩ := root
  obtain ⟨one,unused⟩ := last i lin u v rfl paid
  exact ⟨unused,routeOnce (((part i 1).2 (by rw [one]; decide)).trans one)⟩

/-- The paying slot is unique even if the environment contains aliases
at other, unused indices. -/
theorem ExactRoot.uniqueSlot {i j : Nat}
    (fit : Layout P ps (plus u v) h m a f)
    (first : ExactRoot P ps u h a f z (.slot i))
    (second : ExactRoot P ps u h a f z (.slot j)) : i = j := by
  obtain ⟨_,di,pi,_⟩ := first
  obtain ⟨lin,dj,pj,_⟩ := second
  exact fit.privateRoot j (ref z) lin dj.left (by simp [slots,pj])
    i (ref z) di.left (by simp [slots,pi]) rfl

private theorem classify (fit : Layout P ps u h m a f) (back : Backed h m)
    (perm : IssuedMemory.Permits P S)
    (hit : Joint.run n (project none (plan S.names.length u) ps) c h = .ok (some z,s)) :
    ∃ r, ExactRoot P ps u h a f z r ∧ (allows P r ↔ f z = none) ∧
      Origin n h (project none (plan S.names.length u) ps) c r := by
  cases localTk : a z with
  | some k =>
    obtain ⟨i,p,lin,paid,slot,eq⟩ := (fit.assigned z).mp ⟨k,localTk⟩
    have inside := (List.getElem?_eq_some_iff.mp (perm i lin)).choose
    unfold slots at slot
    obtain ⟨j,ptr,rfl⟩ := Option.map_eq_some_iff.mp slot
    change j = z at eq
    subst j
    refine ⟨.slot i,⟨lin,paid,ptr,k,localTk⟩,by simp [allows,lin,(Join.exclusive fit.valid localTk).1],?_⟩
    intro q out e _
    rw [hit] at e; cases e
    intro i he _; cases he
    simp [projected,inside,paid,ptr]
  | none =>
    cases frameTk : f z with
    | some k => exact ⟨.unknown,⟨k,frameTk⟩,by simp [allows],fun _ _ _ _ _ => trivial⟩
    | none =>
      have bound : h.size ≤ z := by
        apply Nat.le_of_not_lt
        intro lt
        have present : active m z = some (m z).gen := by
          unfold active; rw [back z, ite_eq_left lt]; rfl
        rcases fit.valid z with ⟨_,bad⟩|⟨_,bad⟩ <;> simp [localTk,frameTk,present] at bad
      refine ⟨.fresh,bound,by simp [allows],?_⟩
      intro q out e _
      rw [hit] at e; cases e
      intro i he lt; cases he
      exact Nat.not_lt.mpr bound lt

/-- For the actual recursive answer the continuation cannot hold a ticket
on the result. The caller's external frame is the only possible blocker. -/
theorem exactElim {key rs motive bs subject} {mode : YutaUsage.Mode} {ty : Expr}
    (seed : Input D S P (plus u v) g ps h m a f ρ live)
    (ad : Admit D S true (.elim key rs motive bs subject) u)
    (em : Emits D.sig S live (.elim key rs motive bs subject) c)
    {entry : Entry}
    (impl : Realizes P (.elim key rs motive bs subject) S.names.length u c entry)
    (ready : Yuta.Typing.Ready D.sig)
    (typed : Yuta.Typing.Types D.sig S.ctx (S.at_ (.elim key rs motive bs subject)) ty)
    (head : YutaUsage.Fits mode 1) :
    ∃ x p s, Holds D true x (Yuta.Metatheory.run ρ (S.at_ (.elim key rs motive bs subject))) ∧
      Gives (entry.runAt ps (h.map pack)) (p,s.map pack) ∧ Rep s x p ∧
      ∀ z, p = some z → ∃ r m' total own rest frame,
      ExactRoot P ps u h a f z r ∧
      Transition h m a s m' total ∧ Join own rest total ∧ Join rest f frame ∧
      Input D (S.put mode (S.at_ (.elim key rs motive bs subject)))
        (P.bind ⟨inheritMode P mode r,ty⟩) (push 1 v) (x::g) (some z::ps)
        s m' own frame ρ (mode.live::live) ∧
      ((∃ k, own z = some k) ↔ mode = .pass .linear ∧ f z = none) ∧
      ∃ n w, Discriminant n (project .absent (plan S.names.length u) g) rs c w ∧
        Earlier h (project none (plan S.names.length u) ps) rs bs w (some z) := by
  obtain ⟨src,_,rfl⟩ := impl
  obtain ⟨_,val,_,_,_,holds,_,_,given,_,_,fuel,evals⟩ :=
    preserveAll ready typed ad em
      (seed.fr.use id fun _ _ e => e.elim (fun z => used.left z.1) used.right)
      seed.perm seed.last head
  let depth := max fuel 3
  have ev := (evals depth (Nat.le_max_left _ _)).2.1
  have plain : destination (P.consume (.elim key rs motive bs subject)) c = none := by
    cases em; rfl
  obtain ⟨mine,kept,fl,fr,j,jl,_,left,right⟩ :=
    seed.fit.separate (u := u) (v := v) rfl seed.last
  have env := (RepOn.split.mp seed.env).1.project S.names.length
  have roots : AllowedAll (fun i => kept i = none) (project none (plan S.names.length u) ps) := by
    rintro _ mem i rfl
    obtain ⟨l,d,e⟩ := projectedRoot mem
    exact outsideRoots seed.fit right seed.last l d i e
  obtain ⟨res,p,out,hit,prod,_⟩ :=
    realizeOn env (layoutClosed left) seed.back left.valid ev roots (Layout.available right seed.back)
  have run : Joint.execute (P.consume (.elim key rs motive bs subject)) c
      (plan S.names.length u) ps depth h = .ok (p,out) := by
    unfold Joint.execute
    rw [plain]
    exact hit
  obtain ⟨w,disc,path⟩ := branchSources env em ev
  refine ⟨val,p,out,holds,make_ok (root := src) (Nat.le_max_right _ _)
    (consumedPaid seed ad em) run,?_,?_⟩
  · rw [hit] at res
    obtain ⟨_,_,_,_,ok,rep,_⟩ := res.transition (layoutClosed left)
    cases ok; exact rep
  intro z eqp
  subst p
  have free : kept z = none := prod.1 z rfl
  have eq : mine z = a z := by
    rcases j z with ⟨e,k⟩|⟨_,k⟩
    · exact e.trans (free.symm.trans k)
    · exact k
  have feq : fl z = f z := by
    rcases jl z with ⟨_,e⟩|⟨e,k⟩
    · exact e.symm
    · exact k.symm.trans (free.trans e.symm)
  obtain ⟨r,kind,allowed,origin⟩ := classify left seed.back seed.perm hit
  have ret := layoutFrom ad origin seed.perm seed.last seed.env seed.fit seed.back head ty ev
  simp only [receive,delivered,plain,Option.elim_none,Joint.execute,hit] at ret
  obtain ⟨_,_,_,_,_,_,_,done,_,reps,tr,j1,j2,lay⟩ := ret
  cases done
  refine ⟨r,_,_,_,_,_,?_,tr,j1,j2,?_,?_,depth,w,disc,path hit⟩
  · cases r <;> simpa only [ExactRoot,eq,feq] using kind
  · exact ⟨given,resultPermits seed.perm,lastNext seed.last head,reps,lay,tr.backed⟩
  · rw [Layout.resultTicket lay,allowed,feq]

#print axioms ExactRoot.route
#print axioms ExactRoot.uniqueSlot
#print axioms noUsageDecision
#print axioms exactElim
end AutoRegion.Joint.Closure.IssuedRun
