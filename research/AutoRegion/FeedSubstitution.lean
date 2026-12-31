import ClosureEntry

/-! Substitute origins in the same order as the physical fields. Recursive
answers live in the caller's scope, even under earlier formal arguments. -/
namespace AutoRegion.Joint.Closure.IssuedRun.Route
open Yuta.Term Surface.Machine

open Yuta.Admission
variable {ps : List Ptr} {h : Store} {g : List Value} {rs : Yuta.Metatheory.Routes}
  {bs : List Expr} {cs : List Code} {x : Value} {r : Root}

/-- Proof of the selected path. Unused subtrees need no provenance. -/
inductive Path (rs : Yuta.Metatheory.Routes) (bs : List Expr) : Value → Root → Prop where
  | skip {v} : Path rs bs v .unknown
  | arm {key j vs t} (rows : List (Root × Bool))
      (route : rs[j]? = some (rows.map Prod.snd)) (tag : bs[j]? = some t)
      (children : ∀ v r, (v,r,true) ∈ vs.zip rows → Path rs bs v r) :
      Path rs bs (.node key j vs)
        (substitute id rows (under (Root.arity (rows.map Prod.snd)) t))

theorem Path.forward {key j vs t} (before after : List (Root × Bool))
    (route : rs[j]? = some ((before ++ (r,true)::after).map Prod.snd)) (tag : bs[j]? = some t)
    (pick : under (Root.arity ((before ++ (r,true)::after).map Prod.snd)) t =
      .slot (Root.arity (after.map Prod.snd)))
    (children : ∀ v s, (v,s,true) ∈ vs.zip (before ++ (r,true)::after) → Path rs bs v s) :
    Path rs bs (.node key j vs) r := by
  have proof := Path.arm (key := key) _ route tag children
  rw [pick,selected] at proof
  exact proof

/-- Only the chosen child needs an induction hypothesis. Its position in
the input counts fields, while the de Bruijn index counts all later arguments. -/
theorem Path.choose {key j vs t child} (before after : List Bool)
    (route : rs[j]? = some (before ++ true::after)) (tag : bs[j]? = some t)
    (pick : under (Root.arity (before ++ true::after)) t = .slot (Root.arity after))
    (atChild : vs[before.length]? = some child) (ih : Path rs bs child r) :
    Path rs bs (.node key j vs) r := by
  let erase := fun b : Bool => (Root.unknown,b)
  have erase_eq (bits : List Bool) : (bits.map erase).map Prod.snd = bits := by
    simp [erase,Function.comp_def]
  refine Path.forward (before.map erase) (after.map erase) ?_ tag ?_ ?_
  · simpa only [List.map_append,List.map_cons,erase_eq] using route
  · simpa only [List.map_append,List.map_cons,erase_eq] using pick
  · clear route tag pick
    induction before generalizing vs with
    | nil =>
      cases vs with
      | nil => contradiction
      | cons v vs =>
        simp only [List.length_nil,List.getElem?_cons_zero,Option.some.injEq] at atChild
        subst v
        intro w s mem
        rcases List.mem_cons.mp mem with e | rest
        · cases e; exact ih
        · obtain ⟨_,e⟩ := List.of_mem_zip rest
          obtain ⟨_,_,eq⟩ := List.mem_map.mp e
          cases eq; exact .skip
    | cons b bs next =>
      cases vs with
      | nil => simp at atChild
      | cons v vs =>
        intro w s mem
        rcases List.mem_cons.mp mem with e | rest
        · cases e; exact .skip
        · exact next (vs := vs) (by simpa using atChild) w s rest

/-- A selected index is a field index. The de Bruijn slot is the number
of binders to its right. This proof is erased after emission. -/
private theorem childIndex (bits : List Bool) (r : Root) (i : Nat)
    (e : bits.foldr Relay.add (.exit r) = .child i) :
    ∃ left right, bits = left ++ true::right ∧ i = left.length ∧ r = .slot (Root.arity right) := by
  have shift (bs : List Bool) (j : Nat)
      (eq : bs.foldr Relay.add (.exit r) = .exit (.slot j)) :
      r = .slot (j + Root.arity bs) := by
    induction bs generalizing j with
    | nil => cases eq; rfl
    | cons b bs ih =>
      rw [List.foldr_cons] at eq
      cases u : bs.foldr Relay.add (.exit r) with
      | child => rw [u] at eq; contradiction
      | exit x =>
        rw [u] at eq
        rw [Root.arity]
        cases b <;> cases x <;> try cases eq
        · rename_i k
          cases k with
          | zero => cases eq
          | succ k => cases eq; rw [ih _ u]; simp only [Bool.false_eq_true,ite_false]; congr 1; omega
        · rename_i k
          cases k with
          | zero => cases eq
          | succ k =>
            cases k with
            | zero => cases eq
            | succ k => cases eq; rw [ih _ u]; simp only [ite_true]; congr 1; omega
  induction bits generalizing i with
  | nil => contradiction
  | cons b bs ih =>
    rw [List.foldr_cons] at e
    cases u : bs.foldr Relay.add (.exit r) with
    | child j =>
      rw [u] at e
      cases e
      obtain ⟨l,t,eq,rfl,slot⟩ := ih _ u
      exact ⟨b::l,t,by rw [eq]; rfl,rfl,slot⟩
    | exit x =>
      rw [u] at e
      cases b
      · contradiction
      by_cases is : x = .slot 0
      · subst x; cases e
        exact ⟨[],bs,rfl,rfl,by simpa using shift bs 0 u⟩
      · simp [Relay.add,is] at e

private def borrow : Relay → Root
  | .exit r => r
  | .child _ => .unknown

private theorem borrow_eq (bits : List Bool) (r : Root) :
    borrow (bits.foldr Relay.add (.exit r)) =
      (parameters false bits).foldr (fun flag => (argRoot flag).put) r := by
  induction bits with
  | nil => rfl
  | cons b bs ih =>
    cases b <;> simp only [List.foldr_cons,parameters,Bool.false_eq_true,ite_false,ite_true,← ih]
    all_goals
      cases bs.foldr Relay.add (.exit r) with
      | child => rfl
      | exit x =>
        cases x with
        | slot i => cases i <;> rfl
        | _ => rfl

def Chosen (rs : Yuta.Metatheory.Routes) (bs : List Expr) (vs : List Value) : Relay → Root → Prop
  | .exit x,r => r = x
  | .child i,r => r = .unknown ∨ ∃ x, vs[i]? = some x ∧ Path rs bs x r

theorem Chosen.path {key j vs bits t}
    (route : rs[j]? = some bits) (tag : bs[j]? = some t)
    (sel : Chosen rs bs vs (Relay.of bits t) r) : Path rs bs (.node key j vs) r := by
  unfold Relay.of at sel
  cases eq : bits.foldr Relay.add (.exit (under (Root.arity bits) t)) with
  | child i =>
    rw [eq] at sel
    rcases sel with rfl | ⟨x,hit,ih⟩
    · exact .skip
    obtain ⟨l,z,e,rfl,pick⟩ := childIndex _ _ _ eq
    subst bits
    exact .choose l z route tag pick hit ih
  | exit a =>
    rw [eq] at sel
    change r = a at sel
    subst a
    have mapped : (bits.map (fun b => (Root.unknown,b))).map Prod.snd = bits := by
      simp [Function.comp_def]
    have h := Path.arm (rs := rs) (bs := bs) (key := key) (vs := vs)
      (bits.map fun b => (argRoot false,b)) (route.trans (congrArg some mapped.symm)) tag
      (by
        intro v z hit
        obtain ⟨b,_,same⟩ := List.mem_map.mp (List.of_mem_zip hit).2
        cases same
        exact .skip)
    rw [uniform,← borrow_eq] at h
    change Path rs bs _ (borrow (bits.foldr Relay.add
      (.exit (under (Root.arity ((bits.map (fun b => (Root.unknown,b))).map Prod.snd)) t)))) at h
    rw [mapped,eq] at h
    exact h

theorem Path.dispatchSim {d σ l p} {A : Nat → Prop}
    (len : cs.length = bs.length)
    (arms : ∀ (i : Nat) b c, bs[i]? = some b → cs[i]? = some c → Emits d σ l b c)
    (n : Nat) (env : Many h g ps) (ds : AllowedAll A ps)
    (val : Rep h x p) (path : Path rs bs x r) :
    Joint.Sim A (fun q => Allowed A q ∧ Tracks h ps r q) h Rep
      (dispatchAt n g rs cs x) (dispatch n ps rs cs p) := by
  induction path generalizing h p n with
  | skip => exact ((joint n).2 env ds rs cs val).weaken fun _ a => ⟨a,fun _ _ _ => trivial⟩
  | @arm key j vs t rows route tag _ ih =>
    cases n with
    | zero => intro _ e; contradiction
    | succ n =>
      cases val with
      | node read args =>
        have lt := (List.getElem?_eq_some_iff.mp tag).choose
        have pick := List.getElem?_eq_getElem (l := cs) (i := j) (by omega)
        rw [dispatchAt,dispatchWith.eq_def,dispatch.eq_def]
        refine Joint.Sim.loaded read fun edges => ?_
        simp only [withArm,Eval.select,route,pick]
        refine armSupplied (start := (· < h.size)) (fun _ => id) env ds args edges
          (arms j _ _ tag pick) rows n ?_
        intro s v q root more rep mem
        exact (ih v root mem n (env.keep more) rep).weaken fun _ z =>
          ⟨z.1,fun i e lt => z.2 i e (Nat.lt_of_lt_of_le lt more.size)⟩

theorem pathOrigin {d σ l key motive subject c n y}
    (env : Many h g ps) (em : Emits d σ l (.elim key rs motive bs subject) c)
    (ev : evalAt n g c = .ok y) :
    ∃ x, Discriminant n g rs c x ∧ ∀ r, Path rs bs x r → Origin n h ps c r := by
  cases em with
  | elim len arms arg =>
    rename_i codes code
    cases n with
    | zero => contradiction
    | succ n =>
      dsimp only [Native.instructions]
      rw [evalAt,evalWith.eq_def] at ev
      obtain ⟨v,subj,done⟩ := Yuta.Metatheory.bindOK.mp ev
      refine ⟨v,⟨codes,code,rfl,subj⟩,?_⟩
      intro root path z out hit _
      obtain ⟨q,u,step,grow,rep,_,world⟩ :=
        (joint (A := fun _ => True) n).1 env (fun _ _ _ _ => trivial) code v subj
          ⟨fun _ _ => trivial,fun _ _ _ _ _ => trivial⟩
      obtain ⟨p,s,run,_,_,⟨_,src⟩,_⟩ := path.dispatchSim len arms n (env.keep grow)
        (fun _ _ _ _ => trivial) rep y done world
      have all : (eval (n+1) ps (.elim rs codes code)).run h = .ok (p,s) := by
        rw [eval.eq_def]
        change ((eval n ps code) >>= dispatch n ps rs codes).run h = _
        rw [StateT.run_bind,step]
        exact run
      unfold Joint.run at hit
      rw [all] at hit
      cases hit
      exact fun i eq lt => src i eq (Nat.lt_of_lt_of_le lt grow.size)

#print axioms pathOrigin
open DirectHeap (Input)
open Research.Ownership (Join Rights)
variable {D : Fams} {S P : Scope} {bill later : Uses} {A : Expr} {m : IssuedMemory.Mem}
  {a f : Rights} {ρ : Yuta.Metatheory.Sub} {live : List Bool} {mode : YutaUsage.Mode} {cost : YutaUsage.D}

def choose (P : Scope) (b : Binder) (r : Root) :=
  P.bind ⟨IssuedMemory.inheritMode P b.mode r,b.ty⟩

/-- The very same execution supports any proven path. The path, the
argument stack and the entire origin substitution live only in Prop. -/
theorem advancePath {key motive subject c}
    (seed : Input D S P (Yuta.Metatheory.plus bill later) g ps h m a f ρ live)
    (ready : Yuta.Typing.Ready D.sig)
    (ty : Yuta.Typing.Types D.sig S.ctx (S.at_ (.elim key rs motive bs subject)) A)
    (ad : Admit D S true (.elim key rs motive bs subject) bill)
    (gen : Emits D.sig S live (.elim key rs motive bs subject) c)
    (head : YutaUsage.Fits mode cost) :
    ∃ n x v p out,
      evalAt (n+1) (project .absent (plan S.names.length bill) g) c = .ok x ∧
      Joint.run (n+1) (project none (plan S.names.length bill) ps) c h = .ok (p,out) ∧
      Discriminant (n+1) (project .absent (plan S.names.length bill) g) rs c v ∧
      Holds D true x (Yuta.Metatheory.run ρ (S.at_ (.elim key rs motive bs subject))) ∧ Rep out x p ∧
      ∀ r, Path rs bs v r → ∃ m' total own rest frame,
        Transition h m a out m' total ∧ Join own rest total ∧ Join rest f frame ∧
        Input D (S.put mode (S.at_ (.elim key rs motive bs subject)))
          (choose P ⟨mode,A⟩ r) (Yuta.Metatheory.push cost later)
          (x::g) (p::ps) out m' own frame ρ (mode.live::live) ∧
        ∀ z, p = some z → cost = 1 →
          ((∃ k, own z = some k) ↔ mode = .pass .linear ∧ IssuedMemory.allows P r) := by
  obtain ⟨_,x,_,_,_,holds,_,_,given,_,_,n,ev⟩ :=
    preserveAll ready ty ad gen
      (seed.fr.use id fun _ _ e => e.elim (fun z => used.left z.1) used.right)
      seed.perm seed.last head
  have value := (ev (n+1) (by omega)).2.1
  obtain ⟨v,disc,source⟩ := pathOrigin ((RepOn.split.mp seed.env).1.project _) gen value
  have plain : ∀ pick, destination pick c = none := by
    cases gen; exact fun _ => rfl
  have result (r) (path : Path rs bs v r) :=
    layoutFrom ad (source r path) seed.perm seed.last seed.env seed.fit seed.back head A value
  simp only [receive,delivered,plain,Option.elim_none,Joint.execute] at result
  obtain ⟨p,out,_,_,_,_,_,hit,rep,_⟩ := result _ .skip
  refine ⟨n,x,v,p,out,value,hit,disc,holds,rep,?_⟩
  intro root path
  obtain ⟨_,_,_,_,_,_,_,same,_,reps,tr,j,j',layout⟩ := result root path
  rw [hit] at same
  cases same
  refine ⟨_,_,_,_,_,tr,j,j',⟨given,resultPermits seed.perm,lastNext seed.last head,reps,layout,tr.backed⟩,?_⟩
  rintro z rfl rfl
  exact Layout.resultTicket layout

#print axioms advancePath
-- The first IH is under the second field and its IH. In particular an
-- incoming slot zero must not be captured by either intervening binder.
example (r s : Root) : substitute id [(r,true),(s,true)] (.slot 2) = r :=
  selected [] [(s,true)] r
example (r s : Root) : substitute id [(r,true),(s,true)] (.slot 0) = s :=
  selected [(r,true)] [] s
example (r : Root) : substitute id [(r,true)] (.slot 1) = .unknown := rfl


-- Three recursive children and two ordinary fields. The middle IH
-- lies under an ordinary field and the last field/result pair.
example {arm : Expr} {a b c u w : Value}
    (body : under 8 arm = .slot 3)
    (ih : Path [[true,false,true,false,true]] [arm] b r) :
    Path [[true,false,true,false,true]] [arm] (.node "T" 0 [a,u,b,w,c]) r :=
  Path.choose (j := 0) [true,false] [false,true] rfl rfl body rfl ih

-- The same recursor can select a capture or a fresh box. The sibling
-- has no hypothesis, even when it returns the opposite kind of result.
section
private abbrev routes := [[],[],[true,true]]
private abbrev leaves (t : Expr) : List Expr :=
  [.var 0,.intro "T" 0 [],t]

example {t : Expr} (pick : under 4 t = .slot 2) (other : Value) :
    Path routes (leaves t) (.node "T" 2 [.node "T" 0 [],other]) (.slot 0) := by
  refine Path.choose (j := 2) [] [true] rfl rfl pick rfl ?_
  exact Path.arm (j := 0) (t := .var 0) [] rfl rfl (by simp)

example {t : Expr} (pick : under 4 t = .slot 0) (other : Value) :
    Path routes (leaves t) (.node "T" 2 [other,.node "T" 1 []]) .fresh := by
  refine Path.choose (j := 2) [true] [] rfl rfl pick rfl ?_
  exact Path.arm (j := 1) (t := .intro "T" 0 []) [] rfl rfl (by simp)
end

#print axioms Path.choose
#print axioms Chosen.path
#print axioms uniform
#print axioms selected
#print axioms Supplied.sound
end AutoRegion.Joint.Closure.IssuedRun.Route
