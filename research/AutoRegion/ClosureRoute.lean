import FeedSubstitution

/-! A returning induction hypothesis passes its continuation unchanged.
Tags and number of exits are supplied by the checked eliminator. -/
namespace AutoRegion.Joint.Closure.IssuedRun.Route
open Yuta.Term Surface.Machine Yuta.Admission
open Native.Closure (Fn)
variable {α : Type}

def raw (g : List Ptr) (f : Fn) (s : Heap) : Action Result :=
  ⟨Worker.Ready (.term g f s),fun h => (Worker.direct g f s h).val⟩

theorem raw_ok {n g c h p s} (hit : eval n g c h = .ok (p,s)) :
    Gives (raw g (compile c) (h.map pack)) (p,s.map pack) := by
  have eq := term_eq n g c h
  rw [hit] at eq
  have ok : Worker.Ready (.term g (compile c) (h.map pack)) := ⟨n,_,eq⟩
  exact ⟨ok,Except.ok.inj (((Worker.direct _ _ _ ok).property n ⟨_,eq⟩).symm.trans eq)⟩

abbrev K (α : Type) := Root → Result → Action α

def applyAt (f x : Ptr) (s : Heap) : Action Result :=
  match f.bind (fun i => s[i]?) with
  | some (.fn g b) => raw (x::g) b s
  | _ => .ret (none,s)

def shift (r : Root) : Relay → Relay
  | .child 0 => .exit r
  | .child (i+1) => .child i
  | .exit a => .exit a

def finish : Relay → Root
  | .exit a => a
  | .child _ => .unknown

def supplyFields (k : K α) : (xs : List Ptr) → List Bool →
    (∀ p, p ∈ xs → Heap → K α → Action α) → Relay → Result → Action α
  | x::xs,b::bits,visit,pick,f =>
    (applyAt f.1 x f.2).bind fun u =>
      let tail := supplyFields k xs bits (fun p mem => visit p (List.mem_cons_of_mem _ mem))
      if b then
        visit x (List.mem_cons_self ..) u.2 fun r y =>
          (applyAt u.1 y.1 y.2).bind (tail (shift r pick))
      else tail (shift .unknown pick) u
  | _,_,_,pick,f => k (finish pick) f

def cellAt (s : Heap) (p : Ptr) := p.bind fun i => s[i]?

-- The proof of accessibility needs only the original subject. The
-- executable worker reads the current heap, without retaining a snapshot.
def Edge (base : Heap) (p q : Ptr) :=
  ∃ key j xs, cellAt base q = some (.node key j xs) ∧ p ∈ xs

def requireProof {P : Prop} (a : P → Action α) : Action α :=
  ⟨∃ h, (a h).valid,fun ok => (a (ok.elim fun h _ => h)).get (by obtain ⟨_,v⟩ := ok; exact v)⟩

theorem require_ok {P : Prop} {a : P → Action α} {y} (e : P) (g : Gives (a e) y) :
    Gives (requireProof a) y := by
  obtain ⟨h,rfl⟩ := g
  exact ⟨⟨e,h⟩,rfl⟩

abbrev Tree (base : Heap) := {p // Acc (Edge base) p}
def Smaller {base : Heap} (x y : Tree base) := Edge base x.val y.val
theorem well (base : Heap) : WellFounded (@Smaller base) := by
  constructor
  rintro ⟨p,ok⟩
  induction ok with
  | intro p children ih =>
    constructor
    intro y e
    exact ih y.val e

local instance {base : Heap} : WellFoundedRelation (Tree base) := ⟨Smaller,well base⟩

def walk (g : List Ptr) (rs : Yuta.Metatheory.Routes) (bs : List Fn) (table : List Relay)
    (base : Heap) (node : Tree base) (s : Heap) (k : K α) : Action α :=
  let p := node.val
  let ok := node.property
  match cellAt s p with
  | some (.node key j xs) =>
    match rs[j]?,bs[j]? with
    | some bits,some arm =>
      requireProof (P := cellAt base p = some (.node key j xs)) fun eq =>
        (raw g arm s).bind (supplyFields k xs bits
          (fun x mem => walk g rs bs table base ⟨x,ok.inv ⟨_,_,_,eq,mem⟩⟩)
          (table[j]?.getD (.exit .unknown)))
    | _,_ => k .unknown (none,s)
  | _ => k .unknown (none,s)
termination_by node
decreasing_by exact ⟨_,_,_,eq,mem⟩

def route (g : List Ptr) (rs : Yuta.Metatheory.Routes) (bs : List Fn) (table : List Relay)
    (p : Ptr) (s : Heap) (k : K α) :=
  requireProof fun ok => walk g rs bs table s ⟨p,ok⟩ s k

variable {n : Nat} {g : List Value} {rs : Yuta.Metatheory.Routes} {cs : List Code} {bs : List Expr}
  {h base : Store} {ps : List Ptr} {vs : List Value} {qs : List Ptr} {p : Ptr} {v : Value}

mutual
theorem accessible {v p} (a : Rep base v p) : Acc (Edge (base.map pack)) p := by
  constructor
  rintro q ⟨key,j,xs,e,mem⟩
  cases a with
  | absent => contradiction
  | pair read _ _ | fn read _ _ =>
    simp [cellAt,read,pack] at e
  | node read args =>
    simp [cellAt,read,pack] at e
    obtain ⟨_,_,rfl⟩ := e
    exact accessibleAll args q mem
theorem accessibleAll {vs qs} (a : Many base vs qs) : ∀ q ∈ qs, Acc (Edge (base.map pack)) q := by
  intro q hit
  cases a with
  | nil => contradiction
  | cons x xs =>
    rcases List.mem_cons.mp hit with rfl|mem
    · exact accessible x
    · exact accessibleAll xs q mem
end

private theorem apply_ok {w x y q} (fn : Rep h w p) (arg : Rep h x q)
    (ev : Surface.Machine.enter (evalAt n) w x = .ok y) :
    ∃ r out, applyFn (eval n) p q h = .ok (r,out) ∧ Grows h out ∧ Rep out y r ∧
      Gives (applyAt p q (h.map pack)) (r,out.map pack) := by
  have app : Calls (fun _ => True) (Surface.Machine.enter (evalAt n)) (applyFn (eval n)) :=
    calls fun m d c => ((joint n).1 m d c).weaken fun _ a => a.1
  obtain ⟨r,out,done,more,rep,_⟩ := app fn arg (fun _ _ => trivial) y ev
    ⟨fun _ _ => trivial,fun _ _ _ _ _ => trivial⟩
  refine ⟨r,out,done,more,rep,?_⟩
  cases fn with
  | absent => cases done; exact .ret _
  | node read _ | pair read _ _ =>
    simp [applyFn,applyWith,load,StateT.run,StateT.bind,Bind.bind,read,Except.bind] at done
    cases done
    simp only [applyAt,Option.bind_some,Array.getElem?_map,read,Option.map_some,pack]
    exact .ret _
  | fn read _ _ =>
    simp only [applyFn,applyWith,load,StateT.run,StateT.bind,Bind.bind,read,Except.bind,Eval.beta] at done
    simp only [applyAt,Option.bind_some,Array.getElem?_map,read,Option.map_some,pack]
    exact raw_ok done

private theorem chosen_cons {pick : Relay} {r t : Root} {x : Value}
    (child : Path rs bs x t) (rest : Chosen rs bs vs (shift t pick) r) :
    Chosen rs bs (x::vs) pick r := by
  cases pick with
  | exit => exact rest
  | child i =>
    cases i with
    | zero => exact Or.inr ⟨x,rfl,by rw [show r = t from rest]; exact child⟩
    | succ => exact rest

private theorem fed {w : Value} (pick : Relay) (bits : List Bool)
    (visit : ∀ {α : Type} (p), p ∈ qs → Heap → K α → Action α)
    (next : ∀ {s x q y} (mem : q ∈ qs), Grows h s → Rep base x q → dispatchAt n g rs cs x = .ok y →
      ∃ u z r, dispatch n ps rs cs q s = .ok (u,z) ∧ Grows s z ∧ Rep z y u ∧ Path rs bs x r ∧
        ∀ {α : Type} (k : K α) {a}, Gives (k r (u,z.map pack)) a → Gives (visit q mem (s.map pack) k) a)
    (past : Grows base h) (args : Many base vs qs) (fn : Rep h w p)
    (ev : feed (Surface.Machine.enter (evalAt n)) (dispatchAt n g rs cs) w (vs.zip bits) = .ok v) :
    ∃ q out r, feed (applyFn (eval n)) (dispatch n ps rs cs) p (qs.zip bits) h = .ok (q,out) ∧
      Grows h out ∧ Rep out v q ∧ Chosen rs bs vs pick r ∧
      ∀ {α : Type} (k : K α) {a}, Gives (k r (q,out.map pack)) a →
        Gives (supplyFields k qs bits visit pick (p,h.map pack)) a := by
  have stop (sel : Relay) (xs : List Value) : Chosen rs bs xs sel (finish sel) := by
    cases sel
    · rfl
    · exact Or.inl rfl
  induction bits generalizing h vs qs w p pick with
  | nil =>
    cases args <;> cases ev <;>
      exact ⟨_,_,_,rfl,.refl,fn,stop _ _,fun _ _ ok => ok⟩
  | cons b bits ih =>
    cases args with
    | nil =>
      cases ev
      exact ⟨_,_,_,rfl,.refl,fn,stop _ _,fun _ _ ok => ok⟩
    | @cons x q xs ys first tail =>
      simp only [List.zip_cons_cons,feed,Eval.field] at ev ⊢
      obtain ⟨a,e,es⟩ := Yuta.Metatheory.bindOK.mp ev
      obtain ⟨u,s,step,more,rep,call⟩ := apply_ok fn (first.keep past) e
      cases b with
      | false =>
        obtain ⟨_,_,_,done,grow,ok,sel,run⟩ := ih (shift .unknown pick)
          (fun i mem => visit i (List.mem_cons_of_mem _ mem))
          (fun mem m => next (List.mem_cons_of_mem _ mem) (more.trans m))
          (past.trans more) tail rep es
        refine ⟨_,_,_,?_,more.trans grow,ok,chosen_cons .skip sel,?_⟩
        · simp only [Bind.bind,StateT.bind,step,Except.bind]; exact done
        · intro α k y hit
          rw [supplyFields]
          exact Gives.bind call (run k hit)
      | true =>
        obtain ⟨b,sub,es⟩ := Yuta.Metatheory.bindOK.mp es
        obtain ⟨c,last,es⟩ := Yuta.Metatheory.bindOK.mp es
        obtain ⟨l,t,r,down,ext,vr,path,leaf⟩ := next (List.mem_cons_self ..) more first sub
        obtain ⟨f,z,up,inc,vf,call'⟩ := apply_ok (rep.keep ext) vr last
        have growth := more.trans (ext.trans inc)
        obtain ⟨_,_,_,done,grow,ok,sel,run⟩ := ih (shift r pick)
          (fun i mem => visit i (List.mem_cons_of_mem _ mem))
          (fun mem m => next (List.mem_cons_of_mem _ mem) (growth.trans m))
          (past.trans growth) tail vf es
        refine ⟨_,_,_,?_,growth.trans grow,ok,chosen_cons path sel,?_⟩
        · simp only [Bind.bind,StateT.bind,step,Except.bind,ite_true,down,up]; exact done
        · intro α k y hit
          rw [supplyFields]
          refine Gives.bind call ?_
          simp only [ite_true]
          refine leaf _ ?_
          exact Gives.bind call' (run k hit)

variable {d : Yuta.Typing.Sig} {σ : Scope} {l : List Bool} {t : Expr}

private theorem routed {x : Value}
    (env : Many h g ps) (len : cs.length = bs.length)
    (past : Grows base h) (val : Rep base x p) (ev : dispatchAt n g rs cs x = .ok v) :
    ∃ q out r, dispatch n ps rs cs p h = .ok (q,out) ∧ Grows h out ∧ Rep out v q ∧
      Path rs bs x r ∧ ∀ {α : Type} (k : K α) {y}, Gives (k r (q,out.map pack)) y →
        Gives (walk ps rs (cs.map compile) (List.zipWith Relay.of rs bs) (base.map pack)
          ⟨p,accessible val⟩ (h.map pack) k) y := by
  induction n generalizing h x p v with
  | zero => contradiction
  | succ n ih =>
    cases val with
    | absent => exact ⟨none,h,.unknown,rfl,.refl,by cases ev; exact .absent,.skip,by
        intro α f y hit; rw [walk]; exact hit⟩
    | fn read _ _ | pair read _ _ =>
      refine ⟨none,h,.unknown,?_,.refl,by cases ev; exact .absent,.skip,?_⟩
      · rw [dispatch]; simp [Bind.bind,StateT.bind,load,Except.bind,past.read read,withArm]; rfl
      · intro α f y hit; rw [walk]
        simp only [cellAt,Option.bind_some,Array.getElem?_map,past.read read,Option.map_some,pack]
        exact hit
    | @node i xs ys key j read args =>
      rw [dispatchAt,dispatchWith.eq_def] at ev
      simp only [Eval.select] at ev
      cases bits : rs[j]? <;> cases tag : cs[j]? <;> try
        (refine ⟨none,h,.unknown,?_,.refl,?_,.skip,?_⟩
         · rw [dispatch]; simp [Bind.bind,StateT.bind,load,Except.bind,past.read read,withArm,Eval.select,bits,tag]; rfl
         · rw [bits,tag] at ev; cases ev; exact .absent
         · intro α f y ok; rw [walk]
           simp only [cellAt,Option.bind_some,Array.getElem?_map,past.read read,Option.map_some,pack,
             List.getElem?_map,bits,tag]
           exact ok)
      rename_i row code
      have lt := (List.getElem?_eq_some_iff.mp tag).choose
      obtain ⟨arm,pick⟩ : ∃ arm, bs[j]? = some arm := ⟨_,List.getElem?_eq_getElem (by omega)⟩
      rw [bits,tag] at ev
      obtain ⟨w,e,es⟩ := Yuta.Metatheory.bindOK.mp ev
      obtain ⟨u,s,step,more,rep,_⟩ := (joint (A := fun _ => True) n).1 env
        (fun _ _ _ _ => trivial) code w e ⟨fun _ _ => trivial,fun _ _ _ _ _ => trivial⟩
      have sub (p) (mem : p ∈ ys) : Acc (Edge (base.map pack)) p := accessibleAll args p mem
      obtain ⟨q,out,r,done,grow,ok,sel,run⟩ := fed (rs := rs) (cs := cs) (ps := ps)
        (g := g) (n := n) (Relay.of row arm) row
        (fun p mem => walk ps rs (cs.map compile) (List.zipWith Relay.of rs bs)
          (base.map pack) ⟨p,sub p mem⟩)
        (fun _ a v e => ih (env.keep (more.trans a)) (past.trans (more.trans a)) v e)
        (past.trans more) args rep es
      refine ⟨q,out,r,?_,more.trans grow,ok,Chosen.path bits pick sel,?_⟩
      · rw [dispatch]
        change eval n ps code h = .ok (u,s) at step
        simp only [Bind.bind,StateT.bind,load,Except.bind,past.read read,withArm,Eval.select,bits,tag,
          Eval.applyArm,Val.strictFields,step]
        exact done
      · intro α f y hit; rw [walk]
        simp only [cellAt,Option.bind_some,Array.getElem?_map,past.read read,Option.map_some,pack,
          List.getElem?_map,bits,tag,List.getElem?_zipWith,pick]
        refine require_ok (by simp [read,pack]) ?_
        exact Gives.bind (raw_ok step) (run f hit)

/-- Keep the incoming prefix and the part of the allocation suffix
needed by the result. This length does not decide authority. -/
def keep (base : Nat) (x : Result) : Result :=
  let suffix := limit x.1 - base
  (x.1,x.2.shrink (base + suffix))

theorem keep_eq (h out : Store) (q : Ptr) :
    keep (h.map pack).size (q,out.map pack) = (q,(trim h q out).map pack) := by
  have len : h.size + (limit q - h.size) = max h.size (limit q) := by omega
  simp only [keep,Array.size_map,len,trim]
  congr 1
  apply Array.toList_inj.mp
  simp

def resume (ps : List Ptr) (rs : Yuta.Metatheory.Routes) (bs : List Fn) (arg : Fn) (roots : List Relay)
    (s : Heap) (k : Root → Result → Action α) : Action α :=
  (raw ps arg s).bind fun v =>
    route ps rs bs roots v.1 v.2 (fun r x => k r (keep s.size x))

private theorem resume_ok {c : Code} (env : Many h g ps)
    (len : cs.length = bs.length)
    {subject : Value} (disc : evalAt n g c = .ok subject)
    (ev : evalAt (n+1) g (.elim rs cs c) = .ok v) :
    ∃ r p out, Joint.run (n+1) ps (.elim rs cs c) h = .ok (p,out) ∧
      Path rs bs subject r ∧
      ∀ {α : Type} (k : Root → Result → Action α) {y}, Gives (k r (p,out.map pack)) y →
        Gives (resume ps rs (cs.map compile) (compile c) (List.zipWith Relay.of rs bs) (h.map pack) k) y := by
  rw [evalAt,evalWith.eq_def] at ev
  obtain ⟨x,e,down⟩ := Yuta.Metatheory.bindOK.mp ev
  change evalAt n g c = .ok x at e; rw [disc] at e; cases e
  obtain ⟨q,s,hit,more,rep,_,_⟩ :=
    (joint (A := fun _ => True) n).1 env (fun _ _ _ _ => trivial) c subject disc
      ⟨fun _ _ => trivial,fun _ _ _ _ _ => trivial⟩
  obtain ⟨p,out,r,done,_,_,path,cont⟩ := routed (bs := bs) (env.keep more) len .refl rep down
  have all : Joint.run (n+1) ps (.elim rs cs c) h = .ok (p,trim h p out) := by
    unfold Joint.run
    rw [eval.eq_def]
    change (((eval n ps c) >>= dispatch n ps rs cs).run h >>= _) = _
    rw [StateT.run_bind,hit]
    change (dispatch n ps rs cs q s >>= _) = _
    rw [done]; rfl
  refine ⟨r,p,_,all,path,?_⟩
  intro α k y ok
  refine Gives.bind (raw_ok hit) (require_ok (accessible rep) (cont _ ?_))
  rw [keep_eq]
  exact ok

inductive Forward : Expr → Prop where
  | fold {key motive rs bs subject} : Forward (.elim key rs motive bs subject)

def invoke (ps : List Ptr) (fn : Fn) (roots : List Relay) (h : Heap)
    (k : Root → Result → Action α) : Action α :=
  match fn.apply ps with
  | .elim rs arms arg => resume ps rs arms arg roots h k
  | _ => ⟨False,False.elim⟩

def isFold : Expr → Bool
  | .elim .. => true
  | _ => false

/-- Both declarations and local bindings resume with the actual grant
scope. The selected method supplies the root for an eliminator. -/
def bind (P : Scope) (b : Binder) (width : Nat) (body : Expr) (c : EntryCode)
    (ps : List Ptr) (h : Heap) (k : Scope → Result → Action α) :=
  let fn := c.fragment.atSlots .same (k := .closure) ops
  let mask := plan width c.cost.den
  if isFold body then
    invoke (project none mask ps) fn c.relays h (fun r => k (choose P b r))
  else
    let p := make (P.consume body) mask c.returnRoot fn
    (p.runAt ps h).bind (k (p.bind P b))

private theorem invoke_ok {c : Code} {subject : Value} {key motive arg}
    (env : Many h g ps)
    (em : Emits d σ l (.elim key rs motive bs arg) c)
    (disc : Discriminant (n+1) g rs c subject) (ev : evalAt (n+1) g c = .ok v) :
    ∃ r p out, Joint.run (n+1) ps c h = .ok (p,out) ∧ Path rs bs subject r ∧
      ∀ {α : Type} (k : K α) {y}, Gives (k r (p,out.map pack)) y →
        Gives (invoke ps (compile c) (List.zipWith Relay.of rs bs) (h.map pack) k) y := by
  obtain ⟨codes,code,rfl,subj⟩ := disc
  cases em with
  | elim len arms a =>
    obtain ⟨r,p,out,hit,path,follow⟩ := resume_ok (bs := bs) (n := n) env len subj ev
    refine ⟨r,p,out,hit,path,?_⟩
    intro α k y ok
    simp only [invoke,compile,Native.model,ops,Native.Closure.Fn.apply]
    exact follow k ok

open DirectHeap (Input)
open Research.Ownership (Join Rights)
variable {D : Fams} {S P : Scope} {bill later : Uses} {A : Expr} {m : IssuedMemory.Mem}
  {a f : Rights} {ρ : Yuta.Metatheory.Sub} {live : List Bool} {mode : YutaUsage.Mode} {cost : YutaUsage.D}

theorem advance {c : EntryCode}
    (seed : Input D S P (Yuta.Metatheory.plus c.cost.den later) g ps h m a f ρ live)
    (ready : Yuta.Typing.Ready D.sig) (ty : Yuta.Typing.Types D.sig S.ctx (S.at_ t) A)
    (ad : Admit D S true t c.cost.den) (gen : Emits D.sig S live t c.code)
    (src : ReturnSource t c.returnRoot) (table : c.relays = Relay.table t)
    (head : YutaUsage.Fits mode cost) :
    ∃ x p out m' total own rest frame r,
      Holds D true x (Yuta.Metatheory.run ρ (S.at_ t)) ∧ Rep out x p ∧
      Transition h m a out m' total ∧ Join own rest total ∧ Join rest f frame ∧
      Input D (S.put mode (S.at_ t)) (choose P ⟨mode,A⟩ r) (Yuta.Metatheory.push cost later)
        (x::g) (p::ps) out m' own frame ρ (mode.live::live) ∧
      (∀ z, p = some z → cost = 1 →
        ((∃ gen, own z = some gen) ↔ mode = .pass .linear ∧ IssuedMemory.allows P r)) ∧
      -- The loader retains the source annotation, a local binding the
      -- substituted one. Only the mode determines physical authority.
      ∀ (annotation : Expr) {α : Type} (k : Scope → Result → Action α) {y},
        Gives (k (choose P ⟨mode,annotation⟩ r) (p,out.map pack)) y →
        Gives (bind P ⟨mode,annotation⟩ S.names.length t c ps (h.map pack) k) y := by
  have code : c.fragment.atSlots .same (k := .closure) ops = Closure.compile c.code := by
    rw [c.fragment.correctAt .same (k := .closure) ops,Code.rename_same]; rfl
  by_cases route : isFold t = true
  · have shape : Forward t := by cases t <;> first | contradiction | exact .fold
    cases shape with
    | fold =>
      obtain ⟨n,x,v,p,out,value,hit,disc,holds,rep,grant⟩ :=
        advancePath seed ready ty ad gen head
      obtain ⟨r,_,_,same,path,follow⟩ :=
        invoke_ok ((RepOn.split.mp seed.env).1.project _) gen disc value
      rw [hit] at same
      cases same
      obtain ⟨_,_,_,_,_,tr,j,j',input,ticket⟩ := grant r path
      refine ⟨x,p,out,_,_,_,_,_,r,holds,rep,tr,j,j',input,ticket,?_⟩
      intro annotation α k y ok
      simp only [bind,route,ite_true,code,table]
      exact follow (fun r => k (choose P ⟨mode,annotation⟩ r)) ok
  · let e := make (P.consume t) (plan S.names.length c.cost.den) c.returnRoot (Closure.compile c.code)
    obtain ⟨x,p,out,_,_,_,_,_,holds,hit,rep,tr,j,j',input⟩ :=
      IssuedRun.advance seed (p := e) ⟨_,src,rfl⟩ ready ty ad gen head
    refine ⟨x,p,out,_,_,_,_,_,e.origin,holds,rep,tr,j,j',input,?_,?_⟩
    · rintro z rfl rfl
      exact Layout.resultTicket (r := e.origin) (mode := mode) (P := P) input.fit
    intro annotation α k y ok
    simp only [bind,route,code]
    exact Gives.bind hit ok

#print axioms routed
#print axioms advance
end AutoRegion.Joint.Closure.IssuedRun.Route
