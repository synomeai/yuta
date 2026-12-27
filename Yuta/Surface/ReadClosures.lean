import Yuta.Surface.Fundamental
namespace Surface.Reread.Judgement
open UK2 UK3
open OneContext.Moves (Ev El Shut Ty)

variable {S : Scope} {L J : String → Prop} {θ η : SigMap} {v : View} {c d : Case}
  {n : Nat} {α β : Type} {P : Post α} {Q : Post β} {x : R α}

theorem Expansion.lookup {f ws} (h : Expansion S θ ws) (i : f ∈ ws) :
    f.view = {S.root with vars := f.view.vars} ∧ Represents S θ f := by
  induction h with
  | nil => cases i
  | push _ _ _ _ view val ih =>
    cases i with
    | head => exact ⟨view,val⟩
    | tail _ i => exact ih i

theorem Expansion.trail {ws} (h : Expansion S θ ws) : Trail [] ws := by
  induction h with
  | nil => exact .start
  | push _ o _ _ _ _ ih => exact ih.push o

theorem Begin.localHere (h : Begin S L θ v c) : Here S.D.sig S.D.marks L θ v c := by
  rw [h.view]
  have m := h.here.marked
  exact ⟨h.here.made.view rfl rfl (fun a i => ⟨(h.vars a i).live,(h.vars a i).type⟩),
    h.here.good.view rfl rfl (fun a i => (h.vars a i).mean θ rfl),
    m.names,m.same,m.once,m.eq,m.data,m.known⟩

theorem Stage.enter {f : Waiting} {z x X} (h : Stage S L θ c) (i : f ∈ c.waiting)
    (arg : Is S.D.sig (One θ) L x X) :
    Begin S L θ {f.view with vars := (z,x,X)::f.view.vars} c := by
  refine ⟨h,?_,?_⟩
  · have e := (h.table.lookup i).1
    exact congrArg (fun w : View => {w with vars := (z,x,X)::f.view.vars}) e
  · intro a m
    cases m with
    | head => exact arg
    | tail _ m =>
      obtain ⟨kt,ka⟩ := (h.here.made.scope f i).2.2.2.2 a m
      exact ⟨kt,ka,fun _ eq => by cases eq; exact h.here.good.captured f i a m⟩

theorem Run.ret {w : View} {g : α → β} (h : Run S L θ v c x P)
    (k : ∀ J η r, P J η r → Q J η (g r)) :
    Run S L θ w c ((withReader (fun _ => v) x : R α) >>= fun r => pure (g r)) Q := by
  change Outcome S L θ c Q (Except.bind (x v c) fun p => .ok (g p.1,p.2))
  unfold Run at h
  cases q : x v c with
  | error e => rw [q] at h; cases e <;> exact h
  | ok p =>
    obtain ⟨r,d⟩ := p
    rw [q] at h
    obtain ⟨J,η,adv,post⟩ := h
    exact ⟨J,η,adv,k J η r post⟩

/-- A hypothesis for the actual child of the current call only. -/
def LambdaAt (S : Scope) (n : Nat) (L : String → Prop) (θ : SigMap) (v : View) (c : Case)
    (p : Pos) (ps : List Surface.Param) (b : Syn) (A : Expr) :=
  Begin S L θ v c → IsTy S.D.sig (One θ) L A →
    Run S L θ v c (lambda n p ps b A) (LambdaResult S (inputs θ v.vars) p ps b A)

theorem fundamentalCalled (h : Begin S L θ v c)
    {f x k m X B} (i : f ∈ c.waiting) (ty : settle f.type v c = .ok (.pi k m X B,c))
    (arg : Is S.D.sig (One θ) L x X)
    (ih : ∀ z zs, f.params = z::zs → LambdaAt S n L θ
      {f.view with vars := (nameOf z,x,X)::f.view.vars} c f.pos zs f.body (UK2.subst [x] B)) :
    Run S L θ v c (called (n+1) f x) (Residual S θ f x X B) := by
  obtain ⟨_,val⟩ := h.table.lookup i
  have ka := (h.here.made.scope f i).2.2.2.1
  obtain ⟨_,live,eq⟩ := h.localHere.settles ty ka
  have pi : IsTy S.D.sig (One θ) L (.pi k m X B) :=
    ⟨live,fun _ e => by cases e; exact val.member.ty.conv eq⟩
  have cl : Closes (One θ) := fun _ e => by cases e; exact h.here.good.right.names.closed
  have out := (pi.dom cl).2 x arg
  unfold Run
  rw [called.eq_def]
  dsimp only
  cases ps : f.params with
  | nil => exact True.intro
  | cons z zs =>
    let u := {f.view with vars := (nameOf z,x,X)::f.view.vars}
    let body := lambda n f.pos zs f.body (UK2.subst [x] B)
    have sub : Begin S L θ u c := h.toStage.enter i arg
    have r := ih z zs ps sub out
    change Outcome _ _ _ _ _ (Except.bind (settle f.type v c) _)
    rw [ty]
    exact Run.ret (w := v) (g := Prod.fst) (x := body) (Q := Residual S θ f x X B)
      r (by
        rintro J η ⟨a,b⟩ ⟨same,mem,read⟩
        change b = _ at same
        subst b
        exact ⟨z,zs,ps,mem,read⟩)

#print axioms fundamentalCalled

theorem Advance.refl (h : Stage S L θ c) : Advance S L θ c L θ c :=
  ⟨.refl _ _,.refl _ _,h⟩

theorem Advance.trans {K ξ e} (a : Advance S L θ c J η d) (b : Advance S J η d K ξ e) :
    Advance S L θ c K ξ e :=
  ⟨a.grow.trans b.grow,a.ext.trans b.ext a.grow.sub,b.stage⟩

theorem Advance.stays (a : Advance S L θ c J η d) : Stays L (One θ) J (One η) :=
  ⟨a.grow.sub,fun _ q => by cases q; exact ⟨_,rfl,a.ext⟩⟩

theorem Advance.begin_ (a : Advance S L θ c J η d) (h : Begin S L θ v c) :
    Begin S J η v d := ⟨a.stage,h.view,h.vars.on a.stays⟩

theorem inputsExt {Γ} (h : Ext L θ η) (live : ∀ a ∈ Γ, In L 0 a.2.1 ∧ In L 0 a.2.2) :
    inputs η Γ = inputs θ Γ := by
  apply List.map_congr_left
  intro a i
  exact congrArg (fun t => (a.1,t)) (Prod.ext (h.act (live a i).1) (h.act (live a i).2))

theorem Expansion.ext {ws} (h : Expansion S θ ws)
    (m : InScope L v ws) (ex : Ext L θ η) : Expansion S η ws := by
  induction h with
  | nil => exact .nil
  | @push ws f _ o kt kv view val ih =>
    obtain ⟨live,_,_,ty,vars⟩ := m f (.head _)
    refine .push (ih fun _ i => m _ (.tail _ i)) o kt kv view ?_
    constructor
    · rw [ex.glob _ live,ex.act ty]; exact val.member
    · rw [ex.glob _ live,ex.act ty,inputsExt ex vars]; exact val.source

theorem Stage.transfer (h : Stage S L θ c) (ex : Ext L θ η)
    (H : Here S.D.sig S.D.marks J η S.root d) (table : Expansion S η d.waiting) :
    Stage S J η d := by
  refine ⟨H,h.valid,table,?_⟩
  intro x f nm
  obtain ⟨_,_,key,e,_,i,st,_⟩ := id nm
  obtain ⟨p,b⟩ := h.here.made.known.fns key e f i st
  rw [ex.act (show In L 0 (.global f.key) from h.here.made.plain _ p),
    ex.act (b.mono h.here.made.plain)]
  exact h.names x f nm

theorem Begin.back {X} (h : Begin S L θ v c) :
    Advance S L θ c L θ (c.more X) := by
  have later := laterMore c X
  have H := h.here
  exact ⟨⟨later,fun _ i => i,fun _ i => .inl i⟩,.refl _ _,
    ⟨⟨H.made.back later rfl,H.good.back H.made later rfl,H.marked⟩,h.valid,h.table,h.names⟩⟩

theorem Begin.register {p ps b A t} (h : Begin S L θ v c) (k : In L 0 A)
    (o : Origin c.waiting ⟨waitName c.waiting.length,v,c.toFrame,p,ps,b,A⟩)
    (sh : Shut t) (val : El S.D.sig.fams t (θ.act A))
    (read : Reads S.D S.Φ (inputs θ v.vars) (.lam p ps b) t (θ.act A)) :
    ∃ η, Advance S L θ c (WithName L c) η (c.register v p ps b A) ∧
      η.glob (waitName c.waiting.length) = t := by
  have H := h.localHere
  obtain ⟨gr,m⟩ := H.made.register (p := p) (ps := ps) (b := b) k
  obtain ⟨η,ex,g,eq,_⟩ := H.good.register (p := p) (ps := ps) (b := b) H.made k sh val
  have old : Vars S.D.sig (One η) (WithName L c) S.root.vars := by
    intro a i
    have j : Is S.D.sig (One θ) L a.2.1 a.2.2 :=
      ⟨(h.here.made.vars _ i).1,(h.here.made.vars _ i).2,fun _ u => by cases u; exact h.here.good.vars _ i⟩
    exact j.on ⟨gr.sub,fun _ u => by cases u; exact ⟨_,rfl,ex⟩⟩
  have world : S.root.w = v.w := (congrArg View.w h.view).symm
  have bodies : S.root.bodies = v.bodies := (congrArg View.bodies h.view).symm
  have scope : ∀ k, L k → Earlier c.waiting k := by
    rintro _ l i rfl; exact H.made.reserved.live i l
  refine ⟨η,⟨gr,ex,h.toStage.transfer ex ⟨m.view world bodies (fun _ i =>
    ⟨(old _ i).live,(old _ i).type⟩),g.view world bodies (fun _ i => (old _ i).mean η rfl),
    h.here.marked.on ex.fam⟩ ?_⟩,eq⟩
  refine .push (h.table.ext H.made.scope ex) o (k.mono scope)
    (fun _ i => ⟨(h.vars _ i).live.mono scope,(h.vars _ i).type.mono scope⟩) h.view ?_
  constructor <;> dsimp only <;> rw [eq,ex.act k]
  · exact val
  · rw [inputsExt ex H.made.vars]; exact read


/-- The very same closure can already be present. No representative has
to be produced for the new view in that case. -/
theorem fundamentalLater {p z zs b A r} (h : Begin S L θ v c) (k : In L 0 A)
    (o : Origin c.waiting ⟨waitName c.waiting.length,v,c.toFrame,p,(z::zs),b,A⟩)
    (run : later p (z::zs) b A v c = .ok (r,d))
    (fresh : d = c.register v p (z::zs) b A →
      ∃ t, Shut t ∧ El S.D.sig.fams t (θ.act A) ∧
        Reads S.D S.Φ (inputs θ v.vars) (.lam p (z::zs) b) t (θ.act A)) :
    Outcome S L θ c (LambdaResult S (inputs θ v.vars) p (z::zs) b A) (.ok (r,d)) := by
  rcases laterRun run with ⟨rfl,f,i,matched,rfl⟩ | ⟨rfl,rfl⟩
  · have rep := (h.table.lookup i).2
    have H := h.localHere
    have eq := (WaitingProof.sameWaitingAgrees H.good.fits matched
      (used := fun _ => False) (fun _ i => i.elim)).2.2.2.1
    have site := ((WaitingProof.sameWaitingSpec matched).2 rfl).site
    simp only [Bool.and_eq_true] at site
    have pos : f.pos = p := by
      have e := site.1.1
      generalize f.pos = a at e ⊢
      cases a; cases p
      change (_ == _ && (_ == _ && _ == _)) = true at e
      simp_all only [Bool.and_eq_true,beq_iff_eq,and_assoc]
    refine ⟨L,θ,.refl h.toStage,rfl,⟨(H.made.scope f i).1,k,?_⟩,?_⟩
    · intro _ q; cases q; dsimp only; rw [SigMap.act]; exact rep.member.conv eq
    · dsimp only; rw [SigMap.act]
      exact reuseClosure (fun _ => H.good.fits) matched (pos ▸ rep.source)
  · obtain ⟨t,sh,j,src⟩ := fresh rfl
    obtain ⟨η,a,eq⟩ := h.register k o sh j src
    refine ⟨_,η,a,rfl,⟨.inr rfl,k.mono a.grow.sub,?_⟩,?_⟩
    · intro ξ e; cases e; simp only [SigMap.act,eq,a.ext.act k]; exact j
    · simp only [SigMap.act,eq,a.ext.act k]; exact src

theorem fundamentalLambdaNil {p b A}
    (ih : Run S L θ v c (check n b A) (CheckedBody S (inputs θ v.vars) b A)) :
    Run S L θ v c (lambda (n+1) p [] b A) (LambdaResult S (inputs θ v.vars) p [] b A) := by
  rw [lambda]
  exact Run.ret (w := v) (g := fun t => (t,A)) (Q := LambdaResult S (inputs θ v.vars) p [] b A)
    ih (fun _ _ _ z => ⟨rfl,z⟩)

#print axioms Expansion.ext
#print axioms Begin.register
#print axioms fundamentalLater
#print axioms fundamentalLambdaNil


/-- Instantiating the trial argument changes neither previous captures
nor the interpretation of declarations. -/
theorem Begin.argument {X u} (h : Begin S L θ v c) (name : String) (k : In L 0 X)
    (sh : Shut u) (j : El S.D.sig.fams u (θ.act X)) :
    Begin S (More L c) (SigMap.set θ (freshName c.next) u)
      {v with vars := (name,.global (freshName c.next),X)::v.vars} (c.more X) := by
  have e := extSet h.here.made θ u
  refine ⟨h.toStage.transfer e (h.here.more k sh j) (h.table.ext h.here.made.scope e),
    congrArg (fun w : View => {w with vars := (name,.global (freshName c.next),X)::v.vars}) h.view,?_⟩
  intro a i
  cases i with
  | head =>
    refine ⟨.inr rfl,k.mono (fun _ => .inl),?_⟩
    intro _ eq
    cases eq
    dsimp only
    rw [SigMap.act,setHere,e.act k]
    exact j
  | tail _ i => exact (h.vars _ i).on ⟨fun _ => .inl,fun _ eq => by cases eq; exact ⟨_,rfl,e⟩⟩

def AtArgument (S : Scope) (n : Nat) (L : String → Prop) (θ : SigMap) (v : View) (c : Case)
    (p : Pos) (z : Surface.Param) (zs : List Surface.Param) (b : Syn) (X B : Expr) :=
  ∀ u, Shut u → El S.D.sig.fams u (θ.act X) →
    LambdaAt S n (More L c) (SigMap.set θ (freshName c.next) u)
      {v with vars := (nameOf z,.global (freshName c.next),X)::v.vars}
      (c.more X) p zs b (UK2.subst [.global (freshName c.next)] B)

theorem trialAt {k m X B z p zs b t a u}
    (ih : AtArgument S n L θ v c p z zs b X B) (h : Begin S L θ v c)
    (pi : IsTy S.D.sig (One θ) L (.pi k m X B))
    (trial : within [(nameOf z,.global (freshName c.next),X)]
      (lambda n p zs b (UK2.subst [.global (freshName c.next)] B)) v (c.more X) = .ok ((t,a),d))
    (clear : Clear d t) (sh : Shut u) (j : El S.D.sig.fams u (θ.act X)) :
    El S.D.sig.fams (UK2.subst [u] (θ.act (Reread.under c t))) (UK2.subst [u] (θ.act B)) ∧
    Reads S.D S.Φ ((nameOf z,u,θ.act X)::inputs θ v.vars) (resume p zs b)
      (UK2.subst [u] (θ.act (Reread.under c t))) (UK2.subst [u] (θ.act B)) := by
  let ξ := SigMap.set θ (freshName c.next) u
  have e : Ext L θ ξ := extSet h.here.made θ u
  have arg := h.argument (nameOf z) pi.live.1 sh j
  have pk := pi.on (show Stays L (One θ) (More L c) (One ξ) from
    ⟨fun _ => .inl,fun _ eq => by cases eq; exact ⟨_,rfl,e⟩⟩)
  have dom := (pk.dom arg.here.closed).2 (.global (freshName c.next)) (arg.vars _ (.head _))
  have ind := ih u sh j arg dom
  unfold Run at ind
  change lambda n p zs b _ {v with vars := (nameOf z,.global (freshName c.next),X)::v.vars} _ = _ at trial
  rw [trial] at ind
  obtain ⟨J,η,adv,eq,mem,read⟩ := ind
  dsimp only at mem read eq
  subst a
  have val := mem.mean η rfl
  have ex := e.trans adv.ext (fun _ => .inl)
  have atArg : η.act (.global (freshName c.next)) = u := by
    rw [SigMap.act,adv.ext.glob _ (.inr rfl),setHere]
  have bound := (boundTerm (c := c) (d := d) adv.grow.new mem.live clear).2.2
    θ η u h.here.good.right.names.closed sh adv.ext
  rw [bound]
  rw [SigMap.actSub adv.stage.here.good.right.names.closed,ex.act pi.live.2,
    List.map_cons,List.map_nil,atArg] at val read
  have ctx : inputs ξ ((nameOf z,.global (freshName c.next),X)::v.vars) =
      (nameOf z,u,θ.act X)::inputs θ v.vars := by
    change (nameOf z,ξ.act _,ξ.act X)::inputs ξ v.vars = _
    rw [inputsExt e h.localHere.made.vars,e.act pi.live.1,SigMap.act]
    rw [show ξ.glob (freshName c.next) = u from setHere ..]
  rw [← ctx]
  exact ⟨val,read⟩


theorem immediateLambda {k m X B z p zs b t a A}
    (ih : AtArgument S n L θ v c p z zs b X B) (h : Begin S L θ v c)
    (ty : IsTy S.D.sig (One θ) L A) (normal : settle A v c = .ok (.pi k m X B,c))
    (trial : within [(nameOf z,.global (freshName c.next),X)]
      (lambda n p zs b (UK2.subst [.global (freshName c.next)] B)) v (c.more X) = .ok ((t,a),d))
    (clear : Clear d t) (inBody : In L 1 (Reread.under c t)) :
    LambdaResult S (inputs θ v.vars) p (z::zs) b A L θ (.lam k m X (Reread.under c t),A) := by
  obtain ⟨_,live,eq⟩ := h.localHere.settles normal ty.live
  have pi := ty.conv live (fun _ e => by cases e; exact eq)
  have val := pi.mean θ rfl
  unfold Agree at eq
  rw [SigMap.act] at val eq
  have point := fun u sh j => trialAt (z := z) (u := u) ih h pi trial clear sh j
  refine ⟨rfl,⟨⟨live.1,inBody⟩,ty.live,?_⟩,?_⟩
  · intro _ e; cases e; dsimp only; rw [SigMap.act]
    exact (El.lam val (fun _ sh j => (point _ sh j).1)).conv eq.symm
  · dsimp only; rw [SigMap.act]
    refine .conv (.fn ?_) (.compute eq.symm)
    intro u sh j
    rw [← nameParam]
    exact .compare (point u sh j).2 (.equal (.compute Ev.beta))

#print axioms trialAt
#print axioms immediateLambda

end Surface.Reread.Judgement
