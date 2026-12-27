import Yuta.Surface.ReadObservation

namespace Surface.Reread.Judgement
open UK2 UK3
open OneContext.Moves (El Shut)

variable {S : Scope} {L : String → Prop} {θ : SigMap} {v : View} {c : Case}
  {n : Nat} {p : Pos} {z : Surface.Param} {zs : List Surface.Param} {b : Syn} {A X B : Expr}

/-- The syntactic part of the induction must work even for an empty domain.
It makes no assertion about the existence of a typed argument. -/
structure ScopedTrial (L : String → Prop) (v : View) (c : Case) (x : R Pair) : Prop where
  ok : ∀ {t a d}, x v c = .ok ((t,a),d) → ∃ J, Grow L c J d ∧ In J 0 t
  ask : ∀ {u a ws}, x v c = .error (.open_ u a ws) → ∃ J d, Grow L c J d ∧ In J 0 u

def trial (n : Nat) (p : Pos) (z : Surface.Param) (zs : List Surface.Param) (b : Syn)
    (c : Case) (X B : Expr) :=
  within [(nameOf z,.global (freshName c.next),X)]
    (lambda n p zs b (UK2.subst [.global (freshName c.next)] B))

/-- Registration is an alternative successful return. Store the closure,
not a guessed representative. Every compatible choice extends this stage. -/
def Deferred (S : Scope) (L : String → Prop) (θ : SigMap) (v : View) (c : Case)
    (p : Pos) (z : Surface.Param) (zs : List Surface.Param) (b : Syn) (A : Expr)
    (out : Except Stop (Pair × Case)) :=
  Outcome S L θ c (LambdaResult S (inputs θ v.vars) p (z::zs) b A) out ∨
  ∃ X, let d := (c.more X).register v p (z::zs) b A
       let f : Waiting := ⟨waitName c.waiting.length,v,(c.more X).toFrame,p,z::zs,b,A⟩
       out = .ok ((.global f.name,A),d) ∧ Origin c.waiting f ∧ Trail [] d.waiting ∧
       ∀ t, Shut t → El S.D.sig.fams t (θ.act A) →
         Reads S.D S.Φ (inputs θ v.vars) (.lam p (z::zs) b) t (θ.act A) →
         ∃ η, Advance S L θ c (WithName L c) η d ∧ η.glob f.name = t

theorem checkedLater {k m} (h : Begin S L θ v c) (ty : IsTy S.D.sig (One θ) L A)
    (normal : settle A v c = .ok (.pi k m X B,c)) :
    Deferred S L θ v c p z zs b A ((do
      everywhere 256 (discard (trial n p z zs b c X B))
      later p (z::zs) b A : R Pair) v (c.more X)) := by
  generalize eq : (do
      everywhere 256 (discard (trial n p z zs b c X B))
      later p (z::zs) b A : R Pair) v (c.more X) = r
  cases r with
  | error e =>
    left
    rcases runError eq with fail|⟨_,_,_,fail⟩
    · rcases everywhereError fail with ⟨_,rfl⟩ | rfl <;> exact True.intro
    · obtain ⟨_,rfl⟩ := laterError fail; exact True.intro
  | ok pair =>
    obtain ⟨r,d⟩ := pair
    obtain ⟨_,_,all,run⟩ := runBind.mp eq
    cases everywhereRestores all
    have cov := everywhereCovers all
    have back := Begin.back (X := X) h
    have orig : Origin c.waiting ⟨waitName c.waiting.length,v,(c.more X).toFrame,p,z::zs,b,A⟩ :=
      .checked rfl normal cov
    rcases laterRun run with ⟨rfl,_⟩ | ⟨rfl,rfl⟩
    · left
      apply back.pull
      refine fundamentalLater (back.begin_ h) ty.live orig run ?_
      intro same
      have bad := congrArg (fun c : Case => c.waiting.length) same
      simp [Case.register] at bad
    · right
      refine ⟨X,rfl,orig,h.table.trail.push orig,?_⟩
      intro t sh j src
      obtain ⟨η,a,eq⟩ := (back.begin_ h).register (p := p) (ps := z::zs) (b := b)
        ty.live orig sh j src
      exact ⟨η,back.trans a,eq⟩

theorem fundamentalLambda (h : Begin S L θ v c)
    (ty : IsTy S.D.sig (One θ) L A)
    (under : ∀ {k m X B}, settle A v c = .ok (.pi k m X B,c) →
      ScopedTrial (More L c) v (c.more X) (trial n p z zs b c X B) ∧
      (∀ {t a d}, trial n p z zs b c X B v (c.more X) = .ok ((t,a),d) →
        Clear d t → AtArgument S n L θ v c p z zs b X B)) :
    Deferred S L θ v c p z zs b A (lambda (n+1) p (z::zs) b A v c) := by
  rw [lambda]
  change Deferred S L θ v c p z zs b A (Except.bind (settle A v c) (fun a => _))
  cases normal : settle A v c with
  | error e =>
    obtain ⟨_,rfl⟩ := (Quiet.settle _ v c).2 _ normal
    exact .inl True.intro
  | ok pair =>
    obtain ⟨u,d⟩ := pair
    cases (runSettle normal).1
    cases u <;> try exact .inl True.intro
    rename_i k m X B
    obtain ⟨scope,ih⟩ := under normal
    simp only [Except.bind]
    let work := trial n p z zs b c X B
    change Deferred S L θ v c p z zs b A (Except.bind (outside (.global (freshName c.next)) work v (c.more X)) (fun a => _))
    have left := outsideLeaves (freshName c.next) v (c.more X) work
    cases out : outside (.global (freshName c.next)) work v (c.more X) with
    | error e =>
      left
      cases e with
      | open_ u a ws =>
        obtain ⟨_,⟨_,req⟩,op⟩ := left.opened _ _ _ out
        obtain ⟨J,d,g,live⟩ := scope.ask req
        obtain ⟨ku,ka,val⟩ := opensOut (s := S.D.sig) h.localHere.made g live op
        exact ⟨c,L,θ,rfl,fun _ i => i,.refl _ _,h.here,ku,ka,val _ h.localHere.good⟩
      | never => exact (left.never _ out).elim
      | _ => exact True.intro
    | ok r =>
      obtain ⟨o,d⟩ := r
      obtain ⟨rfl,success⟩ := left.ok _ _ out
      have back := Begin.back (X := X) h
      cases o with
      | none => exact checkedLater (n := n) h ty normal
      | some t =>
        left
        obtain ⟨a,e,q,clear⟩ := success _ rfl
        obtain ⟨J,gr,live⟩ := scope.ok q
        have body := (boundTerm gr.new live clear).2.1
        have result := immediateLambda (z := z) (ih q clear) h ty normal q clear body
        simp only [Except.bind]
        apply back.pull
        refine Run.quiet (Quiet.bindIn _ _) fun t' eq => ?_
        rw [eq.2]
        exact .pure back.stage result

#print axioms fundamentalLambda

/-- A residual with no parameters is the body itself. Otherwise a
partial application can return a new delayed closure. -/
def ReadResidual (S : Scope) (L : String → Prop) (θ : SigMap) (v : View) (c : Case)
    (n : Nat) (p : Pos) (ps : List Surface.Param) (b : Syn) (A : Expr) :=
  Begin S L θ v c → IsTy S.D.sig (One θ) L A →
    match ps with
    | [] => Run S L θ v c (lambda n p [] b A) (LambdaResult S (inputs θ v.vars) p [] b A)
    | z::zs => Deferred S L θ v c p z zs b A (lambda n p (z::zs) b A v c)

def CallResult (S : Scope) (L : String → Prop) (θ : SigMap) (c : Case)
    (f : Waiting) (x X B : Expr) (out : Except Stop (Expr × Case)) :=
  Outcome S L θ c (Residual S θ f x X B) out ∨
  ∃ z y ys Y,
    let w := {f.view with vars := (nameOf z,x,X)::f.view.vars}
    let C := UK2.subst [x] B
    let d := (c.more Y).register w f.pos (y::ys) f.body C
    let g : Waiting := ⟨waitName c.waiting.length,w,(c.more Y).toFrame,f.pos,y::ys,f.body,C⟩
    f.params = z::y::ys ∧ out = .ok (.global g.name,d) ∧ Origin c.waiting g ∧
      Trail [] d.waiting ∧ ∀ t, Shut t → El S.D.sig.fams t (θ.act C) →
        Reads S.D S.Φ (inputs θ w.vars) (.lam f.pos (y::ys) f.body) t (θ.act C) →
        ∃ η, Advance S L θ c (WithName L c) η d ∧ η.glob g.name = t

theorem delayedCalled (h : Begin S L θ v c) {f x k m}
    (i : f ∈ c.waiting) (ty : settle f.type v c = .ok (.pi k m X B,c))
    (arg : Is S.D.sig (One θ) L x X)
    (ih : ∀ z zs, f.params = z::zs → ReadResidual S L θ
      {f.view with vars := (nameOf z,x,X)::f.view.vars} c n f.pos zs f.body (UK2.subst [x] B)) :
    CallResult S L θ c f x X B (called (n+1) f x v c) := by
  obtain ⟨_,live,eq⟩ := h.localHere.settles ty (h.here.made.scope f i).2.2.2.1
  have pi : IsTy S.D.sig (One θ) L (.pi k m X B) :=
    ⟨live,fun _ e => by cases e; exact (h.table.lookup i).2.member.ty.conv eq⟩
  have dom := (pi.dom h.here.closed).2 x arg
  cases ps : f.params with
  | nil =>
    left
    exact fundamentalCalled h i ty arg (fun _ _ e => by rw [ps] at e; contradiction)
  | cons z zs =>
    have inner := ih z zs ps (h.toStage.enter i arg) dom
    have done : LambdaAt S n L θ {f.view with vars := (nameOf z,x,X)::f.view.vars}
        c f.pos zs f.body (UK2.subst [x] B) → Run S L θ v c (called (n+1) f x) (Residual S θ f x X B) := by
      intro val
      refine fundamentalCalled h i ty arg ?_
      intro z' zs' eq
      cases ps.symm.trans eq
      exact val
    cases zs with
    | nil => exact .inl (done (fun _ _ => inner))
    | cons y ys =>
      rcases inner with normal | ⟨Y,run,o,tr,post⟩
      · exact .inl (done fun _ _ => normal)
      · right
        refine ⟨z,y,ys,Y,ps,?_,o,tr,post⟩
        rw [called.eq_def]
        dsimp only
        rw [ps]
        change Except.bind (settle f.type v c) _ = _
        rw [ty]
        change Except.bind (lambda n f.pos (y::ys) f.body (UK2.subst [x] B)
          {f.view with vars := (nameOf z,x,X)::f.view.vars} c) _ = _
        rw [run]; rfl

#print axioms delayedCalled
end Surface.Reread.Judgement
