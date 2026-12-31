import Yuta.Surface.Extraction

/-! Discharge the lambda binders with the ordinary source rule. The
remaining premise concerns the actual reading of the innermost body. -/
namespace Surface.Reread.Judgement
open Yuta.Term Yuta.Metatheory
open Yuta.Admission.Moves (Ev Shut El)
open Hints (Below atLeaf)

theorem inputs_ext {L θ η v c} (m : Made L v c) (e : Ext L θ η) :
    inputs η v.vars = inputs θ v.vars := by
  apply List.map_congr_left
  rintro ⟨x,u,a⟩ i
  obtain ⟨k,l⟩ := m.vars _ i
  change (x,η.act u,η.act a) = (x,θ.act u,θ.act a)
  rw [e.act k,e.act l]

/-- At the end of the parameter list the body is a normal comparison.
The obligations are exactly the three cases of Steps. -/
def BodySteps (D : Language) (Φ : Equations) (base : View) (readBody : Expr → R Expr)
    (body : Syn) (t : Expr) (L₀ : String → Prop) (θ₀ : SigMap) : Prop :=
  ∀ {v c args a L θ}, v.w = base.w → v.bodies = base.bodies →
    (∀ x f, Names v x f ↔ Names base x f) → Ext L₀ θ₀ θ →
    Here D.sig D.marks L θ v c → IsTy D.sig (One θ) L a → In L 0 (apps t args) →
    Covered (atLeaf base (readBody a) t args a) v c →
    ∃ I, I c Φ ∧ Steps D (inputs θ v.vars) body (θ.act (apps t args)) (θ.act a)
      (atLeaf base (readBody a) t args a) v I

theorem belowReads {D Φ base readBody body t L₀ θ₀ v c ps a args L θ} (p : Pos)
    (steps : BodySteps D Φ base readBody body t L₀ θ₀)
    (tree : Below base readBody t v c ps a args)
    (world : v.w = base.w) (names : v.bodies = base.bodies)
    (globals : ∀ x f, Names v x f ↔ Names base x f)
    (sub : ∀ x, L₀ x → L x) (ext : Ext L₀ θ₀ θ)
    (h : Here D.sig D.marks L θ v c) (ty : IsTy D.sig (One θ) L a)
    (live : In L 0 (apps t args.reverse)) :
    Reads D Φ (inputs θ v.vars) (Closure.resume p ⟨inputs θ v.vars,ps,body⟩)
      (θ.act (apps t args.reverse)) (θ.act a) := by
  induction tree generalizing L θ with
  | body cover =>
    obtain ⟨_,init,proof⟩ := steps world names globals ext h ty live cover
    exact proof.ofCovered init cover
  | @param a k m b e v xs args c x q _ ih =>
    have eq := settleSame h.good.fits.names.closed h.good.fits.defs h.good.facts q
    have kp := settleIn' (fun k t j => (h.made.known.defs k t j).2.mono h.made.plain)
      h.made.prepared.scoped q ty.live
    have pi : Ev (θ.act a) (.pi k m (θ.act b) (θ.act e)) := by
      unfold Agree at eq
      rwa [SigMap.act] at eq
    have tp := (ty.mean θ rfl).conv pi
    change Reads D Φ _ (.lam p (x::xs) body) _ _
    refine .conv (.fn ?_) (.compute pi.symm)
    intro u sh j
    let η := SigMap.set θ (freshName c.next) u
    have ext' : Ext L θ η := extSet h.made θ u
    have inc : ∀ x, L x → More L c x := fun _ => .inl
    have at_ : η.act (.global (freshName c.next)) = u := by rw [SigMap.act]; exact setHere ..
    have more := h.more kp.1 sh j
    have env := more.bind x.name (u := .global (freshName c.next)) (a := b)
      (.inr rfl) (kp.1.mono inc) (by rw [at_,ext'.act kp.1]; exact j)
    have inst : η.act (subst [.global (freshName c.next)] e) = subst [u] (θ.act e) := by
      rw [SigMap.actSub more.good.right.names.closed,List.map_cons,List.map_nil,at_,ext'.act kp.2]
    have fold : apps t (Expr.global (freshName c.next)::args).reverse =
        .app (apps t args.reverse) (.global (freshName c.next)) := by
      simp [apps,List.foldl_append]
    have recRead := ih world names globals (fun k i => inc k (sub k i)) (ext.trans ext' sub) env
      ⟨In.subst (xs := [.global (freshName c.next)]) (kp.2.mono inc) ⟨.inr rfl,trivial⟩,
        fun _ q => by cases q; rw [inst]; exact tp.ofPi.2 _ j⟩
      (by rw [fold]; exact ⟨live.mono inc,.inr rfl⟩)
    have input : inputs η ((x.name,.global (freshName c.next),b)::v.vars) =
        (x.name,u,θ.act b)::inputs θ v.vars := by
      change (_,η.act _,η.act _)::inputs η v.vars = _
      rw [at_,ext'.act kp.1,inputs_ext h.made ext']
    have app : η.act (apps t (Expr.global (freshName c.next)::args).reverse) =
        .app (θ.act (apps t args.reverse)) u := by
      rw [fold,SigMap.act,ext'.act live,at_]
    change Reads D Φ (inputs η ((x.name,.global (freshName c.next),b)::v.vars))
      (Closure.resume p ⟨inputs η ((x.name,.global (freshName c.next),b)::v.vars),xs,body⟩)
      (η.act _) (η.act _) at recRead
    rw [input,app,inst] at recRead
    exact recRead

/-- Scope checking is independent of whether the domain is inhabited. -/
def LiveBody (readBody : Expr → R Expr) :=
  ∀ {a v c r d L}, Made L v c → In L 0 a → readBody a v c = .ok (r,d) → In L 0 r

theorem unlift {L t} (k : In L 0 t) : lift 1 t = t := by
  rw [← runShift]
  have h := In.acted (L := L) (θ := ({} : Yuta.Metatheory.SigMap)) (fun _ _ => runGlobal ..)
    (fun i => .var (i+1)) k
  rwa [Yuta.Metatheory.SigMap.actId] at h

theorem directStep {readBody p z zs a v c r d}
    (q : Hints.direct readBody p (z::zs) a v c = .ok (r,d)) :
    ∃ k m b e y, settleIn v.w.defs c.facts a = .ok (.pi k m b e) ∧
      Hints.direct readBody p zs (subst [.global (freshName c.next)] e)
        {v with vars := (z.name,.global (freshName c.next),b)::v.vars} (c.more b) = .ok (y,d) ∧
      r = .lam k m b (replace (.global (freshName c.next)) (.var 0) 0 (lift 1 y)) := by
  rw [Hints.direct] at q
  obtain ⟨_,f,s,rest⟩ := runBind.mp q
  obtain ⟨ef,eq⟩ := runSettle s
  subst f
  split at rest
  · rename_i k m b e
    obtain ⟨_,_,fr,step⟩ := runBind.mp rest
    rw [runFresh] at fr; cases fr
    obtain ⟨y,_,inner,done⟩ := runBind.mp step
    cases done
    exact ⟨k,m,b,e,y,eq,inner,by rw [← runShift,runGlobal]⟩
  · cases rest

theorem directLive {readBody p ps a v c r d L} (live : LiveBody readBody)
    (h : Made L v c) (ka : In L 0 a)
    (q : Hints.direct readBody p ps a v c = .ok (r,d)) : In L 0 r := by
  induction ps generalizing a v c r L with
  | nil => rw [Hints.direct] at q; exact live h ka q
  | cons z zs ih =>
    obtain ⟨_,_,b,e,y,eq,run,rfl⟩ := directStep q
    have kp := settleIn' (fun k t j => (h.known.defs k t j).2.mono h.plain) h.prepared.scoped eq ka
    have inc : ∀ k, L k → More L c k := fun _ => .inl
    have m := h.more kp.1
    have env : Made (More L c) {v with vars := (z.name,.global (freshName c.next),b)::v.vars}
        (c.more b) := by
      refine m.view rfl rfl ?_
      intro w i
      cases i with
      | head => exact ⟨.inr rfl,kp.1.mono inc⟩
      | tail _ i => exact m.vars _ i
    have ky := ih env (In.subst (xs := [.global (freshName c.next)]) (kp.2.mono inc)
      ⟨.inr rfl,trivial⟩) run
    rw [unlift ky]
    exact ⟨kp.1,boundIn ky⟩

def DirectBody (D : Language) (Φ : Equations) (base : View) (readBody : Expr → R Expr)
    (body : Syn) (L₀ : String → Prop) (θ₀ : SigMap) :=
  ∀ {v c a r d L θ}, v.w = base.w → v.bodies = base.bodies →
    (∀ x f, Names v x f ↔ Names base x f) → Ext L₀ θ₀ θ →
    Here D.sig D.marks L θ v c → IsTy D.sig (One θ) L a → readBody a v c = .ok (r,d) →
    Reads D Φ (inputs θ v.vars) body (θ.act r) (θ.act a)

theorem directReads {D Φ base readBody body r L₀ θ₀ v c ps a d L θ p}
    (live : LiveBody readBody) (child : DirectBody D Φ base readBody body L₀ θ₀)
    (q : Hints.direct readBody p ps a v c = .ok (r,d))
    (world : v.w = base.w) (names : v.bodies = base.bodies)
    (globals : ∀ x f, Names v x f ↔ Names base x f)
    (sub : ∀ x, L₀ x → L x) (ext : Ext L₀ θ₀ θ)
    (h : Here D.sig D.marks L θ v c) (ty : IsTy D.sig (One θ) L a) :
    Reads D Φ (inputs θ v.vars) (Closure.resume p ⟨inputs θ v.vars,ps,body⟩)
      (θ.act r) (θ.act a) := by
  induction ps generalizing v c a r L θ with
  | nil =>
    rw [Hints.direct] at q
    exact child world names globals ext h ty q
  | cons z zs ih =>
    obtain ⟨k,m,b,e,y,run,inner,rfl⟩ := directStep q
    have eq := settleSame h.good.fits.names.closed h.good.fits.defs h.good.facts run
    have kp := settleIn' (fun k t j => (h.made.known.defs k t j).2.mono h.made.plain)
      h.made.prepared.scoped run ty.live
    have pi : Ev (θ.act a) (.pi k m (θ.act b) (θ.act e)) := by
      unfold Agree at eq
      rwa [SigMap.act] at eq
    have tp := (ty.mean θ rfl).conv pi
    change Reads D Φ _ (.lam p (z::zs) body) _ _
    refine .conv (.fn ?_) (.compute pi.symm)
    intro u sh j
    let η := SigMap.set θ (freshName c.next) u
    have ext' : Ext L θ η := extSet h.made θ u
    have inc : ∀ x, L x → More L c x := fun _ => .inl
    have at_ : η.act (.global (freshName c.next)) = u := by rw [SigMap.act]; exact setHere ..
    have more := h.more kp.1 sh j
    have env := more.bind z.name (u := .global (freshName c.next)) (a := b)
      (.inr rfl) (kp.1.mono inc) (by rw [at_,ext'.act kp.1]; exact j)
    have inst : η.act (subst [.global (freshName c.next)] e) = subst [u] (θ.act e) := by
      rw [SigMap.actSub more.good.right.names.closed,List.map_cons,List.map_nil,at_,ext'.act kp.2]
    have domain : IsTy D.sig (One η) (More L c) (subst [.global (freshName c.next)] e) :=
      ⟨In.subst (xs := [.global (freshName c.next)]) (kp.2.mono inc) ⟨.inr rfl,trivial⟩,
        fun _ q => by cases q; rw [inst]; exact tp.ofPi.2 _ j⟩
    have ky := directLive live env.made domain.live inner
    have recRead := ih inner world names globals (fun k i => inc k (sub k i)) (ext.trans ext' sub) env domain
    have input : inputs η ((z.name,.global (freshName c.next),b)::v.vars) =
        (z.name,u,θ.act b)::inputs θ v.vars := by
      change (_,η.act _,η.act _)::inputs η v.vars = _
      rw [at_,ext'.act kp.1,inputs_ext h.made ext']
    change Reads D Φ (inputs η ((z.name,.global (freshName c.next),b)::v.vars))
      (Closure.resume p ⟨inputs η ((z.name,.global (freshName c.next),b)::v.vars),zs,body⟩)
      (η.act y) (η.act _) at recRead
    rw [input,inst] at recRead
    refine .compare recRead (.equal (.compute ?_))
    rw [unlift ky,SigMap.act]
    refine Ev.beta.trans ?_
    rw [← runPlug]
    exact (show Yuta.Metatheory.run (plug [u]) (θ.act (replace (.global (freshName c.next)) (.var 0) 0 y)) = η.act y from
      boundAct h.good.right.names.closed sh ky) ▸ Ev.refl _

/-- Both successful paths give the same unannotated source rule.
The kernel obligation is an implication about *every* locally checked
term. Neither the origin nor a property of the table is an input. -/
theorem lambdaReads {D Φ readBody body v c ps a d L θ p r b} (H : Hints)
    (q : Hints.lambda H p ps body a readBody v c = .ok ((r,b),d))
    (h : Here D.sig D.marks L θ v c) (ty : IsTy D.sig (One θ) L a)
    (live : LiveBody readBody) (child : DirectBody D Φ v readBody body L θ)
    (steps : ∀ t, Hints.TypedAt v c t a → BodySteps D Φ v readBody body t L θ) :
    d = c ∧ b = a ∧ In L 0 r ∧ Reads D Φ (inputs θ v.vars) (.lam p ps body) (θ.act r) (θ.act a) := by
  obtain ⟨state,goal,ok⟩ := Hints.lambda_sound H q
  have wrap : Reads D Φ (inputs θ v.vars) (Closure.resume p ⟨inputs θ v.vars,ps,body⟩)
      (θ.act r) (θ.act a) → Reads D Φ (inputs θ v.vars) (.lam p ps body) (θ.act r) (θ.act a) := by
    cases ps with
    | nil => exact fun b => .unitFn b
    | cons => exact id
  refine ⟨state,goal,?_⟩
  rcases ok with ⟨_,run⟩ | ⟨j,ls,_,run,tests⟩
  · exact ⟨directLive live h.made ty.live run,
      wrap (directReads live child run rfl rfl (fun _ _ => Iff.rfl) (fun _ i => i) (.refl _ _) h ty)⟩
  · have k := j.1 L h.made
    exact ⟨k,wrap (belowReads p (steps r j) (Hints.under_cover run tests)
      rfl rfl (fun _ _ => Iff.rfl) (fun _ i => i) (.refl _ _) h ty k)⟩

#print axioms lambdaReads
#print axioms belowReads
#print axioms directReads
end Surface.Reread.Judgement
