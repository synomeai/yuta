import Yuta.Surface.Extraction

/-! The connection between a complete run, its actual retries and the
source judgement. -/
namespace Surface.Reread.Judgement
open UK2 UK3
open _root_.Param (Sig Declared)
open OneContext.Moves (El)

variable {s : Sig} {M : Marks} {all : List Module} {L : String → Prop}
  {v : View} {c first d : Case} {θ : SigMap} {x : R Unit} {Φ : Facts}

/-- The extra condition on the view already follows from Sees, before
the use of the source evaluation in the body theorem. -/
def ExtractsNamed (s : Sig) (M : Marks) (fragment : View → Syn → Expr → Prop) :=
  Extracts s M (fun v e a => (∀ x f, Names v x f → (x == "refl") = false) ∧ fragment v e a)

theorem ExtractsNamed.bodies {fragment} (h : ExtractsNamed s M fragment) :
    BodyRule s M all fragment := by
  intro hs v c L θ p name e a t y home K N ρ w H ka kt ok frag seen ev
  exact Extracts.bodies h H ka kt ok ⟨fun x f nm => (seen.knows x f nm).1,frag⟩ seen ev

/-- Good supplies the case equations. The surrounding source facts need
only be true and can be carried unchanged under a binder. -/
structure AtRetry (s : Sig) (M : Marks) (v : View)
    (L : String → Prop) (θ : SigMap) (c : Case) (Φ : Facts) : Prop where
  valid : TrueAt Φ
  frame : ∃ L' η, (∀ k, L k → L' k) ∧ Ext L θ η ∧
    Here s M L' η v c

theorem AtRetry.initial (h : Here s M L θ v first) :
    AtRetry s M v L θ first (facts θ first.facts) :=
  ⟨factsTrue h.good.facts,
    L,θ,fun _ i => i,.refl _ _,h⟩

/-- A request describes a value in the case which will be retried. -/
def TypedRequest (s : Sig) (M : Marks) (v : View) (L : String → Prop) (θ : SigMap)
    (c : Case) (u b : Expr) :=
  ∃ L' η, (∀ k, L k → L' k) ∧ Ext L θ η ∧ Here s M L' η v c ∧
    In L' 0 u ∧ In L' 0 b ∧ El s.fams (η.act u) (η.act b)

theorem AtRetry.opened {ss u b} (D : Declared s) (full : s.holes = [])
    (typed : TypedRequest s M v L θ c u b)
    (plan : shapes u b v c = .ok (ss,d))
    (fine : ∀ y ∈ ss, y v c = .error .impossible ∨ ∃ z, y v c = .ok ((),z)) :
    Cover Φ (fun Ψ => ∃ y ∈ ss, ∃ z, y v c = .ok ((),z) ∧
      AtRetry s M v L θ {z with next := c.next} (Ψ ++ Φ)) := by
  obtain ⟨J,ξ,sub,ext,H,ku,kb,j⟩ := typed
  intro valid
  obtain ⟨y,i,z,K,η,run,sub',ext',m,g,same⟩ :=
    shapesCover D full H.made H.good ku kb j plan fine
  have marked : Marked M η v z.env.families := by
    rw [shapesSteady plan y i v _ _ _ run]
    exact H.marked.on ext'.fam
  have good : TrueAt (facts η z.facts ++ Φ) := fun f mem =>
    (List.mem_append.mp mem).elim (factsTrue g.facts f) (valid f)
  refine ⟨_,⟨y,i,z,run,?_⟩,good⟩
  rw [← same]
  exact ⟨good,K,η,fun k h => sub' k (sub k h),ext.trans ext' sub,⟨m,g,marked⟩⟩

variable {hs : Hints} {p : Pos} {name : String} {e : Syn} {a t : Expr}

/-- The remaining local obligations are restricted to actual retries
of this body. Neither the plan nor the selection of a branch is an
obligation for the term reader. -/
theorem fromVisits {out} (D : Declared s) (full : s.holes = [])
    (H : Here s M L θ v first)
    (ok : everywhere 256 (sameBody hs p name e a t) v first = .ok out)
    (leaf : ∀ {c Φ r}, AtRetry s M v L θ c Φ →
      sameBody hs p name e a t v c = .ok r →
      ∃ u, Reads (language s M v θ) Φ (inputs θ v.vars) e u (θ.act a) ∧
        Same (language s M v θ) Φ (θ.act a) (θ.act t) u)
    (dead : ∀ {c Φ}, AtRetry s M v L θ c Φ →
      sameBody hs p name e a t v c = .error .never → ¬ TrueAt Φ)
    (request : ∀ {c Φ u b}, AtRetry s M v L θ c Φ →
      sameBody hs p name e a t v c = .error (.open_ u b) → TypedRequest s M v L θ c u b) :
    Reads (language s M v θ) (facts θ first.facts) (inputs θ v.vars) e (θ.act t) (θ.act a) := by
  refine Steps.extract ?_ (AtRetry.initial H) ok
  exact ⟨leaf,dead,fun r q => AtRetry.opened D full (request r q)⟩

#print axioms fromVisits
#print axioms ExtractsNamed.bodies
#print axioms AtRetry.opened
end Surface.Reread.Judgement
