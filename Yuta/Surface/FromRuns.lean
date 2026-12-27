import Yuta.Surface.Retries

/-! The connection between a complete run, its actual retries and the
source judgement. The operational table stays on the execution side. -/
namespace Surface.Reread.Judgement
open UK2 UK3
open _root_.Param (Sig Declared)
open Derivation (atSplit)
open OneContext.Moves (El)

variable {s : Sig} {M : Marks} {all : List Module} {L : String → Prop}
  {v : View} {c first d : Case} {θ : SigMap} {x : R Unit} {Φ : Facts}

/-- The extra condition on the view already follows from Sees, before
the use of the source evaluation in the body theorem. -/
def ExtractsNamed (s : Sig) (M : Marks) (fragment : View → Syn → Expr → Prop) :=
  Extracts s M (fun v e a => (∀ x f, Names v x f → (x == "refl") = false) ∧ fragment v e a)

theorem ExtractsNamed.bodies {fragment} (h : ExtractsNamed s M fragment) :
    BodyRule s M all fragment := by
  intro v c L θ p name e a t y home K N ρ w H st ka kt ok frag seen ev
  exact Extracts.bodies h H st ka kt ok ⟨fun x f nm => (seen.knows x f nm).1,frag⟩ seen ev

/-- The semantic case need only agree with the execution on the data
observed by shapes. In particular, it need not assign values to the
private slots carried by the execution. -/
structure AtRetry (s : Sig) (M : Marks) (v : View) (x : R Unit) (first : Case)
    (L : String → Prop) (θ : SigMap) (c : Case) (Φ : Facts) : Prop where
  visit : Visit x v first c
  trail : Trail [] c.waiting
  valid : TrueAt Φ
  frame : ∃ e L' η, atSplit e = atSplit c ∧ (∀ k, L k → L' k) ∧ Ext L θ η ∧
    Here s M L' η v e ∧ ∀ q ∈ facts η e.facts, q ∈ Φ

theorem AtRetry.initial (h : Here s M L θ v first) (empty : first.waiting = []) :
    AtRetry s M v x first L θ first (facts θ first.facts) :=
  ⟨.start,by rw [empty]; exact .start,factsTrue h.good.facts,
    first,L,θ,rfl,fun _ i => i,.refl _ _,h,fun _ i => i⟩

/-- Membership can be proved in any frame with the right projection.
It need not hold under an arbitrary interpretation of the waiting table. -/
def TypedRequest (s : Sig) (M : Marks) (v : View) (L : String → Prop) (θ : SigMap)
    (c : Case) (u b : Expr) :=
  ∃ e L' η, atSplit e = atSplit c ∧ (∀ k, L k → L' k) ∧ Ext L θ η ∧ Here s M L' η v e ∧
    In L' 0 u ∧ In L' 0 b ∧ El s.fams (η.act u) (η.act b)

theorem AtRetry.opened {ws ss u b} (D : Declared s) (full : s.holes = [])
    (tr : Tracks x) (r : AtRetry s M v x first L θ c Φ)
    (ask : x v c = .error (.open_ u b ws))
    (typed : TypedRequest s M v L θ c u b)
    (plan : shapes u b v (c.keep ws) = .ok (ss,d))
    (fine : ∀ y ∈ ss, y v (c.keep ws) = .error .impossible ∨ ∃ z, y v (c.keep ws) = .ok ((),z)) :
    Cover Φ (fun Ψ => ∃ y ∈ ss, ∃ z, y v (c.keep ws) = .ok ((),z) ∧
      AtRetry s M v x first L θ {z with next := c.next} (Ψ ++ Φ)) := by
  obtain ⟨e,J,ξ,proj,sub,ext,H,ku,kb,j⟩ := typed
  intro valid
  obtain ⟨_,⟨y,i,z,run,f,K,η,same,sub',ext',m,g,rfl⟩,good⟩ :=
    openedCover D full H.made H.good proj ku kb j plan fine valid
  have fam : f.env.families = e.env.families :=
    (congrArg Derivation.ContextOfSplit.families same).trans
      ((shapesSteady plan y i v _ _ _ run).2.trans
        (congrArg Derivation.ContextOfSplit.families proj.symm))
  have marked : Marked M η v f.env.families := by
    rw [fam]
    exact H.marked.on ext'.fam
  exact ⟨_,⟨y,i,z,run,.next r.visit ask plan i run,tr.child r.trail ask plan i run,good,
    f,K,η,same,fun k h => sub' k (sub k h),ext.trans ext' sub,⟨m,g,marked⟩,
    fun _ h => List.mem_append_left _ h⟩,good⟩

/-- The two sources of unreachable in the term reader. An intermediate
expression still needs a member of its type, even on this path. -/
inductive DeadEnd (s : Sig) (v : View) : Prop where
  | empty {J η e t k ix i b f} :
      Made J v e → Good J η s v e →
      Is s (Now s (· = η) J v e) J t (.fam k ix) →
      v.w.instOf k ix = some i → i.opaque_ = false →
      e.env.families.lookup k = some (b,f) → f.rows.isEmpty = true → DeadEnd s v
  | clash {J η e t k ix b f l i xs r j ys} :
      Made J v e → Good J η s v e →
      Is s (Now s (· = η) J v e) J t (.fam k (ix ++ [.intro l i xs,.intro r j ys])) →
      e.env.families.lookup k = some (b,f) → isEq k = true → (i == j) ≠ true → DeadEnd s v

theorem DeadEnd.absurd (D : Declared s) (full : s.holes = []) (h : DeadEnd s v) : False := by
  cases h with
  | empty m g j inst o found rows =>
    exact emptyType D full m j inst o found rows _ g rfl
  | clash m g j found eq ne =>
    have same := eqSays D full m found eq j _ ⟨rfl,g⟩
    simp only [Agree,SigMap.act,OneContext.Many.erase] at same
    exact ne (by simpa using (OneContext.Moves.Even.ofIntro same).2.1)

variable {p : Pos} {name : String} {e : Syn} {a t : Expr}

/-- The remaining local obligations are restricted to actual retries
of this body. Neither the plan nor the selection of a branch is an
obligation for the term reader. -/
theorem fromVisits {out} (D : Declared s) (full : s.holes = [])
    (H : Here s M L θ v first) (empty : first.waiting = [])
    (ok : everywhere 256 (sameBody p name e a t) v first = .ok out)
    (leaf : ∀ {c Φ r}, AtRetry s M v (sameBody p name e a t) first L θ c Φ →
      sameBody p name e a t v c = .ok r →
      ∃ u, Reads (language s M v θ) Φ (inputs θ v.vars) e u (θ.act a) ∧
        Same (language s M v θ) Φ (θ.act a) (θ.act t) u)
    (dead : ∀ {c Φ ws}, AtRetry s M v (sameBody p name e a t) first L θ c Φ →
      sameBody p name e a t v c = .error (.never ws) → DeadEnd s v)
    (request : ∀ {c Φ u b ws}, AtRetry s M v (sameBody p name e a t) first L θ c Φ →
      sameBody p name e a t v c = .error (.open_ u b ws) → TypedRequest s M v L θ c u b) :
    Reads (language s M v θ) (facts θ first.facts) (inputs θ v.vars) e (θ.act t) (θ.act a) := by
  refine Steps.extract ?_ (AtRetry.initial (x := sameBody p name e a t) H empty) ok
  exact ⟨leaf,fun r q _ => (dead r q).absurd D full,
    fun r q => r.opened D full (trackSame p name e a t) q (request r q)⟩

#print axioms DeadEnd.absurd
#print axioms fromVisits
#print axioms ExtractsNamed.bodies
#print axioms AtRetry.opened
end Surface.Reread.Judgement
