import Yuta.Surface.ReadFunction

/-! What a delayed beta step preserves, even at a function result. -/
namespace Surface.Reread.Judgement
open UK2 UK3
open Meaning (applyAt evalAt)
open OneContext.Moves (El Shut Ev)
open _root_.Param (Sig)

variable {S : Scope} {L J : String → Prop} {θ η : SigMap} {v : View} {c d : Case}
  {n : Nat} {f : Waiting} {x X B r : Expr}

theorem beginBody {s : Sig} {M} (h : Here s M L θ v c) (empty : c.waiting = [])
    (named : ∀ x f, Names v x f → (x == "refl") = false) :
    Begin ⟨language s M v θ,facts θ c.facts,v⟩ L θ v c := by
  refine ⟨⟨h,factsTrue h.good.facts,by rw [empty]; exact .nil,?_⟩,rfl,?_⟩
  · intro x f i
    exact ⟨named x f i,f,i,rfl,rfl⟩
  · exact fun _ i => ⟨(h.made.vars _ i).1,(h.made.vars _ i).2,
      fun _ eq => by cases eq; exact h.good.vars _ i⟩

/-- A single source evaluation witnesses both sides. The environment
is the one stored in the slot, not the view of the caller. -/
def Observed (S : Scope) (θ : SigMap) (f : Waiting) (x X B t : Expr) :=
  ∀ {all home K N ρ w y}, let budget := K + cost N + 1 + cost 1
    Globals S.D all home budget →
    Values S.D all budget ρ (inputs θ f.view.vars) →
    Relates S.D all (K + cost N) w (θ.act x) (θ.act X) →
    applyAt all N ((Derivation.closure f).value home ρ) [w] = some y →
    let A := UK2.subst [θ.act x] (θ.act B)
    Relates S.D all K y (.app (θ.glob f.name) (θ.act x)) A ∧ Relates S.D all K y t A

theorem Residual.observed {k m} (h : Begin S L θ v c)
    (i : f ∈ c.waiting) (ty : settle f.type v c = .ok (.pi k m X B,c))
    (arg : Is S.D.sig (One θ) L x X) (a : Advance S L θ c J η d)
    (res : Residual S θ f x X B J η r) : Observed S θ f x X B (η.act r) := by
  obtain ⟨z,zs,ps,_,read⟩ := res
  obtain ⟨_,live,eq⟩ := h.localHere.settles ty (h.here.made.scope _ i).2.2.2.1
  unfold Agree at eq
  rw [SigMap.act] at eq
  rw [SigMap.actSub a.stage.here.good.right.names.closed,List.map_cons,List.map_nil,
    a.ext.act arg.live,a.ext.act live.2] at read
  intro all home K N ρ w y budget g env val ap
  have proof := (h.table.lookup i).2.source
  have fn : Relates S.D all (K + cost N + 1) ((Derivation.closure f).value home ρ)
      (θ.glob f.name) (θ.act f.type) := by
    refine proof.sound (N := 1) h.valid g env ?_
    simp [Derivation.Closure.value,Derivation.closure,ps,evalAt]
  constructor
  · exact (At.conv fn (.refl _) (Ev.symm (show Ev _ (.pi k m (θ.act X) (θ.act B)) from eq))).app (Nat.lt_succ_self _) (h.here.good.shut arg.live)
      (arg.mean θ rfl) val ap
  · have vars : Values S.D all (K + cost N) ((nameOf z,w)::ρ)
        ((nameOf z,θ.act x,θ.act X)::inputs θ f.view.vars) :=
      .cons val (env.down (by unfold budget; omega))
    simp only [Derivation.Closure.value,Derivation.closure,ps,List.map_cons,← nameParam] at ap
    cases N with
    | zero => cases ap
    | succ n =>
      rw [applyAt.eq_def] at ap
      dsimp only at ap
      cases zs with
      | nil =>
        obtain ⟨y',q,p⟩ := Option.bind_eq_some_iff.mp ap
        rw [applyNil] at p
        cases p
        have le : cost n ≤ cost (n+1) := costMono (Nat.le_succ n)
        exact read.sound (N := n) h.valid (g.down (by unfold budget; omega)) (vars.down (by omega)) q
      | cons z' zs =>
        simp only [List.map_cons,applyNil] at ap
        cases ap
        exact read.sound (N := n+1) h.valid (g.down (by unfold budget; omega)) vars
          (by simp [resume,evalAt])

#print axioms beginBody
#print axioms Residual.observed
end Surface.Reread.Judgement
