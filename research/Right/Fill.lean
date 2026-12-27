import research.Right.Claims

/-! What Filled alone buys at the boundary between check and equalAt.
Follow just the branches requested by check. A successful reading may
still contain waiting constants. There is deliberately no claim about
the subsequent comparisons under equal.holds. -/
namespace Right.Fill
open Surface Surface.Reread
open UK2 (Expr)
open UK3 (In)
open _root_.Param (Sig Declared)
open OneContext.Moves (El)
open Meaning (evalAt)

/-- Only cases reached by opening the checked source expression. -/
inductive Reach (v : View) (b : Syn) (a : Expr) (start : Case) : Case → Prop
  | root : Reach v b a start start
  | step : Reach v b a start c →
      Reread.check deep b a v c = .error (.open_ t A ws) →
      shapes t A v c = .ok (ss,d) → y ∈ ss → y v c = .ok ((),e) →
      Reach v b a start {e with next := c.next}

structure Feasible (s : Sig) (v : View) (b : Syn) (a : Expr) (start : Case) : Prop where
  opened : ∀ {c t A ws}, Reach v b a start c →
    Reread.check deep b a v c = .error (.open_ t A ws) → Filled s ws
  never : ∀ {c ws}, Reach v b a start c →
    Reread.check deep b a v c = .error (.never ws) → Filled s ws
  done : ∀ {c r d}, Reach v b a start c →
    Reread.check deep b a v c = .ok (r,d) → Filled s d.waiting

variable {s : Sig} {M : Marks} {L : String → Prop} {θ : SigMap}
  {v : View} {b : Syn} {a t : Expr} {start : Case} {p : Pos} {name : String}

theorem noSkip (D : Declared s) (full : s.holes = []) (H : Here s M L θ v start)
    (ka : IsTy s (One θ) L a) {ws}
    (q : Reread.check deep b a v start = .error (.never ws)) : ¬ Filled s ws :=
  ((reads D full deep).check _ _ H.made (ka.on toNow)).never _ q |>.2 θ H.good rfl

/-- In a good interpretation one can reach a successful source reading,
and supply members for its waiting names. This does not identify those
members with the closures produced by source evaluation. -/
theorem member (D : Declared s) (full : s.holes = []) (H : Here s M L θ v start)
    (ka : IsTy s (One θ) L a) (st : start.waiting = [])
    (h : Covered (sameBody p name b a t) v start) (fill : Feasible s v b a start) :
    ∃ c r d L' η, Reach v b a start c ∧ Reread.check deep b a v c = .ok (r,d) ∧
      Filled s d.waiting ∧ Ext L θ η ∧ Good L' η s v d ∧ El s.fams (η.act r) (θ.act a) := by
  suffices go : ∀ {c}, Covered (sameBody p name b a t) v c → Reach v b a start c →
      ∀ {L' θ'}, (∀ k, L k → L' k) → Ext L θ θ' → Made L' v c → Good L' θ' s v c →
      c.waiting = [] → ∃ e r d L₂ η, Reach v b a start e ∧ Reread.check deep b a v e = .ok (r,d) ∧
        Filled s d.waiting ∧ Ext L θ η ∧ Good L₂ η s v d ∧ El s.fams (η.act r) (θ.act a) from
    go h .root (fun _ a => a) (.refl _ _) H.made H.good st
  intro c cov
  induction cov with
  | holds q =>
    intro reach L' θ' w x m g _
    unfold sameBody at q
    obtain ⟨r,d,qr,_⟩ := runBind.mp q
    have k : IsTy s (One θ') L' a :=
      ⟨ka.live.mono w,fun _ e => by cases e; rw [x.act ka.live]; exact ka.mean θ rfl⟩
    have f := fill.done reach qr
    obtain ⟨L₂,gr,_,_,ok⟩ := ((reads D full deep).check _ _ m (k.on toNow)).ok _ _ qr
    obtain ⟨η,x',g',j⟩ := ok θ' g rfl f
    have z := x.trans x' w
    exact ⟨_,_,_,_,_,reach,qr,f,z,g',by rw [← z.act ka.live]; exact j⟩
  | never q | opened q _ _ _ _ =>
    intro reach L' θ' w x m g st'
    have k : IsTy s (One θ') L' a :=
      ⟨ka.live.mono w,fun _ e => by cases e; rw [x.act ka.live]; exact ka.mean θ rfl⟩
    have read := (reads D full deep).check b a m (k.on toNow)
    unfold sameBody at q
    rcases runError q with qr | ⟨r,d,qr,_⟩
    · first
      | exact ((read.never _ qr).2 θ' g rfl (fill.never reach qr)).elim
      | rename_i _ _ _ _ _ shape fine _ ih
        obtain ⟨_,ku,kA,z⟩ := read.opened _ _ _ qr
        obtain ⟨y,i,e,L₂,η,run,w',x',m',g',n⟩ := shapesCover D full m g
          (ku.mono fun _ h => h.1) (kA.mono fun _ h => h.1)
          (z θ' g rfl (fill.opened reach qr)) shape fine
        exact ih y i e run (.step reach qr shape i run) (fun k h => w' k (w k h))
          (x.trans x' w) (m'.again n) ⟨g'.right,g'.facts,g'.typed,g'.vars⟩
          ((shapesSteady shape y i _ _ _ _ run).1.trans st')
    · have f := fill.done reach qr
      obtain ⟨L₂,_,_,_,ok⟩ := read.ok _ _ qr
      obtain ⟨η,x',g',j⟩ := ok θ' g rfl f
      have z := x.trans x' w
      exact ⟨_,_,_,_,_,reach,qr,f,z,g',by rw [← z.act ka.live]; exact j⟩

/-- Inhabitation alone at this boundary does not suffice for the semantic
step. See Right.Outer.refute and the global example Right.Nested.refute. -/
def LocalGoal : Prop :=
  ∀ {s : Sig} {M : Marks} {all : List Module} {L θ v c b a t p name m ρ J N o},
    Declared s → s.holes = [] → Here s M L θ v c → c.waiting = [] →
    Is s (One θ) L t a → Covered (sameBody p name b a t) v c →
    Feasible s v b a c → Sees s M all m (J+cost N) θ v ρ →
    evalAt all N m ρ b = some o → At s M all J o (θ.act t) (θ.act a)
#print axioms member
end Right.Fill
