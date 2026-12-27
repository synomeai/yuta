import Yuta.Surface.Origins

/-! Entries carried through equality testing and every retry of a body. -/
namespace Surface.Reread.Judgement
open UK2 UK3
variable {α β : Type} {v : View} {c d : Case} {x : R Unit} {ws : Table}

theorem Tracks.allM {f : α → R Bool} (h : ∀ a, Tracks (f a)) : ∀ xs, Tracks (List.allM f xs)
  | [] => .pure _
  | a::xs => by
    rw [List.allM]
    exact (h a).bind fun b => by cases b; exact .pure _; exact Tracks.allM h xs

theorem Tracks.findM {f : α → R Bool} (h : ∀ a, Tracks (f a)) : ∀ xs, Tracks (List.findM? f xs)
  | [] => .pure _
  | a::xs => by
    rw [List.findM?]
    exact (h a).bind fun b => by cases b; exact Tracks.findM h xs; exact .pure _

theorem Tracks.filterM {f : α → R Bool} (h : ∀ a, Tracks (f a)) (xs) : Tracks (List.filterM f xs) := by
  have aux : ∀ ys acc, Tracks (List.filterAuxM f ys acc) := by
    intro ys
    induction ys with
    | nil => exact fun acc => .pure _
    | cons a ys ih =>
      intro acc
      rw [List.filterAuxM]
      exact (h a).bind fun _ => ih _
  exact (aux xs []).bind fun _ => .pure _

theorem Tracks.holds {work} : Tracks (equal.holds work) := by
  intro v c base h
  rw [holdsRun]
  exact h

theorem Tracks.stuck {f : Expr → R (Option Expr)} (h : ∀ u, Tracks (f u)) :
    ∀ u, Tracks (stuckOn f u) := by
  intro u
  induction u using Expr.rec (motive_2 := fun _ => True) with
  | nil | cons => trivial
  | _ => rw [stuckOn] <;> first | solve | simp | tracks

attribute [local irreducible] deep equal.holds Reread.fresh Reread.settle Reread.waits goesOn stuckOn
macro "eqTracks" ih:ident : tactic => `(tactic| repeat first
  | exact $ih _ _
  | exact Tracks.holds | exact Tracks.quiet .read | exact Tracks.quiet .get
  | exact (Quiet.waits _).tracks | exact (Quiet.settle _).tracks
  | exact (track deep).goesOn _ | exact Tracks.pure _
  | assumption | refine Tracks.stuck (fun _ => ?_) _
  | refine Tracks.allM (fun _ => ?_) _ | refine Tracks.filterM (fun _ => ?_) _
  | refine Tracks.findM (fun _ => ?_) _ | refine Tracks.freshBind fun _ => ?_
  | refine Tracks.bind ?_ fun _ => ?_ | split | dsimp only)

set_option maxHeartbeats 2000000 in
theorem trackEqual : ∀ n l r, Tracks (equal n l r)
  | 0,_,_ => .deep_
  | n+1,l,r => by
    have ih := trackEqual n
    rw [equal]
    dsimp only
    eqTracks ih


theorem trackEqualAt : ∀ n a l r, Tracks (equalAt n a l r)
  | 0,_,_,_ => .deep_
  | _+1,_,_,_ => by
    rw [equalAt]
    refine .bind (trackEqual _ _ _) fun _ => ?_
    split
    · exact .pure _
    refine .bind (Quiet.settle _).tracks fun _ => ?_
    split
    · exact .freshBind fun _ => .holds
    · exact .pure _

theorem trackSame (p name e a t) : Tracks (sameBody p name e a t) := by
  unfold sameBody
  refine .bind ((track deep).check _ _) fun _ => .bind (trackEqualAt _ _ _ _) fun _ => ?_
  tracks

/-- A retry begins with exactly the table delivered by the interrupted read. -/
theorem Tracks.child {u b ss y z} (tr : Tracks x) (prior : Trail [] c.waiting)
    (ask : x v c = .error (.open_ u b ws))
    (plan : shapes u b v (c.keep ws) = .ok (ss,d))
    (mem : y ∈ ss) (run : y v (c.keep ws) = .ok ((),z)) :
    Trail [] ({z with next := c.next} : Case).waiting := by
  change Trail [] z.waiting
  rw [(shapesSteady plan y mem v (c.keep ws) _ _ run).1]
  exact tr.stopped ask prior

/-- Start at the original call and follow only branches of the actual request. -/
inductive Visit (x : R Unit) (v : View) (first : Case) : Case → Prop where
  | start : Visit x v first first
  | next {c u b ws ss d y z} : Visit x v first c →
      x v c = .error (.open_ u b ws) →
      shapes u b v (c.keep ws) = .ok (ss,d) →
      y ∈ ss → y v (c.keep ws) = .ok ((),z) → Visit x v first {z with next := c.next}

theorem Visit.trail {first} (h : Visit x v first c) (tr : Tracks x) (empty : first.waiting = []) :
    Trail [] c.waiting := by
  induction h with
  | start => rw [empty]; exact .start
  | next _ ask plan mem run ih => exact tr.child ih ask plan mem run

theorem Visit.recorded {first p name e a t f} (empty : first.waiting = [])
    (h : Visit (sameBody p name e a t) v first c) (i : f ∈ c.waiting) :
    ∃ old, Trail [] old ∧ Origin old f ∧ f::old <:+ c.waiting :=
  (h.trail (trackSame p name e a t) empty).origin i

theorem Visit.covered {first} (h : Visit x v first c) (tree : Covered x v first) :
    Covered x v c := by
  induction h with
  | start => exact tree
  | next _ ask plan mem run ih =>
    cases ih with
    | holds q | never q => rw [q] at ask; cases ask
    | opened q plan' _ child =>
      cases q.symm.trans ask
      cases plan'.symm.trans plan
      exact child _ mem _ run

/-- An actual retry has a complete continuation, and its next table, even
on a request or contradiction, contains only checked registrations. -/
theorem Visit.complete {first p name e a t n out} (empty : first.waiting = [])
    (ok : everywhere n (sameBody p name e a t) v first = .ok out)
    (h : Visit (sameBody p name e a t) v first c) :
    Covered (sameBody p name e a t) v c ∧ Trail [] c.waiting ∧
    ResultTrail [] (sameBody p name e a t v c) := by
  have tr := trackSame p name e a t
  have prior := h.trail tr empty
  exact ⟨h.covered (everywhereCovers ok),prior,tr v c [] prior⟩

#print axioms Visit.complete
#print axioms trackEqual
#print axioms trackSame
#print axioms Visit.recorded

end Surface.Reread.Judgement
