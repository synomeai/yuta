import Yuta.Surface.HintSound

/-! Reading a body once and testing the resulting leaves has the same
coverage obligation as a comparison inside each branch. -/
namespace Surface.Reread.Hints
open Yuta.Term Yuta.Metatheory

private theorem mapRows {α β} {f : α → Except Stop β} {xs : List α} {ys}
    (q : xs.mapM f = .ok ys) : ∀ x ∈ xs, ∃ y ∈ ys, f x = .ok y := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    rw [List.mapM_cons] at q
    cases a : f x with
    | error => rw [a] at q; cases q
    | ok y =>
      rw [a] at q
      cases b : xs.mapM f with
      | error => rw [b] at q; cases q
      | ok zs =>
        rw [b] at q; cases q
        intro u i
        cases i with
        | head => exact ⟨y,.head _,a⟩
        | tail _ i =>
          obtain ⟨z,j,e⟩ := ih b _ i
          exact ⟨z,.tail _ j,e⟩

/-- Specification of an individual comparison, with no lookup. -/
def atLeaf (base : View) (x : R Expr) (t : Expr) (args : List Expr) (a : Expr) : R Unit := fun v c =>
  match x v c with
  | .ok (r,d) =>
    if same base t ⟨args,a,r,d⟩ then .ok ((),d) else .error (.wrong "different")
  | .error e => .error e

private theorem rowResult {rows : Except Stop (List (List Leaf))} {ls}
    (h : (rows >>= fun rs => pure rs.flatten) = .ok ls) :
    ∃ rs, rows = .ok rs ∧ ls = rs.flatten := by
  cases rows with
  | error => cases h
  | ok => cases h; exact ⟨_,rfl,rfl⟩

theorem leaves_cover {base n x args a v c ls t}
    (ok : leaves n x args a v c = .ok ls)
    (test : ∀ l ∈ ls, same base t l = true) : Covered (atLeaf base x t args a) v c := by
  induction n using Nat.strongRecOn generalizing c ls with
  | ind n ih =>
    unfold leaves at ok
    split at ok
    · rename_i r d run
      cases ok
      refine .holds (r := ((),d)) ?_
      simp only [atLeaf,run,test _ (.head _),ite_true]
    · rename_i run
      exact .never (by simp only [atLeaf,run])
    · rename_i u b run
      cases n with
      | zero => cases ok
      | succ m =>
        cases p : shapes u b v c with
        | error => rw [p] at ok; cases ok
        | ok y =>
          obtain ⟨ss,d⟩ := y
          rw [p] at ok
          let row := fun (shape : R Unit) => match shape v c with
            | .error .impossible => Except.ok []
            | .error e => Except.error e
            | .ok (_,s) => leaves m x args a v {s with next := c.next}
          obtain ⟨rs,q,rfl⟩ := rowResult (ls := ls) (rows := ss.mapM row) ok
          refine .opened (by simp only [atLeaf,run]) p (fun s i => ?_) (fun s i e z => ?_)
          · obtain ⟨_,_,r⟩ := mapRows q s i
            unfold row at r
            split at r
            · exact .inl ‹_›
            · cases r
            · exact .inr ⟨_,‹_›⟩
          · obtain ⟨ys,j,r⟩ := mapRows q s i
            unfold row at r
            rw [z] at r
            exact ih m (Nat.lt_succ_self _) r (fun l k => test l (List.mem_flatten.mpr ⟨ys,j,k⟩))
    · cases ok

theorem atLeaf_ok {base x t args a v c y} (ok : atLeaf base x t args a v c = .ok y) :
    ∃ r, x v c = .ok (r,y.2) ∧ Compared base t ⟨args,a,r,y.2⟩ := by
  unfold atLeaf at ok
  split at ok
  · rename_i r d q
    split at ok
    · rename_i yes; cases ok; exact ⟨r,q,same_sound yes⟩
    · cases ok
  · cases ok

/-- The comparison uses the original view. Only the source reading
extends its variables as it passes each binder. -/
inductive Below (base : View) (readBody : Expr → R Expr) (t : Expr) :
    View → Case → List Param → Expr → List Expr → Prop where
  | body : Covered (atLeaf base (readBody a) t args.reverse a) v c →
      Below base readBody t v c [] a args
  | param : settleIn v.w.defs c.facts a = .ok (.pi k m b e) →
      Below base readBody t {v with vars := (x.name,.global (freshName c.next),b)::v.vars}
        (c.more b) xs (subst [.global (freshName c.next)] e) (.global (freshName c.next)::args) →
      Below base readBody t v c (x::xs) a args

theorem under_cover {base readBody p ps a args v c ls d t}
    (q : under readBody p ps a args v c = .ok (ls,d))
    (test : ∀ l ∈ ls, same base t l = true) :
    Below base readBody t v c ps a args := by
  induction ps generalizing a args v c with
  | nil =>
    simp only [under] at q
    cases r : leaves 256 (readBody a) args.reverse a v c with
    | error => rw [r] at q; cases q
    | ok => rw [r] at q; cases q; exact .body (leaves_cover r test)
  | cons x xs ih =>
    rw [under] at q
    obtain ⟨_,d₁,settled,rest⟩ := runBind.mp q
    obtain ⟨ed,eq⟩ := runSettle settled
    subst d₁
    split at rest
    · rename_i k m b e
      obtain ⟨_,_,fr,body⟩ := runBind.mp rest
      rw [runFresh] at fr; cases fr
      exact .param eq (ih (v := {v with vars := (x.name,.global (freshName c.next),b)::v.vars})
        (c := c.more b) body)
    · cases rest

theorem checked_cover (H : Hints) {p ps body g readBody v c t d}
    (q : checked H p ps body g readBody v c = .ok (t,d)) :
    d = c ∧ TypedAt v c t g ∧ Below v readBody t v c ps g [] := by
  obtain ⟨r,ty,ls,_,ok,test⟩ := checked_sound H q
  exact ⟨r,ty,under_cover ok test⟩

#print axioms leaves_cover
#print axioms under_cover
#print axioms checked_cover
end Surface.Reread.Hints
