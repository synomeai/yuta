-- Generated finite support proof for all local clauses.
import research.Closure.Stages
namespace Yuta.Closure
/-- A finite collection of eventual premises has a common stage. -/
private theorem together {P Q : Family → Prop} (a : Eventually P) (b : Eventually Q) :
    Eventually (fun p => P p ∧ Q p) := by
  obtain ⟨i,h⟩ := a
  obtain ⟨j,k⟩ := b
  exact ⟨max i j, fun n le => ⟨h n (Nat.le_trans (Nat.le_max_left ..) le),
    k n (Nat.le_trans (Nat.le_max_right ..) le)⟩⟩

private theorem atStage {P : Family → Prop} {x} (h : Eventually P)
    (build : ∀ p, P p → Layer p x) : Finite x := by
  obtain ⟨n,hn⟩ := h
  exact ⟨n+1,build _ (hn n (Nat.le_refl n))⟩

theorem finiteClosed : Closed Layer Finite := by
  intro x proof
  cases proof with
  | step_fire h0 => exact ⟨1,Layer.step_fire h0⟩
  | step_under h0 h1 => exact atStage (later h1) fun _ p0 => .step_under h0 p0
  | path_nil => exact ⟨1,Layer.path_nil⟩
  | path_cons h0 h1 => exact atStage (together (later h0) (later h1)) fun _ ⟨p0, p1⟩ => .path_cons p0 p1
  | meet_join h0 h1 => exact atStage (together (later h0) (later h1)) fun _ ⟨p0, p1⟩ => .meet_join p0 p1
  | ty_var h0 => exact ⟨1,Layer.ty_var h0⟩
  | ty_global h0 => exact ⟨1,Layer.ty_global h0⟩
  | ty_univ => exact ⟨1,Layer.ty_univ⟩
  | ty_pi h0 h1 => exact atStage (together (later h0) (later h1)) fun _ ⟨p0, p1⟩ => .ty_pi p0 p1
  | ty_sigma h0 h1 => exact atStage (together (later h0) (later h1)) fun _ ⟨p0, p1⟩ => .ty_sigma p0 p1
  | ty_lam h0 h1 => exact atStage (together (later h0) (later h1)) fun _ ⟨p0, p1⟩ => .ty_lam p0 p1
  | ty_app h0 h1 h2 => exact atStage (together (later h0) (together (later h1) (later h2))) fun _ ⟨p0, p1, p2⟩ => .ty_app p0 p1 p2
  | ty_pack h0 h1 h2 => exact atStage (together (later h0) (together (later h1) (later h2))) fun _ ⟨p0, p1, p2⟩ => .ty_pack p0 p1 p2
  | ty_split h0 h1 h2 h3 =>
    exact atStage (together (later h0) (together (later h1) (together (later h2) (later h3))))
      fun _ ⟨p0, p1, p2, p3⟩ => .ty_split p0 p1 p2 p3
  | ty_fam h0 h1 => exact atStage (later h1) fun _ p0 => .ty_fam h0 p0
  | ty_intro h0 h1 h2 => exact atStage (later h2) fun _ p0 => .ty_intro h0 h1 p0
  | ty_elim h0 h1 h2 h3 h4 h5 h6 h7 h8 =>
    exact atStage (together (later h3) (together (later h4) (together (later h7) (later h8))))
      fun _ ⟨p0, p1, p2, p3⟩ => .ty_elim h0 h1 h2 p0 p1 h5 h6 p2 p3
  | args_nil => exact ⟨1,Layer.args_nil⟩
  | args_cons h0 h1 => exact atStage (together (later h0) (later h1)) fun _ ⟨p0, p1⟩ => .args_cons p0 p1
  | casesOK_empty => exact ⟨1,Layer.casesOK_empty⟩
  | casesOK_branch h0 h1 h2 h3 => exact atStage (together (later h2) (later h3)) fun _ ⟨p0, p1⟩ => .casesOK_branch h0 h1 p0 p1
  | use_var h0 => exact ⟨1,Layer.use_var h0⟩
  | use_univ => exact ⟨1,Layer.use_univ⟩
  | use_pi h0 h1 h2 => exact atStage (together (laterAsk h0) (together (later h1) (later h2))) fun _ ⟨p0, p1, p2⟩ => .use_pi p0 p1 p2
  | use_sigma h0 h1 h2 h3 =>
    exact atStage (together (laterAsk h0) (together (laterAsk h1) (together (later h2) (later h3))))
      fun _ ⟨p0, p1, p2, p3⟩ => .use_sigma p0 p1 p2 p3
  | use_lam h0 h1 h2 h3 =>
    exact atStage (together (laterAsk h0) (together (later h1) (later h2)))
      fun _ ⟨p0, p1, p2⟩ => .use_lam p0 p1 p2 h3
  | use_redex h0 h1 h2 h3 h4 h5 h6 h7 =>
    exact atStage (together (laterAsk h0) (together (laterKind h1) (together (later h2) (together (laterGive h3) (together (later h4) (together (later h5) (later h6)))))))
      fun _ ⟨p0, p1, p2, p3, p4, p5, p6⟩ => .use_redex p0 p1 p2 p3 p4 p5 p6 h7
  | use_app h0 h1 h2 h3 h4 =>
    exact atStage (together (later h1) (together (later h2) (together (later h3) (laterGive h4))))
      fun _ ⟨p0, p1, p2, p3⟩ => .use_app h0 p0 p1 p2 p3
  | use_pack h0 h1 h2 h3 h4 h5 =>
    exact atStage (together (later h0) (together (later h1) (together (later h2) (together (later h3) (together (laterGive h4) (laterGive h5))))))
      fun _ ⟨p0, p1, p2, p3, p4, p5⟩ => .use_pack p0 p1 p2 p3 p4 p5
  | use_split h0 h1 h2 h3 h4 h5 =>
    exact atStage (together (later h0) (together (laterKind h1) (together (later h2) (together (later h3) (later h4)))))
      fun _ ⟨p0, p1, p2, p3, p4⟩ => .use_split p0 p1 p2 p3 p4 h5
  | use_fam h0 h1 h2 => exact atStage (together (later h1) (laterFill h2)) fun _ ⟨p0, p1⟩ => .use_fam h0 p0 p1
  | use_intro h0 h1 h2 h3 => exact atStage (together (later h2) (laterFill h3)) fun _ ⟨p0, p1⟩ => .use_intro h0 h1 p0 p1
  | use_elim h0 h1 h2 h3 h4 h5 =>
    exact atStage (together (later h3) (together (later h4) (later h5)))
      fun _ ⟨p0, p1, p2⟩ => .use_elim h0 h1 h2 p0 p1 p2
  | pass_nil => exact ⟨1,Layer.pass_nil⟩
  | pass_cons h0 h1 h2 => exact atStage (together (later h0) (together (laterGive h1) (later h2))) fun _ ⟨p0, p1, p2⟩ => .pass_cons p0 p1 p2
  | bills_empty => exact ⟨1,Layer.bills_empty⟩
  | bills_branch h0 h1 h2 => exact atStage (together (later h1) (later h2)) fun _ ⟨p0, p1⟩ => .bills_branch h0 p0 p1
  | ok_term h0 h1 h2 => exact atStage (together (later h0) (later h1)) fun _ ⟨p0, p1⟩ => .ok_term p0 p1 h2
  | ty_forward h0 h1 => exact atStage (together (later h0) (later h1)) fun _ ⟨p0, p1⟩ => .ty_forward p0 p1
  | ty_backward h0 h1 => exact atStage (together (later h0) (later h1)) fun _ ⟨p0, p1⟩ => .ty_backward p0 p1

theorem founded {x} : Holds x ↔ ∃ n, stage n x :=
  ⟨fun h => h _ finiteClosed,bounded x⟩

end Yuta.Closure
