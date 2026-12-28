-- Generated finite support proof for all local clauses.
import research.PrinciplesClosureStages
namespace Yuta.Closure
theorem finiteClosed : Closed Layer Finite := by
  intro x proof
  cases proof with
  | step_fire h0 =>
    let n := 0
    exact ⟨n+1,Layer.step_fire h0⟩
  | step_under h0 h1 =>
    obtain ⟨n1,p1⟩ := later h1
    let n := (max n1 0)
    exact ⟨n+1,Layer.step_under h0 (p1 n (by omega))⟩
  | path_nil =>
    let n := 0
    exact ⟨n+1,Layer.path_nil⟩
  | path_cons h0 h1 =>
    obtain ⟨n0,p0⟩ := later h0
    obtain ⟨n1,p1⟩ := later h1
    let n := (max n1 (max n0 0))
    exact ⟨n+1,Layer.path_cons (p0 n (by omega)) (p1 n (by omega))⟩
  | meet_join h0 h1 =>
    obtain ⟨n0,p0⟩ := later h0
    obtain ⟨n1,p1⟩ := later h1
    let n := (max n1 (max n0 0))
    exact ⟨n+1,Layer.meet_join (p0 n (by omega)) (p1 n (by omega))⟩
  | ty_var h0 =>
    let n := 0
    exact ⟨n+1,Layer.ty_var h0⟩
  | ty_global h0 =>
    let n := 0
    exact ⟨n+1,Layer.ty_global h0⟩
  | ty_univ =>
    let n := 0
    exact ⟨n+1,Layer.ty_univ⟩
  | ty_pi h0 h1 =>
    obtain ⟨n0,p0⟩ := later h0
    obtain ⟨n1,p1⟩ := later h1
    let n := (max n1 (max n0 0))
    exact ⟨n+1,Layer.ty_pi (p0 n (by omega)) (p1 n (by omega))⟩
  | ty_sigma h0 h1 =>
    obtain ⟨n0,p0⟩ := later h0
    obtain ⟨n1,p1⟩ := later h1
    let n := (max n1 (max n0 0))
    exact ⟨n+1,Layer.ty_sigma (p0 n (by omega)) (p1 n (by omega))⟩
  | ty_lam h0 h1 =>
    obtain ⟨n0,p0⟩ := later h0
    obtain ⟨n1,p1⟩ := later h1
    let n := (max n1 (max n0 0))
    exact ⟨n+1,Layer.ty_lam (p0 n (by omega)) (p1 n (by omega))⟩
  | ty_app h0 h1 h2 =>
    obtain ⟨n0,p0⟩ := later h0
    obtain ⟨n1,p1⟩ := later h1
    obtain ⟨n2,p2⟩ := later h2
    let n := (max n2 (max n1 (max n0 0)))
    exact ⟨n+1,Layer.ty_app (p0 n (by omega)) (p1 n (by omega)) (p2 n (by omega))⟩
  | ty_pack h0 h1 h2 =>
    obtain ⟨n0,p0⟩ := later h0
    obtain ⟨n1,p1⟩ := later h1
    obtain ⟨n2,p2⟩ := later h2
    let n := (max n2 (max n1 (max n0 0)))
    exact ⟨n+1,Layer.ty_pack (p0 n (by omega)) (p1 n (by omega)) (p2 n (by omega))⟩
  | ty_split h0 h1 h2 h3 =>
    obtain ⟨n0,p0⟩ := later h0
    obtain ⟨n1,p1⟩ := later h1
    obtain ⟨n2,p2⟩ := later h2
    obtain ⟨n3,p3⟩ := later h3
    let n := (max n3 (max n2 (max n1 (max n0 0))))
    exact ⟨n+1,Layer.ty_split (p0 n (by omega)) (p1 n (by omega)) (p2 n (by omega)) (p3 n (by omega))⟩
  | ty_fam h0 h1 =>
    obtain ⟨n1,p1⟩ := later h1
    let n := (max n1 0)
    exact ⟨n+1,Layer.ty_fam h0 (p1 n (by omega))⟩
  | ty_intro h0 h1 h2 =>
    obtain ⟨n2,p2⟩ := later h2
    let n := (max n2 0)
    exact ⟨n+1,Layer.ty_intro h0 h1 (p2 n (by omega))⟩
  | ty_elim h0 h1 h2 h3 h4 h5 h6 h7 h8 =>
    obtain ⟨n3,p3⟩ := later h3
    obtain ⟨n4,p4⟩ := later h4
    obtain ⟨n7,p7⟩ := later h7
    obtain ⟨n8,p8⟩ := later h8
    let n := (max n8 (max n7 (max n4 (max n3 0))))
    exact ⟨n+1,Layer.ty_elim h0 h1 h2 (p3 n (by omega)) (p4 n (by omega)) h5 h6 (p7 n (by omega)) (p8 n (by omega))⟩
  | args_nil =>
    let n := 0
    exact ⟨n+1,Layer.args_nil⟩
  | args_cons h0 h1 =>
    obtain ⟨n0,p0⟩ := later h0
    obtain ⟨n1,p1⟩ := later h1
    let n := (max n1 (max n0 0))
    exact ⟨n+1,Layer.args_cons (p0 n (by omega)) (p1 n (by omega))⟩
  | casesOK_empty =>
    let n := 0
    exact ⟨n+1,Layer.casesOK_empty⟩
  | casesOK_branch h0 h1 h2 h3 =>
    obtain ⟨n2,p2⟩ := later h2
    obtain ⟨n3,p3⟩ := later h3
    let n := (max n3 (max n2 0))
    exact ⟨n+1,Layer.casesOK_branch h0 h1 (p2 n (by omega)) (p3 n (by omega))⟩
  | use_var h0 =>
    let n := 0
    exact ⟨n+1,Layer.use_var h0⟩
  | use_univ =>
    let n := 0
    exact ⟨n+1,Layer.use_univ⟩
  | use_pi h0 h1 h2 =>
    obtain ⟨n0,p0⟩ := laterAsk h0
    obtain ⟨n1,p1⟩ := later h1
    obtain ⟨n2,p2⟩ := later h2
    let n := (max n2 (max n1 (max n0 0)))
    exact ⟨n+1,Layer.use_pi (p0 n (by omega)) (p1 n (by omega)) (p2 n (by omega))⟩
  | use_sigma h0 h1 h2 h3 =>
    obtain ⟨n0,p0⟩ := laterAsk h0
    obtain ⟨n1,p1⟩ := laterAsk h1
    obtain ⟨n2,p2⟩ := later h2
    obtain ⟨n3,p3⟩ := later h3
    let n := (max n3 (max n2 (max n1 (max n0 0))))
    exact ⟨n+1,Layer.use_sigma (p0 n (by omega)) (p1 n (by omega)) (p2 n (by omega)) (p3 n (by omega))⟩
  | use_lam h0 h1 h2 h3 =>
    obtain ⟨n0,p0⟩ := laterAsk h0
    obtain ⟨n1,p1⟩ := later h1
    obtain ⟨n2,p2⟩ := later h2
    let n := (max n2 (max n1 (max n0 0)))
    exact ⟨n+1,Layer.use_lam (p0 n (by omega)) (p1 n (by omega)) (p2 n (by omega)) h3⟩
  | use_redex h0 h1 h2 h3 h4 h5 h6 h7 =>
    obtain ⟨n0,p0⟩ := laterAsk h0
    obtain ⟨n1,p1⟩ := laterKind h1
    obtain ⟨n2,p2⟩ := later h2
    obtain ⟨n3,p3⟩ := laterGive h3
    obtain ⟨n4,p4⟩ := later h4
    obtain ⟨n5,p5⟩ := later h5
    obtain ⟨n6,p6⟩ := later h6
    let n := (max n6 (max n5 (max n4 (max n3 (max n2 (max n1 (max n0 0)))))))
    exact ⟨n+1,Layer.use_redex (p0 n (by omega)) (p1 n (by omega)) (p2 n (by omega)) (p3 n (by omega)) (p4 n (by omega)) (p5 n (by omega)) (p6 n (by omega)) h7⟩
  | use_app h0 h1 h2 h3 h4 =>
    obtain ⟨n1,p1⟩ := later h1
    obtain ⟨n2,p2⟩ := later h2
    obtain ⟨n3,p3⟩ := later h3
    obtain ⟨n4,p4⟩ := laterGive h4
    let n := (max n4 (max n3 (max n2 (max n1 0))))
    exact ⟨n+1,Layer.use_app h0 (p1 n (by omega)) (p2 n (by omega)) (p3 n (by omega)) (p4 n (by omega))⟩
  | use_pack h0 h1 h2 h3 h4 h5 =>
    obtain ⟨n0,p0⟩ := later h0
    obtain ⟨n1,p1⟩ := later h1
    obtain ⟨n2,p2⟩ := later h2
    obtain ⟨n3,p3⟩ := later h3
    obtain ⟨n4,p4⟩ := laterGive h4
    obtain ⟨n5,p5⟩ := laterGive h5
    let n := (max n5 (max n4 (max n3 (max n2 (max n1 (max n0 0))))))
    exact ⟨n+1,Layer.use_pack (p0 n (by omega)) (p1 n (by omega)) (p2 n (by omega)) (p3 n (by omega)) (p4 n (by omega)) (p5 n (by omega))⟩
  | use_split h0 h1 h2 h3 h4 h5 =>
    obtain ⟨n0,p0⟩ := later h0
    obtain ⟨n1,p1⟩ := laterKind h1
    obtain ⟨n2,p2⟩ := later h2
    obtain ⟨n3,p3⟩ := later h3
    obtain ⟨n4,p4⟩ := later h4
    let n := (max n4 (max n3 (max n2 (max n1 (max n0 0)))))
    exact ⟨n+1,Layer.use_split (p0 n (by omega)) (p1 n (by omega)) (p2 n (by omega)) (p3 n (by omega)) (p4 n (by omega)) h5⟩
  | use_fam h0 h1 h2 =>
    obtain ⟨n1,p1⟩ := later h1
    obtain ⟨n2,p2⟩ := laterFill h2
    let n := (max n2 (max n1 0))
    exact ⟨n+1,Layer.use_fam h0 (p1 n (by omega)) (p2 n (by omega))⟩
  | use_intro h0 h1 h2 h3 =>
    obtain ⟨n2,p2⟩ := later h2
    obtain ⟨n3,p3⟩ := laterFill h3
    let n := (max n3 (max n2 0))
    exact ⟨n+1,Layer.use_intro h0 h1 (p2 n (by omega)) (p3 n (by omega))⟩
  | use_elim h0 h1 h2 h3 h4 h5 =>
    obtain ⟨n3,p3⟩ := later h3
    obtain ⟨n4,p4⟩ := later h4
    obtain ⟨n5,p5⟩ := later h5
    let n := (max n5 (max n4 (max n3 0)))
    exact ⟨n+1,Layer.use_elim h0 h1 h2 (p3 n (by omega)) (p4 n (by omega)) (p5 n (by omega))⟩
  | pass_nil =>
    let n := 0
    exact ⟨n+1,Layer.pass_nil⟩
  | pass_cons h0 h1 h2 =>
    obtain ⟨n0,p0⟩ := later h0
    obtain ⟨n1,p1⟩ := laterGive h1
    obtain ⟨n2,p2⟩ := later h2
    let n := (max n2 (max n1 (max n0 0)))
    exact ⟨n+1,Layer.pass_cons (p0 n (by omega)) (p1 n (by omega)) (p2 n (by omega))⟩
  | bills_empty =>
    let n := 0
    exact ⟨n+1,Layer.bills_empty⟩
  | bills_branch h0 h1 h2 =>
    obtain ⟨n1,p1⟩ := later h1
    obtain ⟨n2,p2⟩ := later h2
    let n := (max n2 (max n1 0))
    exact ⟨n+1,Layer.bills_branch h0 (p1 n (by omega)) (p2 n (by omega))⟩
  | ok_term h0 h1 h2 =>
    obtain ⟨n0,p0⟩ := later h0
    obtain ⟨n1,p1⟩ := later h1
    let n := (max n1 (max n0 0))
    exact ⟨n+1,Layer.ok_term (p0 n (by omega)) (p1 n (by omega)) h2⟩
  | ty_forward h0 h1 =>
    obtain ⟨n0,p0⟩ := later h0
    obtain ⟨n1,p1⟩ := later h1
    let n := (max n1 (max n0 0))
    exact ⟨n+1,Layer.ty_forward (p0 n (by omega)) (p1 n (by omega))⟩
  | ty_backward h0 h1 =>
    obtain ⟨n0,p0⟩ := later h0
    obtain ⟨n1,p1⟩ := later h1
    let n := (max n1 (max n0 0))
    exact ⟨n+1,Layer.ty_backward (p0 n (by omega)) (p1 n (by omega))⟩

theorem founded {x} : Holds x ↔ ∃ n, stage n x :=
  ⟨fun h => h _ finiteClosed,bounded x⟩

end Yuta.Closure
