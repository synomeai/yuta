import Yuta.Surface_Transparency_Reading_Forms

namespace Surface.Reread.Reduce
open Yuta.Term Yuta.Metatheory Judgement
open _root_.Yuta.Typing (Declared)
open Yuta.Admission.Moves (Ev SameTypes)
variable {D : Language} {θ : SigMap} {v : View} {L : String → Prop} {hs : Hints}
  {c d : Case}

theorem retypeFields {Γ xs seen bs cs ys} (h : Fields D [] Γ xs seen bs ys) (e : SameTypes bs cs) :
    Fields D [] Γ xs seen cs ys := by
  induction xs generalizing seen bs cs ys with
  | nil => cases h; cases cs <;> cases e; exact .noFields
  | cons x xs ih =>
    cases h with
    | field a b =>
      cases cs with
      | nil => cases e
      | cons =>
        cases e with
        | cons eq rest => exact .field (.conv a (.compute (eq.at_ _))) (ih b rest)

variable (decl : Declared D.sig) (full : D.sig.holes = [])
include decl full

theorem extractFields {n k fs xs seen r} (H : Here D.sig D.marks L θ v c)
    (len : fs.length = xs.length) (t : IsTele D.sig (One θ) L seen (fs.map (Field.binding k)))
    (q : Reread.fields hs n k fs xs seen v c = .ok (r,d))
    (child : ∀ e ∈ xs, Extract D θ v L hs e) :
    ∃ more : List Expr, r = more.reverse ++ seen ∧
      Fields D [] (inputs θ v.vars) xs (seen.map θ.act) ((fs.map (Field.binding k)).map θ.binder) (more.map θ.act) := by
  induction n generalizing c fs xs seen with
  | zero => cases q
  | succ n ih =>
    unfold Reread.fields at q
    split at q
    · rename_i f fs x xs
      rw [List.map_cons] at t
      have ty := t.head H.closed
      obtain ⟨u,e₁,p₁,q₁⟩ := runBind.mp q
      have H₁ := H.on ((keep hs n).check _ _ _ _ _ _ p₁)
      have j := typedCheck decl full H ty p₁
      obtain ⟨more,e,A⟩ := ih H₁ (by simpa using len) (t.tail H.closed j) q₁ (fun x i => child x (.tail _ i))
      refine ⟨u::more,by simp [e],.field ?_ A⟩
      rw [← actHead (H.closed θ rfl)]
      exact extractCheck decl full (child x (.head _)) H ty p₁
    · rename_i no
      cases q
      cases fs with
      | nil => cases xs with
        | nil => exact ⟨[],rfl,.noFields⟩
        | cons => cases len
      | cons f fs => cases xs with
        | nil => cases len
        | cons => exact (no _ _ _ _ rfl rfl).elim

theorem extractBuildIn {p cn xs inst t a n e} (H : Here D.sig D.marks L θ v c) (mi : inst ∈ v.w.insts)
    (q : buildIn hs n p cn xs inst v c = .ok ((t,a),d))
    (head : Constructor (inputs θ v.vars) cn e xs)
    (child : ∀ e ∈ xs, Extract D θ v L hs e) :
    Reads D [] (inputs θ v.vars) e (θ.act t) (θ.act a) := by
  obtain _|n := n
  · cases q
  unfold Reread.buildIn at q
  cases tag : inst.ctors.find? (·.1 == cn) with
  | none => rw [tag] at q; cases q
  | some p₀ =>
    obtain ⟨x₁,j⟩ := p₀
    rw [tag] at q
    dsimp only at q
    have shown := tagShown H.made mi tag
    have mine : (cn,j) ∈ inst.ctors := by
      have := List.find?_some tag
      cases eq_of_beq this; exact List.mem_of_find?_eq_some tag
    have q := getAt q
    obtain ⟨f,_,qf,q⟩ := looksAt (Quiet.ofE _) q
    obtain ⟨b,at_⟩ := familyOf qf
    cases hr : f.rows[j]? with
    | none => rw [hr] at q; cases q
    | some row =>
      rw [hr] at q
      dsimp only at q
      split at q
      · rename_i len
        obtain ⟨r,e₁,p₁,q₁⟩ := runBind.mp q
        cases q₁
        have tele := (rowTele decl full (P := One θ) H.made at_ shown hr).on H.toOne
        obtain ⟨more,e,A⟩ := extractFields decl full H (eq_of_beq len) tele p₁ child
        obtain ⟨g,S'⟩ := H.good.right.tables _ _ _ at_
        obtain ⟨_,rg,fe,_⟩ := S'.tag shown hr
        simp only [List.append_nil] at e
        subst e
        rw [List.reverse_reverse,actIntro,actFam]
        exact .ctor head (H.marked.names _ mi _ _ mine) S'.found rg (S'.size shown)
          (S'.size shown) (retypeFields A fe.symm)
      · obtain ⟨_,_,p,_⟩ := runBind.mp q; cases p

theorem extractBuild {p cn xs want t a n e} (H : Here D.sig D.marks L θ v c)
    (w : Wants D.sig (One θ) L want) (q : build hs n p cn xs want v c = .ok ((t,a),d))
    (head : Constructor (inputs θ v.vars) cn e xs)
    (child : ∀ e ∈ xs, Extract D θ v L hs e) :
    Reads D [] (inputs θ v.vars) e (θ.act t) (θ.act a) := by
  obtain _|n := n
  · cases q
  unfold Reread.build at q
  have q := readAt q
  cases want with
  | some g =>
    dsimp only at q
    obtain ⟨g',kg,eg,q⟩ := settleAt_ H (w g rfl).live q
    split at q
    · rename_i k ix
      cases hi : v.w.instOf k ix with
      | none => rw [show World.instOf v.w k ix = none from hi] at q; cases q
      | some inst =>
        rw [show World.instOf v.w k ix = some inst from hi] at q
        exact extractBuildIn decl full H (instAt hi).1 q head child
    · cases q
  | none =>
    dsimp only at q
    cases ho : makerOf v cn with
    | none => rw [ho] at q; cases q
    | some key =>
      rw [ho] at q
      dsimp only at q
      obtain ⟨rs,e₁,p₁,q₁⟩ := runBind.mp q
      obtain ⟨rfl,rfl⟩ := theOne q₁
      obtain ⟨i,mi,c',d',l,q'⟩ := fittingRun (fun _ => (keep hs n).buildIn _ _ _ _) p₁ _ (.head _)
      exact extractBuildIn decl full (H.on l) (List.mem_filter.mp mi).1 q' head child

#print axioms extractBuild
end Surface.Reread.Reduce
