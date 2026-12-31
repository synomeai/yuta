import research.C3.Pure

namespace Yuta.Computation.Direct
open Surface Reread Yuta.Metatheory Mixed
open Yuta.Term hiding Val cost
open Meaning (Val evalAt applyAt)
open Yuta.Admission.Moves (Ev fieldsAt)
variable {s : Yuta.Typing.Sig} {M : Marks} {a : List Surface.Spec}

def underAt (d : Nat) (x : Expr) := mapVars (fun n i =>
  match [x][i]? with
  | some y => lift n y
  | none => .var (i-1+n)) d

def open4 (u x y r n : Expr) :=
  underAt 0 n (underAt 1 r (underAt 2 y (underAt 3 x u)))

def FieldOK (s : Yuta.Typing.Sig) (M : Marks) (key name : String) (e : Syn) (u : Expr) :=
  ∀ (a : List Surface.Spec) m ρ v K x y r n, (∀ c, isUpper c = true → local_ ρ c [] = none) → local_ ρ name [] = some v →
    At s M a K v n (.fam key []) →
    ∃ w, Meaning.Runs a m ρ e w ∧ At s M a K w (open4 u x y r n) (.fam key [])

def field? (s : Yuta.Typing.Sig) (ps : List Piece) (key name : String) (e : Syn) (u : Expr) :
    Option (Shown (FieldOK s (marksOf ps) key name e u)) :=
  match e,u with
  | .name _ z [], .var 0 => do
    let ⟨eq⟩ ← same? z name
    some ⟨by
      subst z
      intro a m ρ v K x y r n clear loc rel
      exact ⟨v,⟨1,by simp [evalAt,loc]⟩,by
        simpa [open4,underAt,mapVars,lift_zero] using rel⟩⟩
  | .call _ (.name _ c []) [b], .intro k j [t] => do
    let ⟨eq⟩ ← same? k key
    let ⟨up⟩ ← sure (isUpper c = true)
    let ⟨mark⟩ ← sure (∃ p ∈ ps, ∃ i ∈ p.world.insts,
      (p.map.fam i.family).name = key ∧ (c,j) ∈ i.ctors)
    let ⟨child⟩ ← field? s ps key name b t
    match found : s.find key with
    | none => none
    | some g =>
      let ⟨sz⟩ ← same? g.params 0
      match row : g.shape.rows[j]? with
      | none => none
      | some d =>
        match fs : fieldsAt g key [] d with
        | [h] =>
          let ⟨ty⟩ ← same? h.ty (.fam key [])
          some ⟨by
            subst k
            intro a m ρ v K x y r n clear loc rel
            obtain ⟨w,⟨l,ev⟩,atW⟩ := child a m ρ v K x y r n clear loc rel
            have free : local_ ρ c [] = none := clear c up
            refine ⟨.con c [w],⟨l+1,?_⟩,?_⟩
            · dsimp only at ev ⊢; rw [evalAt.eq_def]
              simp [free,up,ev]
            · have introEq : open4 (.intro key j [t]) x y r n = .intro key j [open4 t x y r n] := by simp [open4,underAt,mapVars]
              rw [introEq]
              apply At.con (as := []) (as' := []) (ix := []) mark found row sz.symm _ sz.symm
              rw [fs]
              exact Ats.cons (by simp only [ty,Yuta.Term.subst,mapVars,List.map_nil]; exact atW) .nil⟩
        | _ => none
  | _,_ => none
termination_by sizeOf u

theorem mixedField {α β γ δ : String} {m k l i j u v w z A B C key d e E xs K}
    {p q h o b proof t i₁ j₁ l₁ o₁ u₁ v₁ w₁ z₁ A₁ B₁ C₁ D₁ S g data}
    (red : Ev t (.lam i₁ u₁ A₁ (.lam j₁ v₁ B₁ (.lam l₁ w₁ C₁ (.lam o₁ z₁ D₁ (.pack S data g))))))
    (mark : M.eq E) (field : FieldOK s M key δ b data)
    (low : isUpper α = false ∧ isUpper β = false ∧ isUpper γ = false ∧ isUpper δ = false)
    (free : "refl" ≠ α ∧ "refl" ≠ β ∧ "refl" ≠ γ ∧ "refl" ≠ δ)
    (pure : Original.pureProof proof = true) :
    At s M a K (.fn m [] [α,β,γ,δ] (.tuple p (.mk q h o (some b))
      proof)) t
      (.pi k u A (.pi l v B (.pi i w C (.pi j z (.fam key []) (.sigma d e (.fam key []) (.fam E xs)))))) := by
  apply more (by simp)
  intro _ x X
  simp only [Yuta.Term.subst,mapVars,List.map_nil]
  apply more (by simp)
  intro _ y' Y
  simp only [Yuta.Term.subst,mapVars,List.map_nil]
  apply more (by simp)
  intro _ r' R
  simp only [Yuta.Term.subst,mapVars,List.map_nil]
  apply introFn
  intro J n val N out atN ap
  let ρ := [(δ,val),(γ,r'),(β,y'),(α,x)]
  have clear : ∀ c, isUpper c = true → local_ ρ c [] = none := by
    intro c uc
    obtain ⟨a₁,a₂,a₃,a₄⟩ := low
    simp [ρ,local_,List.lookup,beq_eq_false_iff_ne.mpr (show c ≠ α by grind),beq_eq_false_iff_ne.mpr (show c ≠ β by grind),
      beq_eq_false_iff_ne.mpr (show c ≠ γ by grind),beq_eq_false_iff_ne.mpr (show c ≠ δ by grind)]
  obtain ⟨w',⟨n',ev⟩,rel⟩ := field a m ρ val J X Y R N clear (by simp [ρ,local_,List.lookup]) atN
  have clearRefl : Original.Clear ρ := by
    obtain ⟨a₁,a₂,a₃,a₄⟩ := free
    simp [Original.Clear,ρ,List.lookup,beq_eq_false_iff_ne.mpr a₁,beq_eq_false_iff_ne.mpr a₂,
      beq_eq_false_iff_ne.mpr a₃,beq_eq_false_iff_ne.mpr a₄]
  match n with
  | 0 | 1 => cases ap
  | n+2 =>
    rw [applyAt.eq_def] at ap
    dsimp only at ap
    rw [evalAt.eq_def] at ap
    simp only [Surface.Param.ty,Option.bind_some,Option.pure_def,applyNil] at ap
    obtain ⟨_,ap,res⟩ := boundOption ap
    obtain ⟨_,ty,ap⟩ := boundOption ap
    cases ty
    obtain ⟨v₁,h₁,ap⟩ := boundOption ap
    obtain ⟨v₂,h₂,ap⟩ := boundOption ap
    cases ap
    cases res
    have eq := Meaning.Runs.unique (all := a) (home := m) (vars := ρ) (e := b) ⟨n,h₁⟩ ⟨n',ev⟩
    cases eq
    cases Original.proofValue pure clearRefl h₂
    have a' := ((red.app (.refl X)).trans .beta)
    simp only [Yuta.Term.subst,mapVars] at a'
    have b' := ((a'.app (.refl Y)).trans .beta)
    simp only [Yuta.Term.subst,mapVars] at b'
    have c' := ((b'.app (.refl R)).trans .beta)
    simp only [Yuta.Term.subst,mapVars] at c'
    have d' := ((c'.app (.refl N)).trans .beta)
    simp only [Yuta.Term.subst,mapVars] at d'
    simp only [Yuta.Term.subst,mapVars,List.map_nil]
    apply At.conv _ d' (.refl _)
    apply At.pair rel
    apply At.proof
    simp only [Yuta.Term.subst,mapVars]
    exact .eq (.refl _) mark

def fields? (s : Yuta.Typing.Sig) (ps : List Piece) (all : List Surface.Spec) (m : String)
    (xs : List String) (b : Syn) (t A : Expr) :
    Option (Shown (Valid s (marksOf ps) all m xs b t A)) := do
  match names : xs, body : b with
  | [α,β,γ,δ], .tuple _ (.mk _ _ _ (some data)) proof => do
    let ⟨low⟩ ← sure (isUpper α = false ∧ isUpper β = false ∧ isUpper γ = false ∧ isUpper δ = false)
    let ⟨free⟩ ← sure ("refl" ≠ α ∧ "refl" ≠ β ∧ "refl" ≠ γ ∧ "refl" ≠ δ)
    let ⟨pure⟩ ← sure (Original.pureProof proof = true)
    let .ok u := compute t | none
    let ⟨red⟩ ← even? t u
    match eq : u, ty : A with
    | .lam _ _ _ (.lam _ _ _ (.lam _ _ _ (.lam _ _ _ (.pack _ expr _)))),
      .pi _ _ _ (.pi _ _ _ (.pi _ _ _ (.pi _ _ (.fam k []) (.sigma _ _ (.fam l []) (.fam E _))))) =>
        let ⟨same⟩ ← same? k l
        let ⟨mark⟩ ← sure (E ∈ eqsOf ps)
        let ⟨field⟩ ← field? s ps l δ data expr
        some ⟨by
          rw [eq] at red
          rw [same] at ty
          rw [ty,names,body]
          exact ⟨by simp,fun _ => mixedField red (eqsMark E mark) field low free pure⟩⟩
    | _,_ => none
  | _,_ => none
end Yuta.Computation.Direct
