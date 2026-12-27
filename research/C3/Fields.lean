import research.C3.Direct

namespace Yuta.Computation.Direct
open Surface Reread UK3 Mixed
open UK2 hiding Val cost
open Meaning (Val evalAt applyAt)
open OneContext.Moves (Ev fieldsAt)
variable {s : Param.Sig} {M : Marks} {a : List Module}

def underAt (d : Nat) (x : Expr) := mapVars (fun n i =>
  match [x][i]? with
  | some y => lift n y
  | none => .var (i-1+n)) d

def open4 (u x y r n : Expr) :=
  underAt 0 n (underAt 1 r (underAt 2 y (underAt 3 x u)))

def FieldOK (s : Param.Sig) (M : Marks) (key name : String) (e : Syn) (u : Expr) :=
  ∀ (a : List Module) m ρ v K x y r n, (∀ c, isUpper c = true → local_ ρ c [] = none) → local_ ρ name [] = some v →
    At s M a K v n (.fam key []) →
    ∃ w, Meaning.Runs a m ρ e w ∧ At s M a K w (open4 u x y r n) (.fam key [])

def field? (s : Param.Sig) (ps : List Piece) (key name : String) (e : Syn) (u : Expr) :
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
            have ni : c ≠ "inject" := by intro he; subst c; revert up; decide
            have na : c ≠ "absurd" := by intro he; subst c; revert up; decide
            refine ⟨.con c [w],⟨l+1,?_⟩,?_⟩
            · dsimp only at ev ⊢; rw [evalAt.eq_def]
              simp [free,special,ni,na,up,ev]
            · have introEq : open4 (.intro key j [t]) x y r n = .intro key j [open4 t x y r n] := by simp [open4,underAt,mapVars]
              rw [introEq]
              apply At.con (as := []) (as' := []) (ix := []) mark found row sz.symm _ sz.symm
              rw [fs]
              exact Ats.cons (by simp only [ty,UK2.subst,mapVars,List.map_nil]; exact atW) .nil⟩
        | _ => none
  | _,_ => none
termination_by sizeOf u

theorem mixedField {α β γ δ : String} {m k l i j u v w z A B C key d e E xs K}
    {p q h o r y b proof t i₁ j₁ l₁ o₁ u₁ v₁ w₁ z₁ A₁ B₁ C₁ D₁ S g data}
    (red : Ev t (.lam i₁ u₁ A₁ (.lam j₁ v₁ B₁ (.lam l₁ w₁ C₁ (.lam o₁ z₁ D₁ (.pack S data g))))))
    (mark : M.eq E) (field : FieldOK s M key δ b data)
    (low : isUpper α = false ∧ isUpper β = false ∧ isUpper γ = false ∧ isUpper δ = false)
    (free : "inject" ≠ α ∧ "inject" ≠ β ∧ "inject" ≠ γ ∧ "inject" ≠ δ) :
    At s M a K (.fn m [] [α,β,γ,δ] (.tuple p (.mk q h o (some b))
      (.call r (.name y "inject" []) [proof]))) t
      (.pi k u A (.pi l v B (.pi i w C (.pi j z (.fam key []) (.sigma d e (.fam key []) (.fam E xs)))))) := by
  apply more (by simp)
  intro _ x X
  simp only [UK2.subst,mapVars,List.map_nil]
  apply more (by simp)
  intro _ y' Y
  simp only [UK2.subst,mapVars,List.map_nil]
  apply more (by simp)
  intro _ r' R
  simp only [UK2.subst,mapVars,List.map_nil]
  apply introFn
  intro J n val N out atN ap
  let ρ := [(δ,val),(γ,r'),(β,y'),(α,x)]
  have clear : ∀ c, isUpper c = true → local_ ρ c [] = none := by
    intro c uc
    obtain ⟨a₁,a₂,a₃,a₄⟩ := low
    simp [ρ,local_,List.lookup,beq_eq_false_iff_ne.mpr (show c ≠ α by grind),beq_eq_false_iff_ne.mpr (show c ≠ β by grind),
      beq_eq_false_iff_ne.mpr (show c ≠ γ by grind),beq_eq_false_iff_ne.mpr (show c ≠ δ by grind)]
  obtain ⟨w',⟨n',ev⟩,rel⟩ := field a m ρ val J X Y R N clear (by simp [ρ,local_,List.lookup]) atN
  have actual : applyAt a (n'+3) (.fn m [(γ,r'),(β,y'),(α,x)] [δ] (.tuple p
      (.mk q h o (some b)) (.call r (.name y "inject" []) [proof]))) [val] = some (.pair w' .proof) := by
    obtain ⟨a₁,a₂,a₃,a₄⟩ := free
    dsimp only [ρ] at ev
    have ev' := evalUp (Nat.le_succ _) ev
    rw [applyAt.eq_def]; dsimp only
    rw [evalAt.eq_def]
    simp [Surface.Param.ty,ev',applyNil]
    rw [evalAt.eq_def]
    simp [local_,special,List.lookup,beq_eq_false_iff_ne.mpr a₁,beq_eq_false_iff_ne.mpr a₂,
      beq_eq_false_iff_ne.mpr a₃,beq_eq_false_iff_ne.mpr a₄]
  cases Option.some.inj ((applyUp (Nat.le_max_left n (n'+3)) ap).symm.trans
    (applyUp (Nat.le_max_right n (n'+3)) actual))
  have a' := ((red.app (.refl X)).trans .beta)
  simp only [UK2.subst,mapVars] at a'
  have b' := ((a'.app (.refl Y)).trans .beta)
  simp only [UK2.subst,mapVars] at b'
  have c' := ((b'.app (.refl R)).trans .beta)
  simp only [UK2.subst,mapVars] at c'
  have d' := ((c'.app (.refl N)).trans .beta)
  simp only [UK2.subst,mapVars] at d'
  simp only [UK2.subst,mapVars,List.map_nil]
  apply At.conv _ d' (.refl _)
  apply At.pair rel
  apply At.proof
  simp only [UK2.subst,mapVars]
  exact .eq (.refl _) mark

def fields? (s : Param.Sig) (ps : List Piece) (all : List Module) (m : String)
    (xs : List String) (b : Syn) (t A : Expr) :
    Option (Shown (Valid s (marksOf ps) all m xs b t A)) := do
  match names : xs, body : b with
  | [α,β,γ,δ], .tuple _ (.mk _ _ _ (some data)) (.call _ (.name _ "inject" []) [_]) => do
    let ⟨low⟩ ← sure (isUpper α = false ∧ isUpper β = false ∧ isUpper γ = false ∧ isUpper δ = false)
    let ⟨free⟩ ← sure ("inject" ≠ α ∧ "inject" ≠ β ∧ "inject" ≠ γ ∧ "inject" ≠ δ)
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
          exact ⟨by simp,fun _ => mixedField red (eqsMark E mark) field low free⟩⟩
    | _,_ => none
  | _,_ => none
end Yuta.Computation.Direct
