import research.MeaningAcceptanceContracts

/-! A mixed law can return data. Keep its data projection; only an equation
field may be ignored in the relation, after the kernel has accepted the law. -/
namespace Yuta.Computation.Mixed
open Surface Reread UK3
open UK2 hiding Val
open Meaning (Val evalAt applyAt)
open OneContext.Moves (Ev Even)
open OneContext.Many (eraseJoin)

variable {s : Param.Sig} {M : Marks} {a : List Module}

/-- In a pair of data and equality, only the data field remains to be proved. -/
theorem pair_iff {A k m X B S x y v} (eq : Ev A (.sigma k m X B))
    (h : Proofs s M (UK2.subst [x] B)) (K) :
    At s M a K (.pair v .proof) (.pack S x y) A ↔ At s M a K v x X := by
  constructor
  · intro paired
    rcases (paired.conv (.refl _) eq.symm).ofSigma with ⟨bad,_⟩ | ⟨l,r,e,left,_⟩
    · cases bad
    · cases e; exact left
  · intro left
    exact (At.pair (k := k) (m := m) left (At.proof h)).conv (.refl _) eq

def four (t x y e n : Expr) := Expr.app (.app (.app (.app t x) y) e) n

/-- Check the open data field once. This covers all four arguments, even
when the erased proof is a large dependent eliminator. -/
theorem fourth {i j l o u v w z A B C D S h t}
    (eq : Ev t (.lam i u A (.lam j v B (.lam l w C (.lam o z D (.pack S (.var 0) h))))))
    (x y e n : Expr) : ∃ T g, Ev (four t x y e n) (.pack T n g) := by
  have a := ((eq.app (.refl x)).trans .beta)
  simp only [UK2.subst,mapVars] at a
  have b := ((a.app (.refl y)).trans .beta)
  simp only [UK2.subst,mapVars] at b
  have c := ((b.app (.refl e)).trans .beta)
  simp only [UK2.subst,mapVars] at c
  have d := ((c.app (.refl n)).trans .beta)
  simp [UK2.subst,mapVars,lift_zero] at d
  exact ⟨_,_,d⟩

def peel (A x : Expr) : Expr :=
  match A with
  | .pi _ _ _ B => UK2.subst [x] B
  | _ => .univ 0

def output (A x y e n : Expr) :=
  peel (peel (peel (peel A x) y) e) n

def Shape (s : Param.Sig) (M : Marks) (t A X : Expr) :=
  ∀ x y e n, ∃ T g k m B, Ev (four t x y e n) (.pack T n g) ∧
    Ev (output A x y e n) (.sigma k m X B) ∧ Proofs s M (UK2.subst [n] B)

/-- Check the type in the same open context as the body. -/
theorem shape {i j l o u v w z A B C D S h t k m key E xs i₁ j₁ l₁ o₁ u₁ v₁ w₁ z₁ A₁ B₁ C₁}
    (eq : Ev t (.lam i u A (.lam j v B (.lam l w C (.lam o z D (.pack S (.var 0) h))))))
    (mark : M.eq E) :
    Shape s M t (.pi i₁ u₁ A₁ (.pi j₁ v₁ B₁ (.pi l₁ w₁ C₁
      (.pi o₁ z₁ (.fam key []) (.sigma k m (.fam key []) (.fam E xs)))))) (.fam key []) := by
  intro x y e n
  obtain ⟨T,g,ev⟩ := fourth eq x y e n
  simp only [output,peel,UK2.subst,mapVars,List.map_nil]
  refine ⟨T,g,k,m,_,ev,.refl _,?_⟩
  rw [mapVars]
  exact .eq (.refl _) mark



/-- A checked law returns its fourth input and an equality witness.
The proof quantifies over inputs, including values never used by the tests. -/
def Preserves (w : World) (full : List Module) (key : String) :=
  let d := w.env.kernel
  -- 法則名は実行できない。保存された本体そのものを別に検査する。
  ∃ entry : FnEntry, ∃ f : FnInfo, w.fns.lookup key = some entry ∧
    entry.state = .done f ∧ f.key = key ∧ f.law = true ∧
    d.accepts (.global key) f.ty = false ∧
    ∃ t, d.bodies.get? key = some t ∧ d.accepts t f.ty = true ∧
    ∃ v X, Meaning.Runs full "M" [] (.name {} "some" []) v ∧
    ∀ (a b c n : Val) (x y e u : Expr),
      Meaning.Comp.gives (applyAt full · v [a,b,c,n]) (.pair n .proof) ∧
      ∀ K, At d.fams.sig (C3.tags w) full K n u X →
        At d.fams.sig (C3.tags w) full K (.pair n .proof)
          (four (placed d t) x y e u) (output (placed d f.ty) x y e u)

private theorem pick {p q r t} (c : Val) :
    ∃ b, Meaning.choose [(.ctor p "refl" [],.name q "refl" []),
        (.wild r,.name t "refl" [])] c = some ([],.name b "refl" []) := by
  cases c with
  | proof => exact ⟨q,rfl⟩
  | con x xs =>
    by_cases eq : "refl" = x
    · subst x; cases xs
      · exact ⟨q,rfl⟩
      · exact ⟨t,rfl⟩
    · exact ⟨t,by simp [Meaning.choose,List.findSome?_cons,Meaning.fits,eq]⟩
  | _ => exact ⟨t,rfl⟩

def dataProof (full : List Module) (v : Val) : Option (Shown
    (∀ a b c n, Meaning.Comp.gives (applyAt full · v [a,b,c,n]) (.pair n .proof))) :=
  match v with
  | .fn _ [] [p,q,r,s] (.tuple _ (.mk _ _ _ (some (.name _ n [])))
      (.cases _ (.name _ z []) "" [(.ctor u₁ "refl" [],.name u₂ "refl" []),
        (.wild u₃,.name u₄ "refl" [])])) => do
    let ⟨h⟩ ← sure (n = s ∧ z = r ∧ r ≠ s ∧ "refl" ≠ p ∧ "refl" ≠ q ∧ "refl" ≠ r ∧ "refl" ≠ s)
    some ⟨by
      obtain ⟨rfl,rfl,ne,i,j,k,l⟩ := h
      intro a b c v
      refine ⟨7,?_⟩
      obtain ⟨_,e⟩ := pick (p := u₁) (q := u₂) (r := u₃) (t := u₄) c
      simp [applyAt,evalAt,local_,List.lookup,Surface.Param.ty,e,
        beq_eq_false_iff_ne.mpr ne,beq_eq_false_iff_ne.mpr i,beq_eq_false_iff_ne.mpr j,
        beq_eq_false_iff_ne.mpr k,beq_eq_false_iff_ne.mpr l]⟩
  | _ => none

def kernelProof (w : World) (t A : Expr) (ok : w.env.kernel.accepts t A = true) :
    Option (Shown (∃ X, Shape w.env.kernel.fams.sig (C3.tags w)
      (placed w.env.kernel t) (placed w.env.kernel A) X)) := do
  let d := w.env.kernel
  match eq : (result ok).val, ty : placed d A with
  | .lam _ _ _ (.lam _ _ _ (.lam _ _ _ (.lam _ _ _ (.pack _ (.var 0) _)))),
    .pi _ _ _ (.pi _ _ _ (.pi _ _ _ (.pi _ _ (.fam k []) (.sigma _ _ (.fam l []) (.fam E _))))) =>
      let ⟨same⟩ ← same? k l
      let ⟨mark⟩ ← sure (∃ p ∈ w.env.families, isEq p.1 = true ∧
        ((d.needs.get? p.1).map (·.name)).getD p.1 = E)
      some ⟨by
        have red : Ev (placed d t) (result ok).val :=
          Even.of (eraseJoin (result ok).property.1.join)
        rw [eq] at red
        rw [same] at ty
        change ∃ X, Shape d.fams.sig (C3.tags w) (placed d t) (placed d A) X
        rw [ty]
        exact ⟨_,shape red mark⟩⟩
  | _,_ => none

def mixed? (w : World) (full : List Module) : Option (Shown (Preserves w full "M.some")) := do
  match h : w.fns.lookup "M.some" with
  | none => none
  | some entry =>
    match st : entry.state with
    | .done f =>
      let ⟨key⟩ ← same? f.key "M.some"
      let ⟨law⟩ ← sure (f.law = true)
      let ⟨blocked⟩ ← sure (w.env.kernel.accepts (.global "M.some") f.ty = false)
      match body : w.env.kernel.bodies.get? "M.some" with
      | none => none
      | some t => do
        let ⟨ok⟩ ← sure (w.env.kernel.accepts t f.ty = true)
        let ⟨kernel⟩ ← kernelProof w _ _ ok
        match ev : evalAt full 1 "M" [] (.name {} "some" []) with
        | none => none
        | some v => do
          let ⟨src⟩ ← dataProof full v
          some ⟨by
            obtain ⟨X,all⟩ := kernel
            refine ⟨entry,f,h,st,key,law,blocked,t,body,ok,v,X,⟨1,ev⟩,?_⟩
            intro a b c n x y e u
            obtain ⟨T,g,k,m,B,term,ty,proof⟩ := all x y e u
            refine ⟨src a b c n,fun K atN => ?_⟩
            exact ((pair_iff (S := T) (y := g) ty proof K).mpr atN).conv term (.refl _)⟩
    | _ => none
end Yuta.Computation.Mixed
