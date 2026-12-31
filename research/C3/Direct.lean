import research.C3.Law

namespace Yuta.Computation.Direct
open Surface Reread Yuta.Metatheory Mixed
open Yuta.Term hiding Val cost
open Meaning (Val evalAt applyAt)
open Yuta.Admission.Moves (Ev)
variable {s : Yuta.Typing.Sig} {M : Marks} {a : List Surface.Spec}

theorem introFn {m ρ xs b t K k u X B}
    (h : ∀ J n w x o, At s M a J w x X →
      applyAt a n (.fn m ρ xs b) [w] = some o →
      At s M a J o (.app t x) (Yuta.Term.subst [x] B)) :
    At s M a K (.fn m ρ xs b) t (.pi k u X B) := by
  rw [At.eq]
  refine .fn (.refl _) fun {k' u' X' B'} e J n _ w x o _ _ rel ap => ?_
  obtain ⟨l,r⟩ := e.ofPi
  exact (h J n w x o ((rel.down (Nat.le_add_right J _)).conv (.refl _) l) ap).conv
    (.refl _) (r.inst (.refl _)).symm

theorem more {m ρ name xs b t K k u X B} (ne : xs ≠ [])
    (h : ∀ J w x, At s M a J (.fn m ((name,w)::ρ) xs b) (.app t x) (Yuta.Term.subst [x] B)) :
    At s M a K (.fn m ρ (name::xs) b) t (.pi k u X B) := by
  apply introFn
  intro J n w x o _ ap
  cases xs with
  | nil => contradiction
  | cons =>
    cases n with
    | zero => cases ap
    | succ n =>
      rw [applyAt.eq_def] at ap
      dsimp only at ap
      rw [applyNil] at ap
      cases ap
      exact h J w x

/-- A declaration-level rule. Its conclusion is independent of any
particular test input and of how the call was reached. -/
def Valid (s : Yuta.Typing.Sig) (M : Marks) (all : List Surface.Spec) (m : String)
    (xs : List String) (b : Syn) (t A : Expr) :=
  xs ≠ [] ∧ ∀ K, At s M all K (.fn m [] xs b) t A

theorem selfEval (a : List Surface.Spec) (m : String) (i : Nat) (ρ : List (String × Val))
    (p : Pos) (x : String) (v : Val) :
    evalAt a (i+1) m ((x,v)::ρ) (.name p x []) = some v := by
  rw [evalAt.eq_def]; simp [local_,List.lookup]

theorem callLocal {f y : String} (diff : f ≠ y) (a : List Surface.Spec)
    (H : String) (k o z : Pos) (id v : Val) :
    evalAt a 5 H [(y,v),(f,id)] (.call k (.name o f []) [.name z y []]) = applyAt a 4 id [v] := by
  have h : local_ [(y,v),(f,id)] f [] = some id := by
    simp [local_,List.lookup,beq_eq_false_iff_ne.mpr diff]
  have lookup : evalAt a 4 H [(y,v),(f,id)] (.name o f []) = some id := by
    rw [evalAt.eq_def]; simp [h]
  rw [evalAt.eq_def]
  simp [h,lookup,selfEval]

theorem helper {f y : String} (diff : f ≠ y) (a : List Surface.Spec)
    (H : String) (k o z : Pos) (id v : Val) :
    applyAt a 7 (.fn H [] [f,y] (.call k (.name o f []) [.name z y []])) [id,v] =
    applyAt a 4 id [v] := by
  rw [applyAt.eq_def]; dsimp only
  rw [applyAt.eq_def]; dsimp only
  rw [callLocal diff]
  simp [applyNil]

/-- Beta reduction through an indirect application of a local identity.
The independent source semantics must resolve the helper and its body. -/
theorem localId {f y n x : String} (distinct : f ≠ y) {m h H d p q r l i j k o z mode ann}
    (hi : isUpper h = false) (ne : h ≠ n) (nr : h ≠ "refl")
    (decl : Meaning.body a m h = some (H,d))
    (bs : d.params.map Surface.Param.name = [f,y])
    (body : d.body = some (.call k (.name o f []) [.name z y []])) (v : Val) :
    applyAt a 9 (.fn m [] [n] (.call p (.name q h [])
      [.lam r [.mk l mode x ann] (.name i x []),.name j n []])) [v] = some v := by
  have nn : d.params ≠ [] := by
    cases e : d.params <;> simp [e] at bs ⊢
  have foo : evalAt a 7 m [(n,v)] (.name q h []) =
      some (.fn H [] [f,y] (.call k (.name o f []) [.name z y []])) := by
    rw [evalAt.eq_def]
    simp [local_,List.lookup,beq_eq_false_iff_ne.mpr ne,hi,nr,decl,body,nn,bs]
  rw [applyAt.eq_def]; dsimp only
  rw [evalAt.eq_def]; dsimp only
  simp [local_,List.lookup,beq_eq_false_iff_ne.mpr ne,hi,foo,nr]
  have lam : evalAt a 7 m [(n,v)] (.lam r [.mk l mode x ann] (.name i x [])) =
      some (.fn m [(n,v)] [x] (.name i x [])) := rfl
  simp [selfEval,lam,helper distinct,applyNil]
  rw [applyAt.eq_def]; dsimp only
  rw [selfEval]; rfl

theorem identityAt {name : String} {m b k u key t i l A K}
    (src : ∀ v, applyAt a 9 (.fn m [] [name] b) [v] = some v)
    (red : Ev t (.lam i l A (.var 0))) :
    At s M a K (.fn m [] [name] b) t (.pi k u (.fam key []) (.fam key [])) := by
  apply introFn
  intro J n w x o rel ap
  have same : o = w := Contracts.returns_unique (a := a) (f := .fn m [] [name] b)
    (x := w) ⟨n,ap⟩ ⟨9,src w⟩
  subst o
  have eq := (red.app (.refl x)).trans .beta
  simp [Yuta.Term.subst,mapVars,lift_zero] at eq
  simp only [Yuta.Term.subst,mapVars,List.map_nil]
  exact rel.conv eq (.refl _)

def identityBody? (s : Yuta.Typing.Sig) (ps : List Piece) (all : List Surface.Spec) (m : String)
    (xs : List String) (b : Syn) (t A : Expr) :
    Option (Shown (Valid s (marksOf ps) all m xs b t A)) := do
  let .ok u := compute t | none
  let ⟨red⟩ ← even? t u
  match eq : u, ty : A, term : b with
  | .lam _ _ _ (.var 0),.pi _ _ (.fam key []) (.fam key' []),
    .call _ (.name _ h []) [.lam _ [.mk _ _ x _] (.name _ x₂ []),.name _ n []] =>
    let ⟨names⟩ ← same? xs [n]
    let ⟨self⟩ ← same? x x₂
    let ⟨same⟩ ← same? key key'
    let ⟨clean⟩ ← sure (isUpper h = false ∧ h ≠ n ∧ h ≠ "refl")
    match decl : Meaning.body all m h with
    | none => none
    | some (_,d) =>
      match body : d.body with
      | some (.call _ (.name _ f []) [.name _ y []]) => do
        let ⟨bs⟩ ← same? (d.params.map Surface.Param.name) [f,y]
        let ⟨distinct⟩ ← sure (f ≠ y)

        some ⟨by
          rw [eq] at red
          rw [same] at ty
          rw [ty,names,term,self]
          exact ⟨by simp,fun _ => identityAt (localId distinct clean.1 clean.2.1 clean.2.2 decl bs body) red⟩⟩
      | _ => none
  | _,_,_ => none
end Yuta.Computation.Direct
