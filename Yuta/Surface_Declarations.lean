import Yuta.Surface_Resolution

import Yuta.Surface_Inputs

/-! The program-level argument, separated from the proof for a body
under its parameters. Only the declaration selected for this lookup
needs to be considered. -/
namespace Surface.Reread
open Yuta.Term Yuta.Term.Expr Yuta.Metatheory
open _root_.Yuta.Typing (Sig Declared Decl)
open Yuta.Admission.Moves (Even El Ty Vals Shut Ev)

variable {s : Sig} {M : Marks} {all : List Spec} {L : String → Prop} {θ θ₀ : SigMap} {c c₀ : Case}

/-- A type whose values, given `n` arguments, are proofs. -/
def Ends (s : Sig) (M : Marks) : Nat → Expr → Prop
  | 0,A => Proofs s M A
  | n+1,A => ∃ k m X B, Ev A (.pi k m X B) ∧ ∀ u, Shut u → El s.fams u X → Ends s M n (Yuta.Term.subst [u] B)
theorem Ends.conv : ∀ {n A B}, Ends s M n A → Ev B A → Ends s M n B
  | 0,_,_,h,e => Proofs.conv h e
  | _+1,_,_,⟨k,m,X,B,e',f⟩,e => ⟨k,m,X,B,e.trans e',f⟩

/-- Which modules were read, how, and with what in the kernel. `views θ c m v`
says that `v` is how the module `m` was read from the case `c`, and that `θ`
gives the names of that reading their terms. A program that was read as a whole
has one `θ`. One that was put together from parts has one for each part. -/
abbrev Views₀ := SigMap → Case → String → View → Prop

/-- A program as it was compared. -/
structure Program (s : Sig) (M : Marks) (all : List Spec) (views : Views₀) : Prop where
  here : ∀ {θ c m v}, views θ c m v → v.vars = [] ∧ Here s M Plain θ v c
  names : ∀ {θ c m v x f}, views θ c m v → Names v x f → (x == "refl") = false ∧ isUpper x = false
  /-- The function that a name means was compared with the body that the source
  runs. For a name of another part, that part compared it (`θ'`), and the
  kernel's term and type are the same in both. The proofs that laws give are not
  compared, and are all `refl` here. A law whose body was not compared for
  another reason has no body in `all`. -/
  told : ∀ {θ c m v x f m' d b}, views θ c m v → Names v x f → Meaning.body all m x = some (m',d) → d.body = some b →
    (∃ p, b = .name p "refl" [] ∧ "refl" ∉ d.params.map Surface.Param.name ∧ Ends s M d.params.length (θ.act f.ty)) ∨
    ∃ θ' c' own a whole, views θ' c' m' own ∧ IsTy s (One θ') Plain a ∧ Ev (θ.act f.ty) (θ'.act a) ∧ In Plain 0 whole ∧ Ev (θ.act (.global f.key)) (θ'.act whole) ∧
      ∃ hs p name u r, Here s M Plain θ' u c' ∧ enter hs p name own b (d.params.map Surface.Param.name) a whole [] u c' = .ok r


/-- A client can name a function without itself being a site where a
body was read. Only the destination needs an initial interpretation. -/
abbrev EntryFor (s : Sig) (M : Marks) (all : List Spec) (views : Views₀)
    (θ : SigMap) (f : FnInfo) (m' : String) (d : FnDecl) (b : Syn) : Prop :=
    (∃ p, b = .name p "refl" [] ∧ "refl" ∉ d.params.map Surface.Param.name ∧ Ends s M d.params.length (θ.act f.ty)) ∨
    ∃ θ' c' own a whole, views θ' c' m' own ∧ IsTy s (One θ') Plain a ∧ Ev (θ.act f.ty) (θ'.act a) ∧ In Plain 0 whole ∧ Ev (θ.act (.global f.key)) (θ'.act whole) ∧
      ∃ hs p name u r, Here s M Plain θ' u c' ∧ enter hs p name own b (d.params.map Surface.Param.name) a whole [] u c' = .ok r


end Surface.Reread
