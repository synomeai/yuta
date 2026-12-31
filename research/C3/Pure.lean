import research.C3.Direct

/-! Checking equation proofs without rewriting the source. A match or
rewrite may compute arbitrarily before it returns. A successful evaluation
must return proof, including under locally bound pattern variables. -/
namespace Yuta.Computation.Original
open Surface Reread Yuta.Metatheory
open Yuta.Term hiding Val cost
open Meaning (Val evalAt applyAt fits choose)
open Yuta.Admission.Moves (Ev)
open _root_.Yuta.Typing (Sig Declared)

mutual
def fresh : Pat → Bool
  | .wild _ => true
  | .var _ x => "refl" != x
  | .tuple _ p q => fresh p && fresh q
  | .ctor _ _ ps => freshAll ps
def freshAll : List Pat → Bool
  | [] => true
  | p::ps => fresh p && freshAll ps
end

abbrev Clear (ρ : List (String × Val)) := ρ.lookup "refl" = none

theorem append {ρ σ} (h : Clear ρ) (g : Clear σ) : Clear (ρ ++ σ) := by
  rw [Clear,List.lookup_append,h,g]; rfl

mutual
theorem matched : ∀ {p v ρ}, fresh p = true → fits p v = some ρ → Clear ρ
  | .wild _,_,_,_,e => by cases e; rfl
  | .var _ _,_,_,h,e => by cases e; simp [fresh] at h; simp [Clear,List.lookup,beq_eq_false_iff_ne.mpr h]
  | .tuple _ p q,v,_,h,e => by
    simp only [fresh,Bool.and_eq_true] at h
    cases v <;> simp only [Meaning.fits] at e
    all_goals first | contradiction | (obtain ⟨_,u,r⟩ := boundOption e
                                       obtain ⟨_,l,t⟩ := boundOption r
                                       cases t
                                       exact append (matched h.2 u) (matched h.1 l))
  | .ctor _ c ps,v,_,h,e => by
    cases v with
    | proof =>
      by_cases eq : c = "refl"
      · subst c; cases ps <;> simp [Meaning.fits] at e
        subst_vars; rfl
      · simp [Meaning.fits,eq] at e
    | con =>
      simp only [Meaning.fits] at e
      split at e; exact matchedAll h e; contradiction
    | _ => simp [Meaning.fits] at e
theorem matchedAll : ∀ {ps vs ρ}, freshAll ps = true → fits.go ps vs = some ρ → Clear ρ
  | [],[],_,_,e => by cases e; rfl
  | [],_::_,_,_,e | _::_,[],_,_,e => by cases e
  | _::_,_::_,_,h,e => by
    simp only [freshAll,Bool.and_eq_true] at h
    rw [fits.go] at e
    obtain ⟨_,u,r⟩ := boundOption e
    obtain ⟨_,l,t⟩ := boundOption r
    cases t
    exact append (matchedAll h.2 u) (matched h.1 l)
end

mutual
def pureProof : Syn → Bool
  | .name _ x ts => x == "refl" && ts.isEmpty
  | .cases _ _ e arms => ("refl" != e) && branches arms
  | .bind _ _ p _ _ b => fresh p && pureProof b
  | .rewrite _ _ _ b => pureProof b
  | _ => false
def branches : List (Pat × Syn) → Bool
  | [] => true
  | (p,b)::xs => fresh p && pureProof b && branches xs
end

theorem selected {xs v ρ b} (h : branches xs = true)
    (e : choose xs v = some (ρ,b)) : Clear ρ ∧ pureProof b = true := by
  induction xs with
  | nil => cases e
  | cons hd xs ih =>
    obtain ⟨p,u⟩ := hd
    simp only [branches,Bool.and_eq_true] at h
    unfold choose at e
    rw [List.findSome?_cons] at e
    cases k : fits p v with
    | none => exact ih h.2 (by simpa [k,choose] using e)
    | some s =>
      simp [k] at e
      obtain ⟨rfl,rfl⟩ := e
      exact ⟨matched h.1.1 k,h.1.2⟩

variable {s : Sig} {M : Marks} {all : List Surface.Spec}
theorem proofValue {m b ρ n v} (h : pureProof b = true) (z : Clear ρ)
    (e : evalAt all n m ρ b = some v) : v = .proof := by
  induction n generalizing ρ b with
  | zero => cases e
  | succ n ih =>
    cases b <;> simp only [pureProof,Bool.and_eq_true,bne_iff_ne,beq_iff_eq,List.isEmpty_iff] at h
    all_goals try contradiction
    case name =>
      obtain ⟨rfl,rfl⟩ := h
      simpa [evalAt,local_,z] using e.symm
    case rewrite => exact ih h z e
    case bind =>
      rw [evalAt.eq_def] at e
      obtain ⟨_,_,e⟩ := boundOption e
      obtain ⟨_,k,e⟩ := boundOption e
      exact ih h.2 (append (matched h.1 k) z) e
    case cases p x eq arms =>
      rw [evalAt.eq_def] at e
      obtain ⟨_,_,e⟩ := boundOption e
      obtain ⟨⟨u,t⟩,k,e⟩ := boundOption e
      obtain ⟨a,b⟩ := selected h.2 k
      have g : Clear (if eq == "" then [] else [(eq,Val.proof)]) := by
        split
        · rfl
        · simp [Clear,List.lookup,beq_eq_false_iff_ne.mpr h.1]
      exact ih b (append (append a g) z) e

end Yuta.Computation.Original
