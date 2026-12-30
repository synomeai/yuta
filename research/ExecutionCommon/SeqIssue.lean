import CheckedRights
import FrameIssue

namespace OneContext.SeqIssue
open UK2 UK3 Param Via CheckedRights
open Research.Ownership (Addr Rights Heap active)
open YutaUsage (Mode Q)
open M1.Total (Rule yields)
variable {D : Fams} {S : Scope} {t : Expr}
variable (L : Rights) (owner : Addr → Option Nat)

/-- Logical invariant only. The list contains actual per-child subheaps.
Intermediate tails need not exhaust the outer linear budget. -/
def Covers (u : Uses) (rs : List Rights) : Prop :=
  ∀ p, (∀ j, owner p = some j → (u j).get 1 ≠ .many) →
    rs.filterMap (fun r => r p) = (Ledger.piece L owner u p).toList

theorem nil : Covers L owner zero [] := by
  intro p _
  cases e : owner p <;> simp [Ledger.piece,e,zero,show (0 : Count).get 1 = 0 from rfl]

theorem cons {v : Uses} {rs} (u : Uses) (h : Covers L owner v rs) :
    Covers L owner (plus u v) (Ledger.piece L owner u :: rs) := by
  intro p cap
  have sub : ∀ j, owner p = some j → (v j).get 1 ≠ .many := by
    intro j e
    have k := cap j e
    change (u j).get 1 + (v j).get 1 ≠ .many at k
    revert k
    cases (u j).get 1 <;> cases (v j).get 1 <;> decide
  rw [List.filterMap_cons,h p sub]
  cases e : owner p with
  | none => simp [Ledger.piece,e]
  | some j =>
    have k := cap j e
    change (u j).get 1 + (v j).get 1 ≠ .many at k
    simp only [Ledger.piece,e,plus,show (u j + v j).get 1 = (u j).get 1 + (v j).get 1 from rfl]
    cases L p <;>
    cases a : (u j).get 1 <;> cases b : (v j).get 1 <;>
      rw [a,b] at k <;> first | contradiction | rfl

abbrev bill {α : Type} (z : {p : Uses × α × List Rights // Covers L owner p.1 p.2.2}) := z.val.1
abbrev Out (α : Type) (p : Rule Uses) := Via (bill (α := α) L owner) p

def two {α : Type} (u v : Uses) (c : α) :
    Out L owner α (yields (plus u v)) :=
  done ⟨(plus u v,c,[Ledger.piece L owner u, Ledger.piece L owner v]),
    cons L owner u (by simpa only [plusZero] using cons L owner v (nil L owner))⟩ rfl

theorem two_order {α} (x y : Uses) (c : α) :
    (two L owner x y c).run.map Subtype.val =
      some (plus x y,c,[Ledger.piece L owner x, Ledger.piece L owner y]) := rfl

/-- The field derivation supplies a list of child bills in field order.
Only this comparison needs the list. FrameIssue itself works in Prop. -/
def Ordered (D : Fams) (S : Scope) : List Mode → List Expr → Uses → List Rights → Prop
  | [],[],u,[] => u = zero
  | b::bs,x::xs,u,z::zs => ∃ l q, Admit D S b.consumes x l ∧
      u = plus (times b.weight l) q ∧ z = Ledger.piece L owner (times b.weight l) ∧
      Ordered D S bs xs q zs
  | _,_,_,_ => False

open FrameIssue
theorem field_order {h live g r ms xs u}
    (fr : FieldInputs h owner D live g S r ms xs u) :
    ∃ rs, Ordered (active h) owner D S ms xs u rs ∧ Covers (active h) owner u rs := by
  induction xs generalizing ms u with
  | nil =>
    cases ms with
    | cons => exact False.elim fr
    | nil =>
      rw [FieldInputs] at fr
      rw [fr.1]
      exact ⟨[],rfl,nil _ _⟩
  | cons x xs ih =>
    cases ms with
    | nil => exact False.elim fr
    | cons b bs =>
      rw [FieldInputs] at fr
      obtain ⟨l,q,ad,rfl,_,_,tail⟩ := fr
      obtain ⟨zs,order,cover⟩ := ih tail
      exact ⟨_ :: zs, ⟨l,q,ad,rfl,rfl,order⟩, cons _ _ _ cover⟩

#print axioms field_order
end OneContext.SeqIssue
