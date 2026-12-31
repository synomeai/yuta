import research.Memory.Unique
import Yuta.Kernel.Copied

/-! The type side of sharing. These statements are about kernel terms.
Relating the fields and the captured environment to addresses is separate. -/
namespace Yuta.Memory
open Yuta.Term Yuta.Metatheory Yuta.Admission

variable {D : Fams} {g : Ctx} {s : Yuta.Typing.Sig} {x y A B : Expr} {b c : YutaUsage.Grant}

theorem copyPair (p : Copyable s (marks g) (.sigma b c A B))
    (give : Gives s g b x) :
    (b.live = true → Copyable s (marks g) A) ∧
    (c.live = true → Copyable s (marks g) (Yuta.Term.subst [x] B)) := by
  obtain ⟨_,star,ok⟩ := p
  obtain ⟨_,_,rfl,l,r⟩ := star.sigma
  rw [copies] at ok
  have consumes : ∀ m : YutaUsage.Grant, m.live = true → m.consumes = true := by
    intro m h
    rcases m.cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | rfl | contradiction
  constructor
  · intro h
    exact ⟨_,l,by simpa [consumes _ h] using (Bool.and_eq_true _ _).mp ok |>.1⟩
  · intro h
    have right : Copyable s (Yuta.Admission.under b (marks g)) B :=
      ⟨_,r,by simpa [consumes _ h] using (Bool.and_eq_true _ _).mp ok |>.2⟩
    rw [← runPlug]
    apply right.sub
    intro i m
    cases i with
    | zero => exact give (eq_of_beq m)
    | succ i => exact ⟨_,.refl,by simpa [plug,copies,Yuta.Admission.under] using m⟩

def Payload (D : Fams) (g : Ctx) : Expr → Prop
  | .lam k _ _ _ => k = .many
  | .pack S x _ => ∃ b c A B, Join S (.sigma b c A B) ∧
      (b.live = true → Copyable D.sig (marks g) A) ∧
      (c.live = true → Copyable D.sig (marks g) (Yuta.Term.subst [x] B))
  | .intro k j xs => ∃ f r, D.sig.find k = some f ∧ f.shape.rows[j]? = some r ∧
      ∀ q b, (r.fields.map (Field.binding k))[q]? = some b → b.mode.live = true →
        Copyable D.sig (marks g) (Yuta.Term.subst (xs.take q).reverse b.ty)
  | _ => True

theorem payload {t a} (tab : Tabled D) (w : Yuta.Typing.Formed D.sig g) (j : Yuta.Typing.Types D.sig g t a)
    (sh : Shown D g t) (cp : Copyable D.sig (marks g) a) : Payload D g t := by
  cases t <;> try trivial
  case lam k b A e =>
    obtain ⟨_,_,v⟩ := j.form
    obtain ⟨_,r,c⟩ := cp.join v.symm
    obtain ⟨_,_,rfl,_⟩ := r.pi
    cases k with
    | many => rfl
    | once => simp [copies] at c
  case pack S x y =>
    obtain ⟨_,_,_,_,_,_,v⟩ := j.form
    cases sh with
    | pack view _ _ _ gives _ =>
      exact ⟨_,_,_,_,view,copyPair (cp.join (v.symm.trans view)) gives⟩
  case intro k tag xs =>
    obtain ⟨_,_,_,_,_,v⟩ := j.form
    obtain ⟨f,r,key,row,fields⟩ := tab.fields w sh (.conv j v.symm) (cp.join v.symm)
    refine ⟨f,r,key,row,fun q b found live => fields q b found ?_⟩
    generalize b.mode = m at *; rcases m.cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | rfl | contradiction

end Yuta.Memory
