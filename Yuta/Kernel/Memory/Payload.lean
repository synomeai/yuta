import Yuta.Kernel.Memory.Capture
import Yuta.Kernel.OneContext.Copied

/-! The type side of sharing. These statements are about kernel terms.
Relating the fields and the captured environment to addresses is separate. -/
namespace Yuta.Memory
open UK2 UK3 OneContext
open YutaUsage (Mode)

variable {D : Fams} {g : Ctx} {s : Param.Sig} {x y A B : Expr} {b c : Mode}

theorem copyPair (p : Copyable s (marks g) (.sigma b c A B))
    (give : Gives s g b x) :
    (b.live = true → Copyable s (marks g) A) ∧
    (c.live = true → Copyable s (marks g) (UK2.subst [x] B)) := by
  obtain ⟨_,star,ok⟩ := p
  obtain ⟨_,_,rfl,l,r⟩ := star.sigma
  rw [copies] at ok
  have consumes : ∀ m : Mode, m.live = true → m.consumes = true := by
    intro m h
    cases m <;> first | rfl | contradiction
  constructor
  · intro h
    exact ⟨_,l,by simpa [consumes _ h] using (Bool.and_eq_true _ _).mp ok |>.1⟩
  · intro h
    have right : Copyable s (OneContext.under b (marks g)) B :=
      ⟨_,r,by simpa [consumes _ h] using (Bool.and_eq_true _ _).mp ok |>.2⟩
    rw [← runPlug]
    apply right.sub
    intro i m
    cases i with
    | zero => exact give (eq_of_beq m)
    | succ i => exact ⟨_,.refl,by simpa [plug,copies,OneContext.under] using m⟩

def Payload (D : Fams) (g : Ctx) : Expr → Prop
  | .lam k _ _ _ => k = .many
  | .pack S x _ => ∃ b c A B, Join S (.sigma b c A B) ∧
      (b.live = true → Copyable D.sig (marks g) A) ∧
      (c.live = true → Copyable D.sig (marks g) (UK2.subst [x] B))
  | .intro k j xs => ∃ f r, D.sig.find k = some f ∧ f.shape.rows[j]? = some r ∧
      ∀ q b, (r.fields.map (Field.binding k))[q]? = some b → b.mode.live = true →
        Copyable D.sig (marks g) (UK2.subst (xs.take q).reverse b.ty)
  | _ => True

theorem payload {t a} (tab : Tabled D) (w : Param.Formed D.sig g) (j : Param.Types D.sig g t a)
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
    cases z : b.mode <;> first | rfl | rw [z] at live; contradiction

theorem checkedPayload {is : List Item} {t a u v} (tab : Tabled D)
    (built : Built D is) (whole : Whole is) (ok : TermOK D (scope is) t a u)
    (red : Star ((scope is).at_ t) v)
    (copy : Copyable D.sig (marks []) ((scope is).at_ a)) : Payload D [] v := by
  obtain ⟨j,sh,_⟩ := built.safe tab.table.2 ok red
  rw [wholeCtx whole] at j sh
  exact payload tab .nil j sh copy

end Yuta.Memory
