import research.Memory.Construct
import research.Memory.Payload

namespace Yuta.Memory
open Yuta.Term Yuta.Metatheory Yuta.Admission
open YutaUsage (Mode)

structure Book where
  objs : World
  terms : Names
  ty : Names

def Agrees (b : Book) (x y : Names) :=
  ∀ i, i < b.objs.length → x i = b.terms i ∧ y i = b.ty i

def Ext (b c : Book) := b.objs <+: c.objs ∧ Agrees b c.terms c.ty

variable {s : Yuta.Typing.Sig} {b c d : Book} {x y : Names} {t T : Expr} {o : Object}

theorem Agrees.refl (b : Book) : Agrees b b.terms b.ty := fun _ _ => ⟨rfl,rfl⟩

theorem Ext.refl (b : Book) : Ext b b := ⟨List.prefix_refl _,.refl _⟩

theorem Ext.prev (f : Ext b c) (a : Agrees c x y) : Agrees b x y := by
  intro i l
  obtain ⟨p,q⟩ := a i (Nat.lt_of_lt_of_le l f.1.length_le)
  exact ⟨p.trans (f.2 i l).1,q.trans (f.2 i l).2⟩

theorem Ext.trans (f : Ext b c) (g : Ext c d) : Ext b d :=
  ⟨f.1.trans g.1,f.prev g.2⟩

def Book.add (b : Book) (o : Object) (t T : Expr) : Book :=
  ⟨b.objs ++ [o],fun i => if i = b.objs.length then t else b.terms i,
    fun i => if i = b.objs.length then T else b.ty i⟩

theorem Book.extendsAdd : Ext b (b.add o t T) :=
  ⟨List.prefix_append _ _,fun _ l => by simp [Book.add,Nat.ne_of_lt l]⟩

theorem Agrees.last (a : Agrees (b.add o t T) x y) :
    x b.objs.length = t ∧ y b.objs.length = T := by
  simpa [Book.add] using a b.objs.length (by simp [Book.add])

def PaysFields (s : Yuta.Typing.Sig) (seen : List Expr) (bs : Ctx) (ts : List Expr) :=
  ∀ i (b : Binder), bs[i]? = some b → b.mode.live = true →
    Copyable s (marks []) (Yuta.Term.subst ((ts.take i).reverse ++ seen) b.ty)

theorem PaysFields.tail {seen bs b} (p : PaysFields s seen (b::bs) (t::ts)) :
    PaysFields s (t::seen) bs ts := by
  intro i z e live
  simpa using p (i+1) z (by simpa using e) live

end Yuta.Memory
