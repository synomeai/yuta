import Yuta.Ownership_Memory_Contract

namespace Yuta.Memory
open Yuta.Term Yuta.Metatheory Yuta.Admission Model

theorem TreeAt.lower {d g t r} (er : TreeAt d g t r) : Erase d g t r.lower := by
  induction er using TreeAt.rec
    (motive_2 := fun g ms xs es _ => EraseArgs d g ms xs es.lower)
    (motive_3 := fun g k cs es _ => EraseArms d g k cs es.lower) with
  | var => exact .var
  | univ => exact .univ
  | pi => exact .pi
  | sigma => exact .sigma
  | fam => exact .fam
  | lam _ ih => exact .lam ih
  | app j v _ _ f x => exact .app j v f x
  | split j v _ _ x t => exact .split j v x t
  | pack v _ xs => exact .pack v xs
  | intro k j _ xs => exact .intro k j xs
  | elim k p b _ _ x a => exact .elim k p b x a
  | nil => exact .nil
  | skip m _ ih => exact .skip m ih
  | keep m _ _ x xs => exact .keep m x xs
  | empty => exact .empty
  | cons _ _ x xs => exact .cons x xs

variable {D : Fams} {is : List Item} {t a : Expr} {u : Uses}

theorem Realizes.owned {s t w v names ty tree} (er : TreeOf s t tree)
    (ev : Eval (shareAt s ty) [] [] tree w [] v) (tw : TypedWorld s w names ty)
    (r : Realizes (shareAt s ty) tree.lower.program w v) : Owned s t tree.lower.program := by
  obtain ⟨_,tr,links⟩ := r
  exact ⟨names,ty,⟨tree,w,v,er,rfl,ev,tw,fun n => (links n).1⟩,fun n => ⟨⟨w,tw,(links n).1⟩,(links n).2,fun _ _ e =>
    uniqueReference tr.scheduled n (fun l _ => (links l).2) e⟩⟩

theorem certify {s t r world v terms ty w}
    (er : TreeOf s t r)
    (ev : Eval (shareAt s ty) [] [] r world [] v)
    (tw : TypedWorld s world terms ty) (says : Says terms v w)
    (star : Star t w)
    (real : Realizes (shareAt s ty) r.lower.program world v)
    (sn : SN t) : Guarantees s t r.lower.program := by
  have own := Realizes.owned er ev tw real
  obtain ⟨_,tr,links⟩ := real
  have plan := tr.scheduled
  obtain ⟨n,h,stop,ledger⟩ := tr.terminates
  refine ⟨Model.safe plan,fun _ _ _ f => noLeaks plan f,?_,plan,own⟩
  obtain ⟨k,nf,f⟩ := Compute.ends sn
  obtain ⟨red,settled⟩ := Compute.correct (f k (Nat.le_refl _))
  obtain ⟨z,q,m⟩ := confluence star red
  have link := (links n).1
  rw [stop] at link
  exact ⟨n,h,v,w,nf,stop,⟨terms,ty,⟨world,tw,link⟩,says,fun _ e => ledger.target e⟩,
    star,(Compute.starSettled m settled).symm ▸ q,k,f⟩

theorem combine (front : FrontEnd) (back : BackEnd)
    (tab : Tabled D) (b : Built D is) (full : Whole is)
    (ok : TermOK D (scope is) t a u) :
    ∃ p, Compiles D.sig ((scope is).at_ t) p ∧ Guarantees D.sig ((scope is).at_ t) p := by
  obtain ⟨_,_,_,_,_,_,er,ev,tw,says,star⟩ := front tab b full ok
  exact ⟨_,⟨_,TreeAt.lower er,rfl⟩,certify er ev tw says star (back ev)
    (tab.table.2.ready.strong (b.stands tab.table.2).formed ok.typed)⟩

end Yuta.Memory
