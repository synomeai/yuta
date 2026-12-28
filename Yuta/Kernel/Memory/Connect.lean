import Yuta.Kernel.Memory.Contract

namespace Yuta.Memory
open UK2 UK3 OneContext Model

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

theorem Erase.tree {d g t e} (er : Erase d g t e) : ∃ r, TreeAt d g t r ∧ r.lower = e := by
  induction er using Erase.rec
    (motive_2 := fun g ms xs es _ => ∃ rs, ArgsOf d g ms xs rs ∧ rs.lower = es)
    (motive_3 := fun g k cs es _ => ∃ rs, MethodsOf d g k cs rs ∧ rs.lower = es) with
  | var => exact ⟨_,.var,rfl⟩
  | univ => exact ⟨_,.univ,rfl⟩
  | pi => exact ⟨_,.pi,rfl⟩
  | sigma => exact ⟨_,.sigma,rfl⟩
  | fam => exact ⟨_,.fam,rfl⟩
  | lam _ ih => obtain ⟨_,z,rfl⟩ := ih; exact ⟨_,.lam z,rfl⟩
  | pack v _ ih => obtain ⟨_,z,rfl⟩ := ih; exact ⟨_,.pack v z,rfl⟩
  | intro k j _ ih => obtain ⟨_,z,rfl⟩ := ih; exact ⟨_,.intro k j z,rfl⟩
  | app j v _ _ l r =>
    obtain ⟨_,x,rfl⟩ := l; obtain ⟨_,y,rfl⟩ := r; exact ⟨_,.app j v x y,rfl⟩
  | split j v _ _ l r =>
    obtain ⟨_,x,rfl⟩ := l; obtain ⟨_,y,rfl⟩ := r; exact ⟨_,.split j v x y,rfl⟩
  | elim k p b _ _ l r =>
    obtain ⟨_,x,rfl⟩ := l; obtain ⟨_,y,rfl⟩ := r; exact ⟨_,.elim k p b x y,rfl⟩
  | nil => exact ⟨_,.nil,rfl⟩
  | skip m _ ih => obtain ⟨_,z,rfl⟩ := ih; exact ⟨_,.skip m z,rfl⟩
  | keep m _ _ l r =>
    obtain ⟨_,x,rfl⟩ := l; obtain ⟨_,y,rfl⟩ := r; exact ⟨_,.keep m x y,rfl⟩
  | empty => exact ⟨_,.empty,rfl⟩
  | cons _ _ l r =>
    obtain ⟨_,x,rfl⟩ := l; obtain ⟨_,y,rfl⟩ := r; exact ⟨_,.cons x y,rfl⟩

variable {D : Fams} {is : List Item} {t a : Expr} {u : Uses}

theorem treeExists (tab : Tabled D) (b : Built D is) (full : Whole is)
    (ok : TermOK D (scope is) t a u) : ∃ r, TreeOf D.sig ((scope is).at_ t) r := by
  obtain ⟨_,_,er,_⟩ := compiled tab.table.2 b full ok
  obtain ⟨r,g,_⟩ := er.tree
  exact ⟨r,g⟩

theorem certify {r world v terms ty w}
    (er : TreeOf D.sig ((scope is).at_ t) r)
    (ev : Eval (shareAt D.sig ty) [] [] r world [] v)
    (tw : TypedWorld D.sig world terms ty) (says : Says terms v w)
    (star : Star ((scope is).at_ t) w)
    (real : Realizes (shareAt D.sig ty) r.lower.program world v)
    (tab : Tabled D) (b : Built D is) (_full : Whole is)
    (ok : TermOK D (scope is) t a u) :
    ∃ p, Compiles D.sig ((scope is).at_ t) p ∧ Guarantees D.sig ((scope is).at_ t) p := by
  have gen : Compiles D.sig ((scope is).at_ t) r.lower.program := ⟨_,TreeAt.lower er,rfl⟩
  obtain ⟨hist,tr,links⟩ := real
  have plan := tr.scheduled
  obtain ⟨n,h,stop,ledger⟩ := tr.terminates
  refine ⟨_,gen,Model.safe plan,fun _ _ _ f => noLeaks plan f,?_,plan,terms,ty,
    ⟨r,world,v,er,rfl,ev,tw,fun n => (links n).1⟩,?_⟩
  · obtain ⟨k,nf,f⟩ := Compute.ends (tab.table.2.ready.strong (b.stands tab.table.2).formed ok.typed)
    obtain ⟨red,settled⟩ := Compute.correct (f k (Nat.le_refl _))
    obtain ⟨z,q,m⟩ := confluence star red
    have link := (links n).1
    rw [stop] at link
    exact ⟨n,h,v,w,nf,stop,⟨terms,ty,⟨world,tw,link⟩,says,fun _ e => ledger.target e⟩,
      star,(Compute.starSettled m settled).symm ▸ q,k,f⟩
  · intro j
    exact ⟨⟨world,tw,(links j).1⟩,(links j).2,fun _ _ e =>
      uniqueReference plan j (fun l _ => (links l).2) e⟩

theorem combine (front : FrontEnd) (back : BackEnd)
    (tab : Tabled D) (b : Built D is) (full : Whole is)
    (ok : TermOK D (scope is) t a u) :
    ∃ p, Compiles D.sig ((scope is).at_ t) p ∧ Guarantees D.sig ((scope is).at_ t) p := by
  obtain ⟨_,_,_,_,_,_,er,ev,tw,says,star⟩ := front tab b full ok
  exact certify er ev tw says star (back ev) tab b full ok

end Yuta.Memory
