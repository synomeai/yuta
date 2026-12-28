import Yuta.Kernel.Memory.Book

namespace Yuta.Memory
open UK2 UK3 OneContext
open UK3.Compute (settled)

variable {D : Fams} {t T : Expr} {r : Tree} {g : Ctx}

theorem TreeAt.produces (tab : Tabled D) (er : TreeAt (Param.flat D.sig) g t r) :
    g = [] → ∀ {A}, Param.Types D.sig [] t A → Shown D [] t → settled t = true →
      Produces D.sig r t A := by
  induction er using TreeAt.rec
    (motive_2 := fun g ms xs es _ => g = [] → ∀ {seen bs paid},
      Param.Insts D.sig [] seen bs xs → bs.map Binder.mode = ms →
      (∀ x ∈ xs, Shown D [] x) → (∀ x ∈ xs, settled x = true) →
      (paid → PaysFields D.sig seen bs xs) → ProducesArgs D.sig es ms xs paid)
    (motive_3 := fun _ _ _ _ _ => True) with
  | var | app | split | elim =>
    intro _ _ j _ nf
    obtain ⟨_,v⟩ := Normal.value tab.table.2.closed ⟨⟨_,j⟩,nf⟩
    cases v
  | univ => exact fun _ _ _ _ _ => producesImm _ _ (fun _ => .univ)
  | pi => exact fun _ _ _ _ _ => producesImm _ _ (fun _ => .pi)
  | sigma => exact fun _ _ _ _ _ => producesImm _ _ (fun _ => .sigma)
  | fam => exact fun _ _ _ _ _ => producesImm _ _ (fun _ => .fam)
  | lam body _ =>
    rintro rfl _ j _ _
    exact producesLambda (.lam body) j
  | @pack S b c L R g x y es view _ ih =>
    intro eq A j sh nf
    rw [Param.flatAct] at view
    obtain ⟨m,n,P,Q,z,args,join⟩ := j.form
    obtain ⟨rfl,rfl,_,_⟩ := (view.symm.trans z).sigma
    cases sh with
    | pack other _ sx sy give _ =>
      obtain ⟨rfl,rfl,_,_⟩ := (view.symm.trans other).sigma
      simp only [settled,Bool.and_eq_true] at nf
      have fields : ProducesArgs D.sig es [b,c] [x,y] (Copyable D.sig (marks []) A) := by
        apply ih eq args rfl
        · simp [sx,sy]
        · simp [nf.1.2,nf.2]
        intro cp i a atA live
        obtain ⟨l,r⟩ := copyPair (cp.join (join.symm.trans z)) give
        match i with
        | 0 => simp at atA; subst a; simpa using l live
        | 1 => simp at atA; subst a; simpa using r live
        | _+2 => simp at atA
      exact producesBox j fields (.pair b c) (fun _ => rfl)
        (fun q => .pair view q) id (fun e l g => .pair e l g)
  | @intro k f tag row g xs es found atRow _ ih =>
    intro eq A j sh nf
    obtain ⟨_,_,key,idx,args,_⟩ := j.form
    cases found.symm.trans key
    cases atRow.symm.trans idx
    have pay := payload tab .nil j sh
    cases sh with
    | intro key idx shown _ _ =>
      simp only [settled,List.all_eq_true,List.forall_mem_map,id_eq] at nf
      have fields := ih eq (paid := Copyable D.sig (marks []) A) args rfl shown nf
      have paid : Copyable D.sig (marks []) A →
          PaysFields D.sig [] (row.fields.map (Field.binding k)) xs := by
        intro cp
        obtain ⟨_,_,key',idx',q⟩ := pay cp
        cases found.symm.trans key'
        cases atRow.symm.trans idx'
        intro i b e live
        simpa using q i b e live
      exact producesBox j (fields paid) (.node k tag _) (fun _ => rfl)
        (fun q => .node found atRow q) id (fun e l g => .node e l g)
  | nil =>
    rename_i eq seen bs paid args modes sh nf pay
    cases args
    exact producesNil
  | skip off _ ih =>
    rename_i eq seen bs paid args modes sh nf pay
    cases args with
    | cons j rest =>
      simp only [List.map_cons,List.cons.injEq] at modes
      exact (ih eq rest modes.2 (fun _ m => sh _ (.tail _ m)) (fun _ m => nf _ (.tail _ m))
        (fun p => (pay p).tail)).skip off
  | keep on _ _ x xs =>
    rename_i eq seen bs paid args modes sh nf pay
    cases args with
    | cons j rest =>
      simp only [List.map_cons,List.cons.injEq] at modes
      apply (xs eq rest modes.2 (fun _ m => sh _ (.tail _ m)) (fun _ m => nf _ (.tail _ m))
        (fun p => (pay p).tail)).keep on (x eq j (sh _ (.head _)) (nf _ (.head _)))
      intro p
      simpa using pay p 0 _ rfl (by rw [modes.1]; exact on)
  | empty | cons => trivial

def initialBook : Book := ⟨[],Expr.var,Expr.var⟩

theorem normalFront (tab : Tabled D) (er : TreeOf D.sig t r)
    (j : Param.Types D.sig [] t T) (sh : Shown D [] t) (nf : settled t = true) :
    Intro r ∧ ∃ w v names ty, Eval (shareAt D.sig ty) [] [] r w [] v ∧
      TypedWorld D.sig w names ty ∧ Says names v t := by
  obtain ⟨form,build⟩ := TreeAt.produces tab er rfl j sh nf
  obtain ⟨c,v,_,st,q⟩ := build initialBook (by simp [Stable,TypedWorld,initialBook])
  obtain ⟨ev,say,_⟩ := q c.terms c.ty (.refl _)
  exact ⟨form,c.objs,v,c.terms,c.ty,ev,st _ _ (.refl _),say⟩

theorem checkedSettled {is : List Item} {u} (tab : Tabled D) (b : Built D is)
    (full : Whole is) (ok : TermOK D (scope is) t T u)
    (nf : settled ((scope is).at_ t) = true) :
    ∃ p, Compiles D.sig ((scope is).at_ t) p ∧ Guarantees D.sig ((scope is).at_ t) p := by
  obtain ⟨r,er⟩ := treeExists tab b full ok
  obtain ⟨j,sh,_⟩ := b.safe tab.table.2 ok .refl
  rw [wholeCtx full] at j sh
  obtain ⟨form,_,_,_,_,ev,tw,say⟩ := normalFront tab er j sh nf
  exact certify er ev tw say .refl (introBack form ev) tab b full ok

end Yuta.Memory
