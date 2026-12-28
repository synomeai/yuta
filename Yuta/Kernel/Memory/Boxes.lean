import Yuta.Kernel.Memory.Arguments
namespace Yuta.Memory
open UK2 UK3 OneContext
open YutaUsage (Mode)

variable {D : Fams} {g : Ctx} {σ : Sub} {b : Book} {r : Rho} {u : Uses}
  {ms : List Mode} {xs : List Expr} {ts : Trees} {m n : Mode}
  {S x y A B : Expr} {fs : Stack} {s : Param.Sig} {names ty : Names}

open Param in
theorem fieldsTyped {s g seen bs xs} (h : Insts s g seen bs xs) :
    ∀ x ∈ xs, Has s g x := by
  induction h using Insts.rec (motive_1 := fun _ _ _ _ => True)
    (motive_3 := fun _ _ _ _ _ _ _ _ => True) with
  | nil => simp
  | cons j _ _ ih =>
    intro x mem
    rcases List.mem_cons.mp mem with rfl|m
    · exact ⟨_,j⟩
    · exact ih x m
  | _ => trivial

theorem FieldsAt.children (q : FieldsAt b ms fs xs) (ok : SoundBook s b) (eq : Agrees b names ty) :
    ∀ {seen bs}, Param.Insts s [] seen bs xs → bs.map Binder.mode = ms →
    PaysFields s seen bs xs → ∀ z ∈ fs, ∀ i, z.val = .ptr i → shareAt s ty i := by
  induction q with
  | nil => simp
  | skip off _ ih =>
    intro seen bs args modes paid
    cases args with
    | cons _ tail => exact ih tail (List.cons.inj modes).2 paid.tail
  | keep on pt _ ih =>
    intro seen bs args modes paid z mem
    cases args with
    | cons j tail =>
      rcases List.mem_cons.mp mem with rfl | mem
      · apply pt.copy ok j _ eq
        have hit := (List.cons.inj modes).1
        simpa using paid 0 _ rfl (by rw [hit]; exact on)
      · exact ih tail (List.cons.inj modes).2 paid.tail z mem

theorem evalPack (tab : Tabled D) (sm : Smaller D (UK3.run σ (.pack S x y)))
    (view : Join S (.sigma m n A B)) (p : PaidArgs (Param.flat D.sig) g [m,n] [x,y] ts u)
    (maps : Param.Maps D.sig σ g []) (st : Stock D.sig b g σ r u ts.reads)
    (ok : SoundBook D.sig b) (ck : Checked D (UK3.run σ (.pack S x y))) :
    ResultOf D (UK3.run σ (.pack S x y)) b r (.pair m n ts) := by
  rw [runPack] at sm ck ⊢
  obtain ⟨_,_,_,_,_,_,jx,jy⟩ := Param.packNeeds ck.has
  have checks : ∀ z ∈ [x,y], Task D (UK3.run σ z) ∧ Checked D (UK3.run σ z) := by
    cases ck.shown with
    | pack _ _ sx sy _ _ =>
      intro z mem
      simp at mem
      rcases mem with rfl | rfl
      · exact ⟨sm _ (.single (.inr .packL)),⟨_,jx⟩,sx⟩
      · exact ⟨sm _ (.single (.inr .packR)),⟨_,jy⟩,sy⟩
  obtain ⟨c,vs,ys,e,h,red,len,fields,ev⟩ := evalArgs p maps checks b r st ok
  cases red with
  | cons l rest =>
    cases rest with
    | cons right last =>
      cases last
      have star := Compute.starPack (s := UK3.run σ S) .refl l right
      have check := ck.star tab star
      obtain ⟨T,j⟩ := check.has
      have vv := view.runBoth σ
      rw [runSigma] at vv
      have src := Source.pair (s := D.sig) vv fields
      refine ⟨_,_,_,e.trans Book.extendsAdd,h.add src j,star,.new,?_⟩
      intro names ty eq
      refine .pair (ev _ _ (Book.extendsAdd.prev eq)) len ?_
      intro z mem cp
      unfold shareAt at cp
      rw [eq.last.2] at cp
      obtain ⟨_,_,_,_,v,args,join⟩ := j.form
      obtain ⟨rfl,rfl,_,_⟩ := (vv.symm.trans v).sigma
      cases check.shown with
      | pack other _ _ _ give _ =>
        obtain ⟨rfl,rfl,_,_⟩ := (vv.symm.trans other).sigma
        apply fields.children h (Book.extendsAdd.prev eq) args rfl _ z mem
        intro i a get live
        obtain ⟨first,second⟩ := copyPair (cp.join (join.symm.trans v)) give
        match i with
        | 0 => simp at get; subst a; simpa using first live
        | 1 => simp at get; subst a; simpa using second live
        | _+2 => simp at get

theorem evalIntro {k} {j : Nat} {f row} (tab : Tabled D) (sm : Smaller D (UK3.run σ (.intro k j xs)))
    (found : D.sig.find k = some f) (tag : f.shape.rows[j]? = some row)
    (p : PaidArgs (Param.flat D.sig) g ((row.fields.map (Field.binding k)).map Binder.mode) xs ts u)
    (maps : Param.Maps D.sig σ g []) (st : Stock D.sig b g σ r u ts.reads)
    (ok : SoundBook D.sig b) (ck : Checked D (UK3.run σ (.intro k j xs))) :
    ResultOf D (UK3.run σ (.intro k j xs)) b r
      (.node k j ((row.fields.map (Field.binding k)).map Binder.mode) ts) := by
  rw [runIntro] at sm ck ⊢
  have checks : ∀ z ∈ xs, Task D (UK3.run σ z) ∧ Checked D (UK3.run σ z) := by
    obtain ⟨_,_,_,_,args,_⟩ := ck.has.choose_spec.form
    cases ck.shown with
    | intro _ _ sh _ _ =>
      intro z mem
      have hit := List.mem_map_of_mem (f := UK3.run σ) mem
      exact ⟨sm _ (.single (.inr (.intro hit))),fieldsTyped args _ hit,sh _ hit⟩
  obtain ⟨c,vs,ys,e,h,red,len,fields,ev⟩ := evalArgs p maps checks b r st ok
  have star := red.under (.intro k j) (fun q => .intro q)
  have check := ck.star tab star
  obtain ⟨T,jt⟩ := check.has
  have src := Source.node found tag fields
  refine ⟨_,_,_,e.trans Book.extendsAdd,h.add src jt,star,.new,?_⟩
  intro names ty eq
  refine .node (ev _ _ (Book.extendsAdd.prev eq)) len ?_
  intro z mem cp
  unfold shareAt at cp
  rw [eq.last.2] at cp
  obtain ⟨_,_,key,idx,args,_⟩ := jt.form
  cases found.symm.trans key
  cases tag.symm.trans idx
  obtain ⟨_,_,key',idx',pay⟩ := payload tab .nil jt check.shown cp
  cases found.symm.trans key'
  cases tag.symm.trans idx'
  apply fields.children h (Book.extendsAdd.prev eq) args rfl _ z mem
  intro i a hit live
  simpa using pay i a hit live

end Yuta.Memory
