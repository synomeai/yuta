import Yuta.Ownership_Memory_Closure
namespace Yuta.Memory
open Yuta.Term Yuta.Metatheory Yuta.Admission
open YutaUsage (Fits)

variable {D : Fams} {g : Ctx} {σ : Sub} {b c : Book} {r : Rho} {u v : Uses}
  {ms : List YutaUsage.Grant} {xs ys : List Expr} {ts : Trees} {T : Expr} {m : YutaUsage.Grant}
  {f x A B : Expr} {z : Tree}

def ArgsResult (D : Fams) (xs : List Expr) (b : Book) (r : Rho) (ts : Trees) (ms : List YutaUsage.Grant) :=
  ∃ c vs ys, Ext b c ∧ SoundBook D.sig c ∧ Compute.Stars xs ys ∧
    vs.length = (ms.filter YutaUsage.Grant.live).length ∧ FieldsAt c ms (paintValues ms vs) ys ∧
    Future c (fun ty => EvalArgs (shareAt D.sig ty) b.objs r ts c.objs (burn ts.reads r) vs)

theorem evalArgs (paid : PaidArgs (Yuta.Typing.flat D.sig) g ms xs ts u)
    (maps : Yuta.Typing.Maps D.sig σ g []) (ih : ∀ x ∈ xs, Task D (Yuta.Metatheory.run σ x) ∧ Checked D (Yuta.Metatheory.run σ x)) :
    ∀ b r, Stock D.sig b g σ r u ts.reads → SoundBook D.sig b →
      ArgsResult D (xs.map (Yuta.Metatheory.run σ)) b r ts ms := by
  induction paid using PaidArgs.rec
    (motive_1 := fun _ _ _ _ _ => True)
    (motive_3 := fun _ _ _ _ _ _ _ => True) with
  | nil =>
    intro b r _ ok
    refine ⟨b,[],[],.refl _,ok,.nil,rfl,.nil,?_⟩
    intro names ty eq
    rw [show Trees.nil.reads = (fun _ => false) by rfl,burn_false]
    exact .nil
  | skip off _ rest =>
    intro b r st ok
    obtain ⟨c,vs,ys,e,h,red,len,fields,ev⟩ :=
      rest maps (fun x m => ih x (.tail _ m)) b r (st.skip off) ok
    refine ⟨c,vs,_::ys,e,h,.cons .refl red,by simp [off,len],.skip off ?_,ev⟩
    simpa [paintValues,off] using fields
  | @keep g x t u ms xs es v m on head tail _ rest =>
    intro b r st ok
    have flip := Stock.flip (f := t.reads) (l := es.reads) st
    obtain ⟨c,vs,ys,e,h,red,len,fields,ev⟩ :=
      rest maps (fun x m => ih x (.tail _ m)) b r (flip.first tail.tracks) ok
    have ready := (flip.second tail.tracks (weighted on head.tracks)).unscale.ext e
    obtain ⟨task,ck⟩ := ih x (.head _)
    obtain ⟨d,w,y,ext,sound,re,pt,eval⟩ := task rfl head maps ready h ck
    refine ⟨d,w::vs,y::ys,e.trans ext,sound,.cons re red,by simp [on,len],?_,?_⟩
    · simp only [paintValues,List.filter_cons,on,↓reduceIte,List.zipWith_cons_cons]
      exact .keep on pt (fields.ext ext)
    · intro names ty eq
      have same : (Trees.cons t es).reads = fun i => es.reads i || t.reads i :=
        by funext i; rw [Trees.reads,Bool.or_comm]
      rw [same,burn_or]
      exact .cons (ev _ _ (ext.prev eq)) (eval _ _ eq)
  | _ => trivial

theorem argOne {vs} (len : List.length vs = ([m].filter YutaUsage.Grant.live).length)
    (q : FieldsAt b [m] (paintValues [m] vs) [x]) : Argument b m x vs := by
  cases on : m.live with
  | false => simp [on] at len; subst vs; exact .off on
  | true =>
    simp [on] at len
    obtain ⟨v,rfl⟩ := List.length_eq_one_iff.mp len
    simp only [paintValues,List.filter_cons,on,↓reduceIte,List.zipWith_cons_cons] at q
    cases q with
    | keep _ pt => exact .on on pt
    | skip off => simp [on] at off

theorem Smaller.star (sm : Smaller D T) {U} (st : Star T U) : Smaller D U :=
  fun _ h => sm _ ((Compute.Upto.star st).over h)

theorem evalCall {k ty} (tab : Tabled D)
    (sm : Smaller D (Yuta.Metatheory.run σ (.app f x)))
    (fn : Yuta.Typing.Types D.sig g f ty) (view : Join ty (.pi k m A B))
    (p : Paid (Yuta.Typing.flat D.sig) g f z u) (a : PaidArgs (Yuta.Typing.flat D.sig) g [m] [x] ts v)
    (maps : Yuta.Typing.Maps D.sig σ g [])
    (st : Stock D.sig b g σ r (plus u v) (Tree.call z ts).reads)
    (ok : SoundBook D.sig b) (ck : Checked D (Yuta.Metatheory.run σ (.app f x))) :
    ResultOf D (Yuta.Metatheory.run σ (.app f x)) b r (.call z ts) := by
  rw [runApp] at ck sm ⊢
  obtain ⟨_,_,_,_,_,_,cf,cx⟩ := ck.app
  have flip := Stock.flip (f := z.reads) (l := ts.reads) st
  obtain ⟨c,vs,ys,e,h,red,len,fields,ev⟩ := evalArgs a maps
    (by intro y mem; simp at mem; subst y; exact ⟨sm _ (.single (.inr .appR)),cx⟩)
    b r (flip.first a.tracks) ok
  cases red with
  | cons arg rest =>
    cases rest
    obtain ⟨d,w,y,ext,sound,re,pt,eval⟩ := sm _ (.single (.inr .appL)) rfl p maps
      ((flip.second a.tracks p.tracks).ext e) h cf
    have typed := Yuta.Typing.substitution tab.table.2.ready.tidy (fn.conv view) maps
    rw [runPi] at typed
    have step := Compute.starApp re arg
    obtain ⟨endB,val,result,last,book,star,pnt,ap⟩ :=
      evalApply tab (sm.star step) pt ((argOne len fields).ext ext)
        (Yuta.Typing.multiType tab.table.2.ready.tidy typed re) sound (ck.star tab step)
    refine ⟨endB,val,result,(e.trans ext).trans last,book,step.trans star,pnt,?_⟩
    intro names τ eq
    have same : (Tree.call z ts).reads = fun i => ts.reads i || z.reads i :=
      by funext i; rw [Tree.reads,Bool.or_comm]
    rw [same,burn_or]
    exact .call (ev _ _ ((ext.trans last).prev eq)) (eval _ _ (last.prev eq)) (ap _ _ eq)

end Yuta.Memory
