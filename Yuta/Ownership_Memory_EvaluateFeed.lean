import Yuta.Ownership_Memory_Spine
namespace Yuta.Memory
open Yuta.Term Yuta.Metatheory Yuta.Admission
open YutaUsage (rank)

variable {D : Fams} {k : String} {p : Routes} {mot : Expr} {bs : List Expr} {arms : Methods}
  {g : Ctx} {σ : Sub} {u : Uses} {ms : List YutaUsage.Grant} {fs : Stack} {xs : List Expr}
  {b : Book} {r : Rho} {t : Expr} {f : Value} {bits : List Bool}

theorem offCost {m : YutaUsage.Grant} (off : m.live = false) :
    (keep m).live = false ∧ rank (m.weight.get 1) = 0 := by
  rcases m.cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | contradiction | exact ⟨rfl,rfl⟩

theorem onCost {m : YutaUsage.Grant} {x v} (onOff : m.live = true) (pt : Points b v x) :
    Argument b (keep m) x (if m == reuse then [v] else []) ∧ 0 < rank (m.weight.get 1) := by
  rcases m.cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
    | contradiction | exact ⟨.off rfl,by decide⟩ | exact ⟨.on rfl pt,by decide⟩

theorem evalFeed (tab : Tabled D) (offer : Offers D k p bs arms g σ u)
    (fields : FieldsAt b ms fs xs) (len : bits.length = xs.length)
    (reserve : Reserve D.sig b g σ r u arms.reads (recCost ms bits))
    (ok : SoundBook D.sig b) (fn : Points b f t)
    (sp : Spine D t (inputs k p mot bs xs bits) (inputsModes ms bits)) :
    ∃ c y w parts spent, Ext b c ∧ SoundBook D.sig c ∧
      Star (apps t (inputs k p mot bs xs bits)) w ∧ Points c y w ∧
      Expand ms fs parts ∧ Clear spent ∧
      Future c (fun ty => SlotsOK (shareAt D.sig ty) fs ∧
        Feed (shareAt D.sig ty) k arms b.objs r f parts bits c.objs spent y) := by
  induction ms generalizing b fs xs r t f bits with
  | nil =>
    cases fields
    cases bits with
    | cons => simp at len
    | nil =>
      exact ⟨b,f,t,[],r,.refl _,ok,.refl,fn,.nil,reserve.1 rfl,
        fun _ _ _ => ⟨by simp [SlotsOK],.done⟩⟩
  | cons m ms ih =>
    cases bits with
    | nil => cases fields <;> simp at len
    | cons bit bits =>
      cases fields with
      | @skip _ _ _ _ x off tail =>
        have n := Nat.succ.inj len
        cases bit with
        | false =>
          change Spine D t (x :: inputs k p mot bs _ bits) (m::inputsModes ms bits) at sp
          obtain ⟨_,c,l,w,e,s,h,pt,call,next⟩ := sp.fire tab ok fn (.off off)
          obtain ⟨d,y,z,parts,out,a,good,st,point,ex,cl,ev⟩ :=
            ih (FieldsAt.ext tail e) n (Reserve.ext (cost := recCost ms bits) reserve e) s pt next
          refine ⟨d,y,z,_,out,e.trans a,good,(appsStar h _).trans st,point,.skip off ex,cl,?_⟩
          intro names ty eq
          exact ⟨(ev _ _ eq).1,.direct (call _ _ (a.prev eq)) (ev _ _ eq).2⟩
        | true =>
          obtain ⟨er,zero⟩ := offCost off
          rw [recCost,zero,Nat.zero_add] at reserve
          change Spine D t (x :: .elim k p mot bs x :: inputs k p mot bs _ bits)
            (keep m::m::inputsModes ms bits) at sp
          obtain ⟨_,c,l,w,e,s,h,pt,call,next⟩ := sp.fire tab ok fn (.off er)
          obtain ⟨_,d,j,z,a,good,red,q,call',last⟩ := next.fire tab s pt (.off off)
          obtain ⟨i,y,w',parts,out,ex,sound,st,point,expand,cl,ev⟩ :=
            ih (FieldsAt.ext tail (e.trans a)) n (reserve.ext (e.trans a)) good q last
          refine ⟨i,y,w',_,out,(e.trans a).trans ex,sound,?_,point,.skip off expand,cl,?_⟩
          · exact (appsStar ((Compute.starApp h (.refl (t := .elim k p mot bs x))).trans red) _).trans st
          intro names ty eq
          exact ⟨(ev _ _ eq).1,.erased (call _ _ (a.prev (ex.prev eq))) (call' _ _ (ex.prev eq)) (ev _ _ eq).2⟩
      | @keep _ _ _ _ _ _ on' val tail =>
        rename_i v x fs xs
        have n := Nat.succ.inj len
        cases bit with
        | false =>
          change Spine D t (x :: inputs k p mot bs _ bits) (m::inputsModes ms bits) at sp
          obtain ⟨allow,c,l,w,e,s,h,pt,call,next⟩ := sp.fire tab ok fn (.on on' val)
          obtain ⟨d,y,z,parts,out,a,good,st,point,ex,cl,ev⟩ :=
            ih (FieldsAt.ext tail e) n (Reserve.ext (cost := recCost ms bits) reserve e) s pt next
          refine ⟨d,y,z,_,out,e.trans a,good,(appsStar h _).trans st,point,.keep on' ex,cl,?_⟩
          intro names ty eq
          refine ⟨?_,.direct (call _ _ (a.prev eq)) (ev _ _ eq).2⟩
          intro slot mem
          rcases List.mem_cons.mp mem with rfl | rest
          · exact allow _ _ (e.prev (a.prev eq)) _ (by simp)
          · exact (ev _ _ eq).1 _ rest
        | true =>
          change Spine D t (x :: .elim k p mot bs x :: inputs k p mot bs _ bits)
            (keep m::m::inputsModes ms bits) at sp
          obtain ⟨argument,pos⟩ := onCost on' val
          obtain ⟨allow,c,l,w,e,s,h,pt,call,next⟩ := sp.fire tab ok fn argument
          rw [recCost] at reserve
          obtain ⟨stock,rest⟩ := reserve.take pos
          obtain ⟨ck,deep,_⟩ := focus (t := .app w (.elim k p mot bs x)) (xs := inputs k p mot bs _ bits)
            next.check next.deep
          obtain ⟨_,_,_,_,_,_,_,check⟩ := ck.app
          obtain ⟨d,j,z,a,good,red,q,sel⟩ :=
            (deep _ (.single (.inr .appR))).2 rfl offer (stock.ext e) (val.ext e) s check
          obtain ⟨_,i,y,w',ex,sound,st,point,call',last⟩ :=
            (next.arg tab red).fire tab good (pt.ext a) (.on on' q)
          have all := (e.trans a).trans ex
          obtain ⟨o,y',z',parts,out,add,safe,red',res,expand,cl,ev⟩ :=
            ih (FieldsAt.ext tail all) n (rest.ext all) sound point last
          refine ⟨o,y',z',_,out,all.trans add,safe,?_,res,.keep on' expand,cl,?_⟩
          · exact (appsStar ((Compute.starApp h red).trans st) _).trans red'
          intro names ty eq
          have old := ex.prev (add.prev eq)
          refine ⟨?_,.recurse on' (call _ _ (a.prev old)) stock.capture (sel _ _ old)
            (call' _ _ (add.prev eq)) (ev _ _ eq).2⟩
          intro slot mem
          rcases List.mem_cons.mp mem with rfl | more
          · change Allows _ m v
            intro same
            subst m
            exact allow _ _ (e.prev (a.prev old)) v (by simp) rfl
          · exact (ev _ _ eq).1 _ more

end Yuta.Memory
