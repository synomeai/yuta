import research.Memory.EvaluateFeed
namespace Yuta.Memory
open Yuta.Term Yuta.Metatheory Yuta.Admission

theorem PaidArms.pick {d g n k cs arms ps i row j bits t qs m branch u}
    (h : PaidArms d g n k cs arms ps) (pay : ∀ p ∈ ps, Pays p.1 p.2 u)
    (idx : cs[i]? = some ((row,j),bits,t))
    (scope : Yuta.Typing.branchScope n k qs row bits m = .ok branch) :
    ∃ e v, arms.atTag i = some (fieldModes k row.fields,bits,e) ∧
      Paid d g t e v ∧ Pays branch.recursive v u ∧
      ∀ a, e.reads a = true → arms.reads a = true := by
  induction cs generalizing i arms ps with
  | nil => simp at idx
  | cons c cs ih =>
    cases h with
    | cons sc term rest =>
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero,Option.some.injEq] at idx
        cases idx
        rw [sameRec (Yuta.Typing.scopeOK scope).2.2 (Yuta.Typing.scopeOK sc).2.2 rfl]
        exact ⟨_,_,rfl,term,pay _ (List.mem_cons_self ..),fun a hit => by simp [Methods.reads,hit]⟩
      | succ i =>
        obtain ⟨e,v,tag,paid,cost,part⟩ :=
          ih rest (fun p q => pay p (List.mem_cons_of_mem _ q)) (i := i) idx
        exact ⟨e,v,tag,paid,cost,fun a hit => by simp [Methods.reads,part a hit]⟩

theorem proveSelect {D : Fams} {T : Expr} (tab : Tabled D) (deep : Under D T) : Selection D T := by
  rintro k p m bs x arms b g σ r u v rfl offer stock pt ok check
  obtain ⟨f,ty,ix,E,subj,view⟩ := Yuta.Typing.Types.elimination check.has.choose_spec
  obtain ⟨_,j,_,xs,rfl,_,_⟩ := (pt.head ok (subj.conv view)).data
  cases v with
  | unit | moved => cases pt.1
  | ptr i =>
    obtain ⟨_,get,src,_⟩ := pt.lookup ok
    cases src with
    | node found tag fields =>
      cases E.found.symm.trans found
      rename_i actualRow fs
      obtain ⟨_,src,ps,maps,key,paid,bill,rfl⟩ := offer
      cases E.found.symm.trans key
      have lt := (List.getElem?_eq_some_iff.mp tag).choose
      have a := List.getElem?_eq_getElem (show j < src.length by have z := E.arms; rw [List.length_map] at z; rwa [z])
      have route := List.getElem?_eq_getElem (show j < p.length by rw [E.routes]; exact lt)
      have arm := List.getElem?_map (f := Yuta.Metatheory.run σ) (l := src) (i := j)
      rw [a,Option.map_some] at arm
      have sig := tab.table.2.ready.tidy
      obtain ⟨row,s,tag',sc,body,_,size,_⟩ := Yuta.Typing.armParts sig E subj view rfl arm route
      cases tag.symm.trans tag'
      have z : f.shape.rows.zipIdx[j]? = some (actualRow,j) := by simp [tag']
      obtain ⟨e,v,atTag,method,pay,part⟩ :=
        paid.pick (fun _ => bill.pays) (zipAt z (zipAt route a)) sc
      obtain ⟨modes,cost⟩ := scopeRoute (j := j) (sig.fams _ _ E.found).1
        (List.mem_of_getElem? tag') E.size sc
      obtain ⟨ready,reserve⟩ := branchReady stock part pay method.tracks
      rw [← cost] at reserve
      have len := (Yuta.Typing.scopeOK sc).2.1.trans size.symm
      have step := Red.iota (key := k) (m := m) (xs := xs) arm route len
      have path : Relation.TransGen Below _ _ := .single (.inl step)
      have next := deep.down path
      have ck := check.star tab (.cons step.par .refl)
      obtain ⟨head,_,first⟩ := focus ck next
      obtain ⟨c,l,w,ext,sound,red,point,ev⟩ := (first (deep _ path)).1 rfl method maps ready ok head
      have spine : Spine D _ _ _ := ⟨ck,next,_,body,modes⟩
      obtain ⟨d,y,out,parts,spent,add,safe,st,res,expand,cl,feed⟩ :=
        evalFeed tab ⟨f,src,ps,maps,E.found,paid,bill,rfl⟩ (fields.ext ext) len (reserve.ext ext)
          sound point (spine.star tab red)
      refine ⟨d,y,out,ext.trans add,safe,.cons step.par ((appsStar red _).trans st),res,?_⟩
      intro names τ eq
      obtain ⟨slots,run⟩ := feed _ _ eq
      exact .select get atTag slots expand (ev _ _ (add.prev eq)) run cl

end Yuta.Memory
