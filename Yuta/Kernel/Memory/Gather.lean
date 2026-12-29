import Yuta.Kernel.Memory.Compact
namespace Yuta.Memory
open Frag Model
open YutaUsage (Mode)
variable {g : Env} {r caps out : Rho} {f : Nat → Bool} {x y : Slot} {v : Value}
  {m : Mode} {i : Nat} {xs ys : Stack} {s : Nat → Prop} {a : History} {bs : Blocks}

theorem loadAt {tail} (e : xs[i]? = some x) (f : Fetch x v y) (pre : Stack) :
    Rule bs ⟨a,pre ++ xs,.load (i+pre.length)::tail⟩
      ⟨a,⟨linear,v⟩::(pre ++ xs.set i y),tail⟩ := by
  have hit : (pre ++ xs)[i+pre.length]? = some x := by
    rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel,e]
  have q := loadRule (bs := bs) (a := a) (tail := tail) hit f
  rw [List.set_append_right _ _ (by omega),Nat.add_sub_cancel] at q
  exact q

theorem Gather.path (q : Gather f r caps out) (l : Layout g r xs)
    (ok : SlotsOK s xs) (a : History) (bs : Blocks) (pre : Stack) (valid : SlotsOK s pre)
    (tail : List Op) :
    ∃ ys, Layout g out ys ∧ Fixed g xs ys ∧ SlotsOK s ys ∧ SlotsOK s (caps.filterMap id) ∧
      Path s bs ⟨a,pre ++ xs,gather (captures g f) pre.length ++ tail⟩
        ⟨a,caps.filterMap id ++ (pre ++ ys),tail⟩ := by
  induction q generalizing g tail with
  | nil =>
    cases l.fit
    exact ⟨xs,l,.refl,ok,by simp [SlotsOK],.nil⟩
  | skip no _ ih =>
    obtain ⟨fit,d⟩ := l
    cases fit with
    | cons z rest =>
      have nd := by
        exact (show (sites _).Nodup from (Layout.mk rest (by cases z; exact d; exact (List.nodup_cons.mp d).2)).distinct)
      obtain ⟨ys,t,fix,safe,cap,path⟩ := ih ⟨rest,nd⟩ tail
      refine ⟨ys,⟨.cons ?_ t.fit,d⟩,⟨fix.size,?_⟩,safe,cap,?_⟩
      · cases z with
        | hole => exact .hole
        | present e mode => exact .present ((fix.outside _ (List.nodup_cons.mp d).1).trans e) mode
      · intro i n
        exact fix.outside i (fun h => n (by cases z; exact h; exact .tail _ h))
      · simpa [captures_cons,no] using path
  | @take f x v y r caps out yes hit next ih =>
    obtain ⟨fit,d⟩ := l
    cases fit with
    | @cons u _ g _ z rest =>
      cases z with
      | @present i _ m e mode =>
        have eq := mode.resolve_right (by cases hit <;> simp [linear,reuse])
        subst m
        let cs := captures g (fun j => f (j+1))
        have len : cs.length = (caps.filterMap id).length := by
          simpa [cs] using congrArg List.length (next.compacted ⟨rest,(List.nodup_cons.mp d).2⟩).2
        obtain ⟨ys,t,fix,safe,cap,path⟩ := ih ⟨rest,(List.nodup_cons.mp d).2⟩
          ([.load (i+pre.length+cs.length),.bind x.mode] ++ tail)
        have get := (fix.outside _ (List.nodup_cons.mp d).1).trans e
        have full : Layout (some (i,x.mode)::g) (some x::out) ys :=
          ⟨.cons (.present get (.inl rfl)) t.fit,d⟩
        obtain ⟨_,_,j,_,_,post,w⟩ := full.write (i := 0) rfl hit
        cases j
        have st := safe.write get hit
        have allow := ok x (List.mem_of_getElem? e)
        refine ⟨_,post,Fixed.trans ⟨fix.size,fun k n => fix.outside k (fun h => n (.tail _ h))⟩ w,
          st,cap.cons allow,?_⟩
        rw [captures_cons,ite_eq_left yes]
        change Path _ _ ⟨_,_,gather ((i,x.mode)::cs) _ ++ _⟩ _
        rw [gather_cons,List.append_assoc]
        apply path.trans
        have aux := loadAt (a := a) (bs := bs) (tail := .bind x.mode::tail) get hit
          (caps.filterMap id ++ pre)
        rw [List.append_assoc,List.append_assoc,List.length_append,← len,
          show i+(cs.length+pre.length) = i+pre.length+cs.length by omega] at aux
        have good := cap.append (valid.append st)
        refine .cons aux (good.temp v) ?_
        cases hit <;> exact .cons (.bind rfl) (good.cons allow) .nil

end Yuta.Memory
