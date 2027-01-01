import Yuta.Ownership_Memory_Select
namespace Yuta.Memory
open Frag Model
variable {s : Nat → Prop} {k : String} {arms : Methods} {h u w z q : World}
  {r mid out caps parts : Rho} {m : YutaUsage.Grant} {bits : List Bool}
  {f g v l y ih : Value} {x x' : Slot} {used rest : Stack}
  {a : History} {p : Program}

theorem liveFetch (on : m.live = true) (v : Value) :
    ∃ y, Fetch ⟨m,v⟩ v y := by
  rcases m.cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
    | contradiction
    | exact ⟨_,.linearMove⟩
    | exact ⟨_,.mixedMove⟩
    | exact ⟨_,.shared⟩

theorem Fetch.spent (hit : Fetch x v x') : x'.mode = reuse ∨ x'.mode = .index := by
  cases hit <;> simp [reuse]

theorem SlotsOK.tail (ok : SlotsOK s (x::rest)) : SlotsOK s rest :=
  fun _ m => ok _ (.tail _ m)

theorem SlotsOK.fetched (ok : SlotsOK s (x::rest)) (hit : Fetch x v x') :
    SlotsOK s (x'::rest) := ok.write (j := 0) rfl hit

theorem Clean.snoc (c : Clean used) (hit : Fetch x v x') : Clean (used ++ [x']) := by
  intro b m
  rcases List.mem_append.mp m with a|a
  · exact c b a
  · simp at a; subst b; exact hit.spent

theorem loadField {bs tail} (hit : Fetch x v x') (pre : Stack) :
    Rule bs ⟨a,pre ++ x::rest,.load pre.length::tail⟩
      ⟨a,⟨linear,v⟩::(pre ++ x'::rest),tail⟩ := by
  cases hit
  · exact .move rfl
  · exact .move rfl
  · exact .copy

theorem passField (call : Invoke s h f [v] u g) (hit : Fetch x v x')
    (rel : Corresponds s p h a) (safe : SlotsOK s used) (ok : SlotsOK s (x::rest)) (tail : List Op) :
    ∃ b, Corresponds s p u b ∧ Path s p.blocks
      ⟨a,⟨linear,f⟩::(used ++ x::rest),.load (used.length+1):: .swap:: .app::tail⟩
      ⟨b,⟨linear,g⟩::(used ++ x'::rest),tail⟩ := by
  have st := safe.append (ok.fetched hit)
  obtain ⟨b,d,path⟩ := call p a _ tail rel st
  exact ⟨b,d,.cons (loadField hit (⟨linear,f⟩::used)) ((st.temp f).temp v)
    (.cons .swap ((st.temp v).temp f) path)⟩

theorem feedDone : Feeding s k arms h r f [] [] h r f := by
  intro p env table br ms fs ex a used xs tail d c ok safe lay valid
  cases ex
  exact ⟨a,used,xs,d,rfl,c,ok,lay,.refl,valid,.nil⟩

theorem feedDirect {o : Option Slot}
    (call : Invoke s h f (o.toList.map Slot.val) u g)
    (next : Feeding s k arms u r g parts bits w out y) :
    Feeding s k arms h r f (o::parts) (false::bits) w out y := by
  intro p env table br ms fs ex a used xs tail d c ok safe lay valid
  cases ex with
  | @skip ms fs _ m off more =>
    let ops := feedFrom k table (captures env arms.reads) (used.length+fs.length) used.length ms bits ++ tail
    obtain ⟨b,rel,path⟩ := call p a _ ops d (ok.append (safe.append valid))
    obtain ⟨z,pre,ys,rec,len,drop,per,layout,fix,st,last⟩ :=
      next p env table br ms fs more b used xs tail rel c ok safe lay valid
    refine ⟨z,pre,ys,rec,len,drop,per,layout,fix,st,?_⟩
    simp only [feedFrom,off,Bool.not_false,↓reduceIte,Bool.false_eq_true,List.singleton_append]
    exact path.trans last
  | @keep ms fs _ m v on more =>
    obtain ⟨y',hit⟩ := liveFetch on v
    let ops := feedFrom k table (captures env arms.reads) (used.length+1+fs.length) (used.length+1) ms bits ++ tail
    have sf := safe.fetched hit
    obtain ⟨b,rel,path⟩ := passField (v := v) call hit d ok (rest := fs ++ xs)
      (by exact safe.append valid) ops
    have good := ok.append (show SlotsOK s [y'] from SlotsOK.cons (by simp [SlotsOK]) (sf _ (.head _)))
    obtain ⟨z,pre,ys,rec,len,drop,per,layout,fix,st,last⟩ :=
      next p env table br ms fs more b (used ++ [y']) xs tail rel (c.snoc hit) good safe.tail lay valid
    simp only [List.length_append,List.length_singleton,List.append_assoc,List.singleton_append] at len last
    refine ⟨z,pre,ys,rec,by rw [len,List.length_cons]; omega,drop,per,layout,fix,st,?_⟩
    rw [List.length_cons,show used.length + (fs.length + 1) = used.length+1+fs.length by omega]
    simp only [feedFrom,on,Bool.not_true,↓reduceIte,Bool.false_eq_true,Bool.false_and,
      Bool.not_false,List.cons_append,List.nil_append]
    exact path.trans last

theorem feedErased (first : Invoke s h f [] u g) (second : Invoke s u g [] z l)
    (next : Feeding s k arms z r l parts bits w out y) :
    Feeding s k arms h r f (none::parts) (true::bits) w out y := by
  intro p env table br ms fs ex a used xs tail d c ok safe lay valid
  cases ex with
  | @skip ms fs _ m off more =>
    let ops := feedFrom k table (captures env arms.reads) (used.length+fs.length) used.length ms bits ++ tail
    have st := ok.append (safe.append valid)
    obtain ⟨b,rel,path⟩ := first p a _ (.app::ops) d st
    obtain ⟨b',rel',path'⟩ := second p b _ ops rel st
    obtain ⟨z,pre,ys,rec,len,drop,per,layout,fix,st,last⟩ :=
      next p env table br ms fs more b' used xs tail rel' c ok safe lay valid
    refine ⟨z,pre,ys,rec,len,drop,per,layout,fix,st,?_⟩
    simp only [feedFrom,off,Bool.not_false,↓reduceIte,Bool.false_eq_true,List.cons_append,List.nil_append]
    exact path.trans (path'.trans last)

end Yuta.Memory
