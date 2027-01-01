import Yuta.Ownership_Memory_Emit
namespace Yuta.Memory
open Model Frag

variable {ms : List YutaUsage.Grant} {fs : Stack} {parts : Rho} {m b c : YutaUsage.Grant}
  {s : Nat → Prop} {h u w : World} {i : Nat} {v : Value} {r mid out spent : Rho}

theorem positions_cons (m ms) :
    positions (m::ms) = (if m.live then some (0,m) else none) ::
      shift (if m.live then 1 else 0) (positions ms) := by
  simp only [positions,List.zipIdx_cons,Nat.zero_add,zipTail,List.map_cons,List.map_map,shift]
  congr 1
  apply List.map_congr_left
  rintro ⟨x,i⟩ _
  cases e : m.live <;> cases xh : x.live <;> simp [e,xh]

theorem Expand.sizes (q : Expand ms fs parts) :
    parts.length = ms.length ∧ fs.length = (ms.filter YutaUsage.Grant.live).length ∧ parts.filterMap id = fs := by
  induction q with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | skip off _ ih => simp [off,ih]
  | keep on _ ih => simp [on,ih]

theorem Expand.segment (q : Expand ms fs parts) :
    Segment (positions ms) parts fs := by
  induction q with
  | nil => exact ⟨⟨.nil,by simp [positions]⟩,by simp⟩
  | skip off _ ih =>
    rw [positions_cons,off]
    simp only [Bool.false_eq_true,↓reduceIte,shift_zero]
    exact ⟨⟨.cons .hole ih.fit,ih.distinct⟩,ih.covers⟩
  | @keep ms fs parts m v on _ ih =>
    rw [positions_cons,on]
    have one : Segment [some (0,m)] [some ⟨m,v⟩] [⟨m,v⟩] :=
      ⟨⟨.cons (.present rfl (.inl rfl)) .nil,by simp⟩,by simp⟩
    exact one.append ih

theorem Segment.reverse {g : Env} (q : Segment g r fs) : Segment g.reverse r.reverse fs := by
  have eq : sites g.reverse = (sites g).reverse := by simp [sites]
  refine ⟨⟨?_,by rw [eq]; exact List.reverse_perm _ |>.nodup_iff.mpr q.distinct⟩,by simpa [eq] using q.covers⟩
  have fit := q.fit
  clear q eq
  induction fit with
  | nil => exact .nil
  | cons z _ ih =>
    rw [List.reverse_cons,List.reverse_cons]
    exact ih.append (.cons z .nil)

theorem Segment.suffix {g : Env} (q : Segment g r fs) (xs : Stack) : Layout g r (fs ++ xs) :=
  q.toLayout.change (fun _ m => List.getElem?_append_left (q.toLayout.bound m))

theorem simSplit {x t} (q : RunsTree s h r x u mid (.ptr i))
    (get : u[i]? = some (.pair b c fs)) (safe : SlotsOK s fs) (partsOK : Expand [b,c] fs parts)
    (body : RunsTree s u (parts.reverse ++ mid) t w (spent ++ out) v)
    (len : spent.length = 2) (clear : Clear spent) :
    RunsTree s h r (.split b c x t) w out v := by
  intro p g bs win a xs tail rel lay ok
  let first := x.lower.code g bs
  let next := t.lower.code (extend [b,c] g) first.2
  let clean := cleanup ([b,c].filter YutaUsage.Grant.live).length
  change Window p bs next.2 at win
  obtain ⟨a',ys,d,l,f,k,path⟩ := q p g bs (win.first (t.extendsCode _ _))
    a xs (.split b c::(next.1 ++ (clean ++ tail))) rel lay ok
  obtain ⟨_,addr,shape⟩ := d.find get
  cases shape
  have seg := partsOK.segment.reverse
  have more := seg.join l
  have size := partsOK.sizes.2.1
  rw [size] at more
  obtain ⟨z,zs,e,l',fix,valid,path'⟩ := body p (extend [b,c] g) first.2
    (win.later (x.extendsCode _ _).length_le) a' _ (clean ++ tail) d more (safe.append k)
  unfold extend at l' fix
  rw [← size] at l' fix
  obtain ⟨pre,post,rfl,le,drop,layout,keep⟩ :=
    seg.cut l' (by rw [List.length_reverse,partsOK.sizes.1,len]; rfl) fix clear
  refine ⟨z,post,e,layout,f.trans keep,valid.right,?_⟩
  change Path _ _ ⟨_,_,(first.1 ++ [.split b c] ++ next.1 ++ clean) ++ tail⟩ _
  simp only [List.append_assoc,List.singleton_append]
  apply path.trans
  refine .cons (.openBox addr (.pair size)) (safe.append k) (path'.trans ?_)
  have last := drop.path (a := z) (bs := p.blocks) (v := v) (tail := tail) valid
  rw [le,size] at last
  exact last

theorem invokeUse {bs : Blocks} {idx : Nat} {body vs caps xs}
    (block : bs[idx]? = some body) (len : List.length vs = ([m].filter YutaUsage.Grant.live).length)
    (allow : ∀ v ∈ vs, Allows s m v) :
    Use bs .app (.fn m idx) caps (temps vs ++ xs) (paintValues [m] vs ++ caps ++ xs) body ∧
      SlotsOK s (paintValues [m] vs) := by
  cases e : m.live with
  | false =>
    simp [e] at len
    subst vs
    simp only [paintValues,List.filter_cons,e,Bool.false_eq_true,↓reduceIte]
    exact ⟨.erased e block,by simp [SlotsOK]⟩
  | true =>
    simp [e] at len
    obtain ⟨v,rfl⟩ := List.length_eq_one_iff.mp len
    simp only [paintValues,List.filter_cons,e,↓reduceIte]
    exact ⟨.call e block,SlotsOK.cons (by simp [SlotsOK]) (allow v (.head _))⟩

theorem simApply {k A src body caps vs param}
    (get : h[i]? = some (.fn k m A src body caps)) (len : List.length vs = ([m].filter YutaUsage.Grant.live).length)
    (safe : SlotsOK s (caps.filterMap id)) (ex : Expand [m] (paintValues [m] vs) param)
    (allow : ∀ v ∈ vs, Allows s m v)
    (run : RunsTree s h (param ++ caps) body w spent v) (clear : Clear spent) :
    Invoke s h (.ptr i) vs w v := by
  intro p a xs tail rel ok
  obtain ⟨_,addr,shape⟩ := rel.find get
  cases shape with
  | @fn idx _ _ _ _ _ _ code =>
    obtain ⟨before,idEq,le,win,block⟩ := code
    let env := extend [m] (dense caps)
    let b := body.lower.code env before
    change idx = b.2.length at idEq
    subst idx
    have seg := ex.segment.reverse.append (dense_segment caps)
    have eq : param.reverse = param := by
      have l := ex.sizes.1
      obtain ⟨_,e⟩ := List.length_eq_one_iff.mp l
      simp [e]
    rw [eq,ex.sizes.2.1] at seg
    let clean := cleanup ((caps.filterMap id).length + if m.live then 1 else 0)
    change p.blocks[b.2.length]? = some (b.1 ++ clean) at block
    obtain ⟨use,per⟩ := invokeUse (caps := caps.filterMap id) (xs := xs) block len allow
    have good := (per.append safe).append ok
    obtain ⟨a',ys,d,l,f,q,path⟩ := run p env before win a _ (clean ++ tail) rel (seg.suffix xs) good
    obtain ⟨pre,rfl,sz,c⟩ := seg.done l f clear
    refine ⟨a',d,.cons (.openBox addr use) good ?_⟩
    rw [List.append_assoc b.1]
    apply path.trans
    have last := c.path (bs := p.blocks) (a := a') (tail := tail) (v := v) q
    have size : pre.length = (caps.filterMap id).length + if m.live then 1 else 0 := by
      rw [sz,List.length_append,ex.sizes.2.1,Nat.add_comm]
      cases on : m.live <;> simp [on]
    rw [size] at last
    exact last

end Yuta.Memory
