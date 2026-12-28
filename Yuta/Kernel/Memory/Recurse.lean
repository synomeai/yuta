import Yuta.Kernel.Memory.Feed
namespace Yuta.Memory
open Frag Model
open YutaUsage (Mode)

variable {s : Nat → Prop} {k : String} {arms : Methods} {h u w z q : World}
  {r mid out caps parts : Rho} {m : Mode} {bits : List Bool}
  {f g v l y ih : Value} {used rest : Stack}
  {a : History} {p : Program}

def passOps (m : Mode) (i : Nat) : List Op :=
  if m == linear then [.app] else [.load (i+1),.swap,.app]

theorem passRec (on : m.live = true)
    (call : Invoke s h f (if m == reuse then [v] else []) u g)
    (rel : Corresponds s p h a) (safe : SlotsOK s used) (ok : SlotsOK s (⟨m,v⟩::rest))
    (tail : List Op) :
    ∃ b, Corresponds s p u b ∧ Path s p.blocks
      ⟨a,⟨linear,f⟩::(used ++ ⟨m,v⟩::rest),passOps m used.length ++ tail⟩
      ⟨b,⟨linear,g⟩::(used ++ ⟨m,v⟩::rest),tail⟩ := by
  cases m with
  | pass x =>
    cases x with
    | linear => exact call p a _ tail rel (safe.append ok)
    | reuse => exact passField call .shared rel safe ok tail
    | _ => contradiction
  | _ => contradiction

theorem feedRec (on : m.live = true)
    (call : Invoke s h f (if m == reuse then [v] else []) u g)
    (collect : Gather arms.reads r caps mid) (pick : Choose s k arms u caps v z ih)
    (applyIH : Invoke s z g [ih] q l)
    (next : Feeding s k arms q mid l parts bits w out y) :
    Feeding s k arms h r f (some ⟨m,v⟩::parts) (true::bits) w out y := by
  intro p env table br ms fs ex a used xs tail d c ok safe lay valid
  cases ex with
  | @keep ms fs _ _ _ _ more =>
    let cs := captures env arms.reads
    let total := used.length+1+fs.length
    let ops := feedFrom k table cs total (used.length+1) ms bits ++ tail
    let after := Op.load (used.length+1+cs.length):: .elim k table:: .swap:: .app::ops
    let pre := Slot.mk linear g :: (used ++ ⟨m,v⟩::fs)
    have sz : pre.length = total+1 := by simp [pre,total]; omega
    have st := ok.append safe
    obtain ⟨b,rel,path⟩ := passRec on call d ok (rest := fs ++ xs)
      (by exact safe.append valid) (gather cs (total+1) ++ after)
    obtain ⟨ys,layout,fix,good,cap,gath⟩ :=
      collect.path lay valid b p.blocks pre (st.temp g) after
    rw [sz] at gath
    have align := (collect.compacted lay)
    have denseEq := align.1.symm.trans br.1
    have len : (caps.filterMap id).length = cs.length := by
      simpa [cs] using congrArg List.length align.2.symm
    obtain ⟨x',hit⟩ := liveFetch on v
    have sf := safe.fetched hit
    have field := ok.append (sf.append good)
    obtain ⟨b',rel',sel⟩ := pick p env table br denseEq b _ (.swap:: .app::ops) rel cap (field.temp g)
    obtain ⟨b'',rel'',ap⟩ := applyIH p b' _ ops rel' field
    have valid' := ok.append (show SlotsOK s [x'] from SlotsOK.cons (by simp [SlotsOK]) (sf _ (.head _)))
    obtain ⟨e,us,zs,rec,len',clean,per,layout',keep,st',last⟩ :=
      next p env table br ms fs more b'' (used ++ [x']) ys tail rel'' (c.snoc hit) valid'
        safe.tail layout good
    simp only [List.length_append,List.length_singleton,List.append_assoc,List.singleton_append] at len' last
    refine ⟨e,us,zs,rec,by rw [len',List.length_cons]; omega,clean,per,layout',
      fix.trans keep,st',?_⟩
    rw [List.length_cons,show used.length + (fs.length + 1) = total by unfold total; omega]
    simp only [feedFrom,on,Bool.not_true,↓reduceIte,Bool.false_eq_true,Bool.true_and]
    simp only [List.append_assoc]
    apply path.trans
    simp only [pre,List.cons_append,List.append_assoc] at gath
    apply gath.trans
    have load := loadField (a := b) (bs := p.blocks) (rest := fs ++ ys)
      (tail := .elim k table:: .swap:: .app::ops) hit (caps.filterMap id ++ ⟨linear,g⟩::used)
    simp only [List.length_append,List.length_cons,len,List.append_assoc,List.cons_append] at load
    rw [Nat.add_comm cs.length] at load
    refine .cons load ((cap.append (field.temp g)).temp v) ?_
    apply sel.trans
    exact .cons .swap ((field.temp ih).temp g) (ap.trans last)

end Yuta.Memory
