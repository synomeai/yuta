import Yuta.Ownership_Memory_Simulation
namespace Yuta.Memory
open Frag Model

variable {s : Nat → Prop} {h u w z : World} {r mid out caps : Rho}
  {ts : Trees} {vs : List Value} {v y : Value} {m : YutaUsage.Grant} {ms : List YutaUsage.Grant}

theorem RunsArgs.build {op k o} (q : RunsArgs s h r ts u out vs) (mk : Build op k ms)
    (len : vs.length = (ms.filter YutaUsage.Grant.live).length)
    (shape : ∀ p, Shape p o k) (slots : paintValues ms vs = o.slots)
    (grant : Grant s u.length o) :
    Sim s h r (Frag.make op ts.lower).code (u ++ [o]) out [.ptr u.length] := by
  intro p g bs win a xs tail rel lay ok
  obtain ⟨b,ys,d,l,f,t,path⟩ := q.2 p g bs win a xs (op::tail) rel lay ok
  refine ⟨_,ys,d.push (shape p) (fs := paint (ms.filter YutaUsage.Grant.live) (temps vs))
    ((paintTemps _ _).trans slots) grant,l,f,t,?_⟩
  change Path _ _ ⟨_,_,((args ts.lower g bs).1 ++ [op]) ++ tail⟩ _
  rw [List.append_assoc,← d.size]
  refine path.trans (.cons (.new mk (by simpa [temps] using len) ?_) (t.temp _) .nil)
  intro x mem
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem
  rfl

theorem RunsArgs.call {t} (q : RunsArgs s h r ts u mid vs)
    (fn : RunsTree s u mid t w out v) (invoke : Invoke s w v vs z y) :
    RunsTree s h r (.call t ts) z out y := by
  intro p g bs win a xs tail rel lay ok
  let b := args ts.lower g bs
  let c := t.lower.code (shift ts.lower.length g) b.2
  change Window p bs c.2 at win
  obtain ⟨a',ys,d,l,f,k,path⟩ := q.2 p g bs (win.first (t.extendsCode _ _))
    a xs (c.1 ++ .app::tail) rel lay ok
  have sl := l.shiftedBy (temps vs)
  have len : (temps vs).length = ts.lower.length := by simp [temps,q.1]
  rw [len] at sl
  obtain ⟨a'',zs,d',e,j,m,n⟩ := fn p _ b.2 (win.later (ts.prefixCode g bs).length_le)
    a' _ (.app::tail) d sl (k.temps vs)
  rw [← len] at j e
  obtain ⟨us,rfl,fix,layout⟩ := j.strip e
  obtain ⟨b',d'',last⟩ := invoke p a'' us tail d' m.right
  refine ⟨b',us,d'',layout,f.trans fix,m.right,?_⟩
  change Path _ _ ⟨_,_,(b.1 ++ c.1 ++ [.app]) ++ tail⟩ _
  simp only [List.append_assoc,List.singleton_append]
  exact path.trans (n.trans last)

theorem Gather.live {f} (q : Gather f r caps out) :
    ∀ x ∈ caps.filterMap id, x.mode.live = true := by
  induction q with
  | nil => simp
  | skip _ _ ih => exact ih
  | take _ hit _ ih =>
    intro x mem
    rcases List.mem_cons.mp mem with rfl | t
    · cases hit <;> rfl
    · exact ih _ t

theorem paintSame (xs : Stack) (live : ∀ x ∈ xs, x.mode.live = true) :
    (xs.map Slot.mode).filter YutaUsage.Grant.live = xs.map Slot.mode ∧ paint (xs.map Slot.mode) xs = xs := by
  induction xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons x xs ih =>
    obtain ⟨f,p⟩ := ih (fun _ m => live _ (.tail _ m))
    constructor
    · simp [live x (.head _),f]
    · exact congrArg (List.cons x) p

theorem simFn {k A src body}
    (q : Gather (fun i => body.reads (i+1)) r caps out)
    (grant : Grant s h.length (.fn k m A src body caps)) :
    RunsTree s h r (.fn k m A src body) (h ++ [.fn k m A src body caps]) out (.ptr h.length) := by
  intro p g bs win a xs tail rel lay ok
  let use := fun i => body.lower.uses (i+1)
  have same : use = fun i => body.reads (i+1) := by simp [use,Tree.use]
  rw [← same] at q
  let cs := captures g use
  let b := body.lower.code (extend [m] (compact g use)) bs
  let block := b.1 ++ cleanup (cs.length + if m.live then 1 else 0)
  change Window p bs (b.2 ++ [block]) at win
  obtain ⟨env,modes⟩ := q.compacted lay
  have len : cs.length = (caps.filterMap id).length := by
    simpa [cs] using congrArg List.length modes
  have code : closureCode p b.2.length m body caps := by
    change ∃ before : Blocks, let pair := body.lower.code (extend [m] (dense caps)) before
                              b.2.length = pair.2.length ∧ before.length ≤ b.2.length ∧
                              (∀ j, before.length ≤ j → j < b.2.length → p.blocks[j]? = pair.2[j]?) ∧ p.blocks[b.2.length]? =
                                some (pair.1 ++ cleanup ((caps.filterMap id).length + if m.live then 1 else 0))
    rw [← env,← len]
    have le : bs.length ≤ b.2.length := (body.extendsCode _ _).length_le
    refine ⟨bs,rfl,le,win.first (List.prefix_append _ _),?_⟩
    rw [win _ le (by simp),List.getElem?_append_right (Nat.le_refl _)]
    simp [block,b]
  let op := Op.closure m b.2.length (cs.map Prod.snd)
  obtain ⟨ys,l,f,t,c,path⟩ := q.path lay ok a p.blocks [] (by simp [SlotsOK]) (op::tail)
  refine ⟨_,ys,rel.push (.fn code) (fs := caps.filterMap id) rfl grant,l,f,t,?_⟩
  change Path _ _ ⟨_,_,(gather cs 0 ++ [op]) ++ tail⟩ _
  rw [List.append_assoc,← rel.size]
  apply path.trans
  obtain ⟨filter,painted⟩ := paintSame _ q.live
  have mk := Rule.new (bs := p.blocks) (a := a) (args := caps.filterMap id)
    (xs := ys) (ops := tail) (op := op) (.closure (m := m) (ms := cs.map Prod.snd))
    (by rw [show cs.map Prod.snd = _ from modes,filter,List.length_map]) q.live
  change Rule _ _ ⟨a ++ [(_,paint _ _)],_,_⟩ at mk
  simp only [show cs.map Prod.snd = _ from modes,filter,painted] at mk
  exact .cons mk (t.temp _) .nil

end Yuta.Memory
