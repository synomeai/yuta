import Yuta.Kernel.Memory.Branches
namespace Yuta.Memory
open Frag Model
open YutaUsage (Mode)

def Choose (s : Nat → Prop) (k : String) (arms : Methods) (h : World)
    (caps : Rho) (v : Value) (w : World) (y : Value) :=
  ∀ p env table, Branches p k arms env table → dense caps = env →
    ∀ a xs tail, Corresponds s p h a → SlotsOK s (caps.filterMap id) → SlotsOK s xs →
    ∃ z, Corresponds s p w z ∧ Path s p.blocks
      ⟨a,⟨linear,v⟩::(caps.filterMap id ++ xs),.elim k table::tail⟩ ⟨z,⟨linear,y⟩::xs,tail⟩

def Feeding (s : Nat → Prop) (k : String) (arms : Methods) (h : World) (r : Rho)
    (v : Value) (parts : Rho) (bits : List Bool) (w : World) (out : Rho) (y : Value) :=
  ∀ p env table, Branches p k arms env table →
    ∀ ms fs, Expand ms fs parts →
    ∀ a used xs tail, Corresponds s p h a → Clean used → SlotsOK s used →
    SlotsOK s fs → Layout env r xs → SlotsOK s xs →
    ∃ z pre ys, Corresponds s p w z ∧ pre.length = used.length + fs.length ∧ Clean pre ∧
      SlotsOK s pre ∧ Layout env out ys ∧ Fixed env xs ys ∧ SlotsOK s ys ∧
      Path s p.blocks ⟨a,⟨linear,v⟩::(used ++ (fs ++ xs)),
        feedFrom k table (captures env arms.reads) (used.length+fs.length) used.length ms bits ++ tail⟩
        ⟨z,⟨linear,y⟩::(pre ++ ys),tail⟩

variable {s : Nat → Prop} {k : String} {arms : Methods} {h u w : World}
  {r mid spent out caps parts : Rho} {i j : Nat} {ms : List Mode} {bits : List Bool}
  {fs : Stack} {v y : Value}

theorem dense_size (r : Rho) : (sites (dense r)).length = (r.filterMap id).length := by
  induction r with
  | nil => rfl
  | cons x r ih =>
    rw [dense_cons]
    cases x <;> simp [sites_shift,ih]

theorem simSelect {t} (get : h[i]? = some (.node k j ms fs))
    (tag : arms.atTag j = some (ms,bits,t)) (safe : SlotsOK s fs) (ex : Expand ms fs parts)
    (method : RunsTree s h caps t u r v) (feedIH : Feeding s k arms u r v parts bits w spent y)
    (clear : Clear spent) : Choose s k arms h caps (.ptr i) w y := by
  intro p env table branches denseEq a xs tail rel valid ok
  subst env
  obtain ⟨_,addr,shape⟩ := rel.find get
  cases shape
  obtain ⟨idx,before,entry,win,code⟩ := branches.2 _ _ _ _ tag
  let arm : Arm := ⟨ms,bits,t.lower⟩
  let ops := feed k table (captures (dense caps) arms.reads) arm
  let clean := cleanup (arity arm + (sites (dense caps)).length)
  let b := t.lower.code (shift (arity arm) (dense caps)) before
  have le : fs.length = arity arm := ex.sizes.2.1
  have seg := dense_segment caps
  have l := (seg.suffix xs).shiftedBy fs
  rw [le] at l
  have st := safe.append (valid.append ok)
  obtain ⟨a',ys,d,l',f,q,path⟩ := method p _ before win a _ (ops ++ (clean ++ tail)) rel l st
  rw [← le] at f l'
  obtain ⟨zs,rfl,fix,lay⟩ := f.strip l'
  obtain ⟨z,pre,us,record,len,drop,per,layout,fixed,rest,path'⟩ :=
    feedIH p _ _ branches ms fs ex a' [] zs (clean ++ tail) d
      (by simp [Clean]) (by simp [SlotsOK]) safe lay q.right
  obtain ⟨post,rfl,sz,free⟩ := seg.done layout (fix.trans fixed) clear
  have all := per.append rest
  have done := drop.path (a := z) (bs := p.blocks) (v := y)
    (tail := cleanup post.length ++ tail) all
  have last := free.path (a := z) (bs := p.blocks) (v := y) (tail := tail) rest
  have eq : clean = cleanup pre.length ++ cleanup post.length := by
    simp [clean,cleanup,len,sz,dense_size,le]
  refine ⟨z,record,?_⟩
  have step := Rule.openBox (bs := p.blocks) (xs := caps.filterMap id ++ xs) (ops := tail)
    addr (.node (arms := table) (by rw [Object.slots,le]; exact entry) code)
  refine .cons step st ?_
  rw [List.append_assoc _ (cleanup _) tail,List.append_assoc _ (feed _ _ _ _) _]
  apply path.trans
  have fed : Path s p.blocks ⟨a',⟨linear,v⟩::(fs ++ zs),ops ++ (clean ++ tail)⟩
      ⟨z,⟨linear,y⟩::(pre ++ (post ++ xs)),clean ++ tail⟩ := by
    simp only [List.length_nil,Nat.zero_add,List.nil_append,le] at path'
    exact path'
  apply fed.trans
  rw [eq,List.append_assoc]
  exact done.trans last

theorem simDispatch {x} (q : Gather arms.reads r caps mid)
    (sub : RunsTree s h mid x u out v) (pick : Choose s k arms u caps v w y) :
    RunsTree s h r (.dispatch k x arms) w out y := by
  intro p g bs win a xs tail rel lay ok
  let cs := captures g arms.reads
  let table := jumpTable bs.length arms
  let start := armBlocks k arms g bs
  let b := x.lower.code (shift cs.length g) start
  simp only [Tree.lower,Frag.dispatch,Methods.use] at win ⊢
  change Window p bs b.2 at win
  have branches := installedBranches (k := k) (arms := arms) (g := g)
    (win.first (x.extendsCode (shift cs.length g) start))
  have le : bs.length ≤ start.length := Nat.le_trans (by simp [reserved])
    (reserved_le bs arms g k)
  obtain ⟨env,modes⟩ := q.compacted lay
  have len : (caps.filterMap id).length = cs.length := by simpa [cs] using congrArg List.length modes.symm
  obtain ⟨ys,l,f,t,c,path⟩ := q.path lay ok a p.blocks [] (by simp [SlotsOK])
    (b.1 ++ .elim k table::tail)
  have sl := l.shiftedBy (caps.filterMap id)
  rw [len] at sl
  obtain ⟨a',zs,d,l',fix,valid,path'⟩ := sub p _ start (win.later le)
    a _ (.elim k table::tail) rel sl (c.append t)
  rw [← len] at fix l'
  obtain ⟨us,rfl,j,e⟩ := fix.strip l'
  obtain ⟨z,wrel,last⟩ := pick p _ _ branches env.symm a' us tail d c valid.right
  refine ⟨z,us,wrel,e,f.trans j,valid.right,?_⟩
  change Path _ _ ⟨_,_,(gather cs 0 ++ b.1 ++ [.elim k table]) ++ tail⟩ _
  simp only [List.append_assoc,List.singleton_append]
  exact path.trans (path'.trans last)

end Yuta.Memory
