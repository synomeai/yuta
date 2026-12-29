import Yuta.Kernel.Memory.Gather
namespace Yuta.Memory
open Frag Model
open YutaUsage (Mode)

def Window (p : Program) (start stop : Blocks) :=
  ∀ j, start.length ≤ j → j < stop.length → p.blocks[j]? = stop[j]?

variable {p : Program} {a : History} {s : Nat → Prop} {h u w : World}
  {r mid out : Rho} {g : Env} {bs cs ds : Blocks} {t : Tree} {ts : Trees}
  {vs : List Value} {v : Value} {xs : Stack}

theorem Window.first (win : Window p bs ds) (pre : cs <+: ds) : Window p bs cs := by
  intro i le lt
  rw [win i le (Nat.lt_of_lt_of_le lt pre.length_le)]
  obtain ⟨tail,rfl⟩ := pre
  exact List.getElem?_append_left lt

theorem Window.later (win : Window p bs ds) (le : bs.length ≤ cs.length) : Window p cs ds :=
  fun i l => win i (Nat.le_trans le l)

theorem Tree.use (t : Tree) : t.lower.uses = t.reads := by
  induction t using Tree.rec
    (motive_2 := fun xs => (fun i => xs.lower.any (·.uses i)) = xs.reads)
    (motive_3 := fun arms => (fun i => arms.lower.any (fun a => a.method.uses i)) = arms.reads)
  all_goals
    intros
    funext i
    simp only [Tree.lower,Trees.lower,Methods.lower,Tree.reads,Trees.reads,Methods.reads,
      Frag.var,Frag.imm,Frag.fn,Frag.call,Frag.make,Frag.split,Frag.dispatch,List.any_cons,List.any_nil]
    all_goals simp_all only [funext_iff]

theorem Methods.use (arms : Methods) :
    (fun i => arms.lower.any (fun a => a.method.uses i)) = arms.reads := by
  induction arms using Methods.rec (motive_1 := fun _ => True) (motive_2 := fun _ => True)
  all_goals intros; first | trivial | rfl | simp_all only [funext_iff,Methods.lower,Methods.reads,List.any_cons,Tree.use]

theorem Trees.prefixCode (ts : Trees) (g : Env) (bs : Blocks) :
    bs <+: (args ts.lower g bs).2 := by
  induction ts using Trees.rec (motive_1 := fun _ => True) (motive_3 := fun _ => True)
  all_goals first | trivial | exact List.prefix_refl _ |
    (rename_i x xs _ ih; rw [Trees.lower,args]; exact ih.trans (x.extendsCode _ _))

theorem Corresponds.find {i : Nat} {o} (q : Corresponds s p h a) (e : h[i]? = some o) :
    ∃ k, a[i]? = some (k,o.slots) ∧ Shape p o k := by
  have lt := (List.getElem?_eq_some_iff.mp e).choose
  rw [← q.size] at lt
  obtain ⟨k,fs,z⟩ : ∃ k fs, a[i]? = some (k,fs) :=
    ⟨a[i].1,a[i].2,List.getElem?_eq_getElem lt⟩
  obtain ⟨_,atO,shape,rfl,_⟩ := q.records _ _ _ z
  cases e.symm.trans atO
  exact ⟨k,z,shape⟩

def Sim (s : Nat → Prop) (h : World) (r : Rho) (emit : Env → Emit)
    (w : World) (out : Rho) (vs : List Value) :=
  ∀ (p : Program) (g : Env) (bs : Blocks), Window p bs (emit g bs).2 →
    ∀ a xs tail, Corresponds s p h a → Layout g r xs → SlotsOK s xs →
    ∃ z ys, Corresponds s p w z ∧ Layout g out ys ∧ Fixed g xs ys ∧ SlotsOK s ys ∧
      Path s p.blocks ⟨a,xs,(emit g bs).1 ++ tail⟩ ⟨z,temps vs ++ ys,tail⟩

abbrev RunsTree (s : Nat → Prop) (h : World) (r : Rho) (t : Tree)
    (w : World) (out : Rho) (v : Value) := Sim s h r t.lower.code w out [v]

def RunsArgs (s : Nat → Prop) (h : World) (r : Rho) (ts : Trees)
    (w : World) (out : Rho) (vs : List Value) :=
  vs.length = ts.lower.length ∧ Sim s h r (args ts.lower) w out vs

def Invoke (s : Nat → Prop) (h : World) (f : Value) (vs : List Value) (w : World) (v : Value) :=
  ∀ (p : Program) a xs tail, Corresponds s p h a → SlotsOK s xs →
    ∃ z, Corresponds s p w z ∧ Path s p.blocks ⟨a,⟨linear,f⟩::(temps vs ++ xs),.app::tail⟩
      ⟨z,⟨linear,v⟩::xs,tail⟩

theorem simVar {i x y} (e : r[i]? = some (some x)) (fetch : Fetch x v y) :
    RunsTree s h r (.var i) h (r.set i (some y)) v := by
  intro p g bs win a xs tail rel lay ok
  obtain ⟨m,j,hit,get,_,l,f⟩ := lay.write e fetch
  have z : loc g i = j := by simp [loc,hit]
  refine ⟨a,_,rel,l,f,ok.write get fetch,?_⟩
  change Path _ _ ⟨_,_,.load (loc g i)::tail⟩ _
  rw [z]
  exact .cons (loadRule get fetch) ((ok.write get fetch).temp v) .nil

theorem RunsArgs.cons (right : RunsArgs s h r ts u mid vs) (left : RunsTree s u mid t w out v) :
    RunsArgs s h r (.cons t ts) w out (v::vs) := by
  refine ⟨by simp [Trees.lower,right.1],?_⟩
  intro p g bs win a xs tail rel lay ok
  let b := args ts.lower g bs
  have len : (temps vs).length = ts.lower.length := by simp [temps,right.1]
  rw [Trees.lower,args] at win ⊢
  let c := t.lower.code (shift ts.lower.length g) b.2
  change Window p bs c.2 at win
  obtain ⟨a',ys,q,l,f,k,path⟩ := right.2 p g bs (win.first (t.extendsCode _ _))
    a xs (c.1 ++ tail) rel lay ok
  have sl := l.shiftedBy (temps vs)
  rw [len] at sl
  obtain ⟨z,zs,d,e,j,m,n⟩ := left p _ b.2 (win.later (ts.prefixCode g bs).length_le)
    a' _ tail q sl (k.temps vs)
  rw [← len] at j e
  obtain ⟨us,rfl,fix,layout⟩ := j.strip e
  refine ⟨z,us,d,layout,f.trans fix,m.right,?_⟩
  change Path _ _ ⟨_,_,(b.1 ++ c.1) ++ tail⟩ _
  rw [List.append_assoc]
  exact path.trans n

end Yuta.Memory
