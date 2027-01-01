import Yuta.Ownership_Memory_Tree

namespace Yuta.Memory
open Frag

def Extends (x : Frag) := ∀ g bs, bs <+: (x.code g bs).2

theorem install_prefix {arms : List Arm} (ok : ∀ a ∈ arms, Extends a.method)
    (k base table env cs use) (before bs : Blocks)
    (le : before.length ≤ base) (sub : before <+: bs) :
    before <+: (install k base table env cs use arms.zipIdx bs).2 := by
  suffices ∀ (xs : List (Arm × Nat)), (∀ x ∈ xs, Extends x.1.method) →
      ∀ st, before <+: st → before <+: (install k base table env cs use xs st).2 by
    apply this _ _ bs sub
    intro x m
    exact ok _ (by simpa using List.mem_map_of_mem (f := Prod.fst) m)
  intro xs
  induction xs with
  | nil => exact fun _ _ q => q
  | cons x xs ih =>
    obtain ⟨a,i⟩ := x
    intro good st q
    have z := q.trans (good (a,i) (.head _) (shift (arity a) env) st)
    have keep : ∀ block, before <+: ((a.method.code (shift (arity a) env) st).2.set (base+i) block) := by
      intro block
      obtain ⟨tail,eq⟩ := z
      rw [← eq,List.set_append_right _ _ (by omega : before.length ≤ base+i)]
      exact ⟨_,rfl⟩
    rw [install]
    exact ih (fun x m => good x (.tail _ m)) _ (keep _)

theorem Tree.extendsCode (r : Tree) : Extends r.lower := by
  induction r using Tree.rec
    (motive_2 := fun xs => ∀ g bs, bs <+: (args xs.lower g bs).2)
    (motive_3 := fun arms => ∀ a ∈ arms.lower, Extends a.method) with
  | var | imm => exact fun _ _ => List.prefix_refl _
  | fn _ m _ _ t ih =>
    intro g bs
    exact (ih (extend [m] (compact g (fun i => t.lower.uses (i+1)))) bs).trans
      (List.prefix_append _ _)
  | call f xs l r =>
    intro g bs
    exact (r g bs).trans (l (shift xs.lower.length g) _)
  | pair _ _ _ ih | node _ _ _ _ ih => exact ih
  | split b c _ _ l r =>
    intro g bs
    exact (l g bs).trans (r (extend [b,c] g) _)
  | dispatch k x arms l r =>
    intro g bs
    let use := fun i => arms.lower.any (fun a => a.method.uses i)
    let cs := captures g use
    let table := arms.lower.zipIdx.map fun (a,i) => (bs.length+i,arity a)
    exact (install_prefix r k bs.length table (compact g use) cs use bs
      (bs ++ List.replicate arms.lower.length []) (Nat.le_refl _) (List.prefix_append _ _)).trans
      (l (shift cs.length g) _)
  | nil => exact List.prefix_refl _
  | _ =>
    first
    | simp [Methods.lower] at *; done
    | rename_i x xs l r g bs
      rw [Trees.lower,args]
      exact (r g bs).trans (l (shift xs.lower.length g) _)
    | rename_i l r
      intro a h
      simp only [Methods.lower,List.mem_cons] at h
      rcases h with rfl | h
      · exact l
      · exact r a h


end Yuta.Memory
