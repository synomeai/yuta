import Yuta.Surface.Reread

namespace Right.Typed11
open Surface Surface.Reread UK2

def HasType (d : Kernel) (t a : Expr) : Prop :=
  _root_.Param.Types d.fams.sig d.module.scope.ctx (d.module.scope.at_ (d.entry t))
    (d.module.scope.at_ (d.entry a))

structure Checked (P : Prop) : Type where
  proof : P

def checkEntry (d : Kernel) (t a : Expr) : Option (Checked (HasType d t a)) :=
  let ok := d.log.tabled.table.2.ready
  let n := d.module.known
  match (OneContext.walk ok n (d.entry a)).sorted ok n.formed, OneContext.walk ok n (d.entry t) with
  | .yes A _ l j,.yes g => match _root_.Param.against ok n.formed (a := A.out) ⟨l,j⟩ g.ans with
    | .isTrue h => some ⟨by unfold HasType; rw [← g.eq, ← A.eq]; exact h⟩
    | .isFalse _ => none
  | _,_ => none


theorem pushed {d d' : Kernel} {k b t}
    (h : d.push (.const k b (some t)) = some d') : HasType d t b.ty := by
  let i : OneContext.Item := ⟨b.mode,d.entry b.ty,some (d.entry t)⟩
  have ok : (d.module.push d.log.tabled.table.2.ready i).isSome = true := by
    cases e : d.module.push d.log.tabled.table.2.ready i with
    | some => rfl
    | none =>
      simp [Kernel.push,Kernel.pushUsing,Kernel.extend,i,guard,Option.bind] at h e
      split at h <;> simp_all
  have j := (OneContext.push_iff ..).mp ok
  rw [← d.module.eq] at j
  exact (j.body (d.entry t) rfl).1

theorem preserved {d : Kernel} {t a u} (j : HasType d t a)
    (p : UK3.Star (d.module.scope.at_ (d.entry t)) u) :
    _root_.Param.Types d.fams.sig d.module.scope.ctx u (d.module.scope.at_ (d.entry a)) :=
  _root_.Param.multiType d.log.tabled.table.1.tidy j p

def AllTyped (w : World) : Prop :=
  ∀ entry ∈ running w, ∃ g ∈ w.env.globals, g.name = entry.1 ∧
    HasType w.env.kernel entry.2 g.binding.ty

def checkAll (w : World) : Option (Checked (AllTyped w)) :=
  let rec loop (xs : List (String × Expr)) : Option (Checked
      (∀ e ∈ xs, ∃ g ∈ w.env.globals, g.name = e.1 ∧ HasType w.env.kernel e.2 g.binding.ty)) :=
    match xs with
    | [] => some ⟨by simp⟩
    | x::xs => do
      match hfind : w.env.globals.find? (·.name == x.1) with
      | none => none
      | some g => do
        if h : g.name = x.1 then
          let j ← checkEntry w.env.kernel x.2 g.binding.ty
          let tail ← loop xs
          return ⟨by
            intro e mem
            rcases List.mem_cons.mp mem with rfl|m
            · exact ⟨g,List.mem_of_find?_eq_some hfind,h,j.proof⟩
            · exact tail.proof _ m⟩
        else none
  loop (running w)

theorem certified {w : World} (h : (checkAll w).isSome = true) : AllTyped w :=
  ((checkAll w).get h).proof

#print axioms pushed
#print axioms preserved
#print axioms certified
end Right.Typed11
