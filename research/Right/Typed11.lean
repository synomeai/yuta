import Yuta.Surface.Reread

namespace Right.Typed11
open Surface Surface.Reread Yuta.Term

theorem pushed {d d' : Kernel} {k b t}
    (h : d.push (.const k b (some t)) = some d') : HasType d t b.ty := by
  let i : Yuta.Admission.Item := ⟨b.mode,d.entry b.ty,some (d.entry t)⟩
  have ok : (d.module.push d.log.tabled.table.2.ready i).isSome = true := by
    cases e : d.module.push d.log.tabled.table.2.ready i with
    | some => rfl
    | none =>
      simp [Kernel.push,Kernel.extend,i,guard,Option.bind] at h e
      split at h <;> simp_all
  have j := (Yuta.Admission.push_iff ..).mp ok
  rw [← d.module.eq] at j
  exact (j.body (d.entry t) rfl).1

theorem preserved {d : Kernel} {t a u} (j : HasType d t a)
    (p : Yuta.Metatheory.Star (d.module.scope.at_ (d.entry t)) u) :
    _root_.Yuta.Typing.Types d.fams.sig d.module.scope.ctx u (d.module.scope.at_ (d.entry a)) :=
  _root_.Yuta.Typing.multiType d.log.tabled.table.1.tidy j p

def TypedEntry (w : World) (entry : String × Expr) : Prop :=
  ∃ g ∈ w.env.globals, g.name = entry.1 ∧ HasType w.env.kernel entry.2 g.binding.ty

def TypedEntries (w : World) (xs : List (String × Expr)) := ∀ e ∈ xs, TypedEntry w e
def AllTyped (w : World) := TypedEntries w (running w)

def checkAll (w : World) : Option (Shown (AllTyped w)) :=
  every (P := TypedEntry w) (running w) fun (k,t) _ => do
    match found : w.env.globals.find? (·.name == k) with
    | none => none
    | some g =>
      let j := checkEntry w.env.kernel t g.binding.ty
      let ⟨valid⟩ ← sure (j.val = true)
      have name := List.find?_some found
      some ⟨g,List.mem_of_find?_eq_some found,eq_of_beq name,j.property valid⟩

theorem certified {w : World} (h : (checkAll w).isSome = true) : AllTyped w :=
  ((checkAll w).get h).proof

#print axioms pushed
#print axioms preserved
#print axioms certified
end Right.Typed11
