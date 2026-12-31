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

def TypedEntries (w : World) (xs : List (String × Expr)) : Prop :=
  ∀ entry ∈ xs, ∃ g ∈ w.env.globals, g.name = entry.1 ∧
    HasType w.env.kernel entry.2 g.binding.ty

theorem TypedEntries.cons {w xs k t g} (tail : TypedEntries w xs)
    (mem : g ∈ w.env.globals) (name : g.name = k) (typed : HasType w.env.kernel t g.binding.ty) :
    TypedEntries w ((k,t)::xs) := by
  intro e h
  rcases List.mem_cons.mp h with rfl|m
  · exact ⟨g,mem,name,typed⟩
  · exact tail e m

def AllTyped (w : World) := TypedEntries w (running w)

def checkAll (w : World) : Option (Shown (AllTyped w)) :=
  let rec loop (xs : List (String × Expr)) : Option (Shown (TypedEntries w xs)) :=
    match xs with
    | [] => some ⟨by simp [TypedEntries]⟩
    | x::xs => do
      match hfind : w.env.globals.find? (·.name == x.1) with
      | none => none
      | some g => do
        let j := checkEntry w.env.kernel x.2 g.binding.ty
        if valid : j.val then do
          let tail ← loop xs
          have found := List.find?_some hfind
          return ⟨tail.proof.cons (List.mem_of_find?_eq_some hfind) (eq_of_beq found) (j.property valid)⟩
        else none
  loop (running w)

theorem certified {w : World} (h : (checkAll w).isSome = true) : AllTyped w :=
  ((checkAll w).get h).proof

#print axioms pushed
#print axioms preserved
#print axioms certified
end Right.Typed11
