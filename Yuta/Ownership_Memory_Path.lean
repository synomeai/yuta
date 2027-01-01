import Yuta.Ownership_Memory_Connect

/-! A stack derivation with permission to populate each reusable slot.
Only the final allocation history needs to be related to the world. -/
namespace Yuta.Memory
open Model

theorem runDone (n : Nat) (h : Heap) (v : Value) : run n (.done h v) = .done h v := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

inductive Path (share : Nat → Prop) (bs : Blocks) : Config → Config → Prop where
  | nil : Path share bs c c
  | cons : Rule bs c d → SlotsOK share d.stack → Path share bs d e → Path share bs c e

def Records (share : Nat → Prop) (p : Program) (w : World) (a : History) :=
  ∀ i k fs, a[i]? = some (k,fs) →
    ∃ o, w[i]? = some o ∧ Shape p o k ∧ fs = o.slots ∧ Grant share i o

variable {share : Nat → Prop} {bs : Blocks} {c d e : Config} {p : Program}
  {w : World} {a : History} {v : Value} {h : Heap} {ps : List Value}

theorem Path.trans (l : Path share bs c d) (r : Path share bs d e) : Path share bs c e := by
  induction l with
  | nil => exact r
  | cons z ok _ ih => exact .cons z ok (ih r)

theorem Path.trace (q : Path share bs c d) : Trace bs c d := by
  induction q with
  | nil => exact .nil
  | cons z _ _ ih => exact .cons z ih

theorem Path.grows (q : Path share bs c d) : c.history <+: d.history := by
  induction q with
  | nil => exact List.prefix_refl _
  | cons z _ _ ih =>
    apply List.IsPrefix.trans _ ih
    cases z <;> first | exact List.prefix_refl _ | exact ⟨_,rfl⟩

theorem Records.live (rec : Records share p w a) {a' r} (pre : a' <+: a)
    (ledger : Ledger a' h r) : Linked p w h ∧ Children share h := by
  have all : ∀ i b, cell h i = some b →
      ∃ o, w[i]? = some o ∧ Shape p o b.kind ∧ b.fields = o.slots ∧ Grant share i o := by
    obtain ⟨tail,rfl⟩ := pre
    intro i b live
    have z := (ledger.matchBox i b live).1
    apply rec
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp z).choose]
    exact z
  constructor
  · intro i b e
    obtain ⟨o,z,kind,fs,_⟩ := all i b e
    exact ⟨o,z,kind,fs⟩
  · intro i b e shared j mem
    obtain ⟨o,_,_,fs,g⟩ := all i b e
    rw [fs] at mem
    obtain ⟨x,xm,eq⟩ := List.mem_map.mp mem
    exact g x xm shared j eq

theorem Path.atStep (rec : Records share p w a) (n : Nat)
    (q : Path share p.blocks c ⟨a,[⟨linear,v⟩],[]⟩)
    (ok : SlotsOK share c.stack) (l : Ledger c.history h (ps ++ vals c.stack)) :
    let s := run n (.active (frame p.blocks c h ps))
    Linked p w (heapOf s) ∧ Permitted share s := by
  induction n generalizing c h ps with
  | zero =>
    obtain ⟨link,ch⟩ := rec.live q.grows l
    exact ⟨link,ok,ch⟩
  | succ n ih =>
    cases ps with
    | cons x xs =>
      cases x with
      | unit | moved => exact ih q ok (ps := xs) (h := h) (l.change (by simp))
      | ptr i =>
        obtain ⟨b,e⟩ := l.live (.head _)
        obtain ⟨t,last,f,g,_⟩ := l.remove e
        have z : step (.active (frame p.blocks c h (.ptr i::xs))) =
            .active (frame p.blocks c t ((if last then vals b.fields else []) ++ xs)) := by
          cases last <;> simp [frame,step,advance,advanceWith,f,read,getCell e,bind,Except.bind,
            pure,Except.pure,vals] <;> rfl
        simp only [run,z]
        exact ih q ok (by rw [List.append_assoc]; exact g)
    | nil =>
      cases q with
      | nil =>
        change Linked _ _ (heapOf (run n (.done h v))) ∧ Permitted _ (run n (.done h v))
        rw [runDone]
        exact ⟨(rec.live (List.prefix_refl _) l).1,trivial⟩
      | cons r valid rest =>
        obtain ⟨⟨bs,ops,st,t,qs⟩,eq,x,y,z,ledger⟩ := r.run l
        dsimp only at x y z ledger
        subst bs ops st
        simp only [run,eq]
        exact ih rest valid ledger

theorem Path.realizes (rec : Records share p w a)
    (q : Path share p.blocks ⟨[],[],p.entry⟩ ⟨a,[⟨linear,v⟩],[]⟩) :
    Realizes share p w v :=
  ⟨a,q.trace,fun n => q.atStep rec n (by simp [SlotsOK]) (ps := []) empty⟩

end Yuta.Memory
