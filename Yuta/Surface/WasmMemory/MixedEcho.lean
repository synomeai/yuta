import Yuta.Surface.WasmMemory.MixedEval
namespace Surface.Wasm.Memory.Path.LinearIR.Rows.Multi.Mixed
open Borrow
variable {D : Schema} {h t : Heap} {ns bs : Bank} {ks : List IR.Kind} {vs : List Value}
  {i j n : Nat} {s : State} {Γ : List Fact} {args : List Operand} {f : IR.Sig}
  {out : Workers.Outcome}
variable {m : Image} {pt : Workers.Point} {l : List Task} {ds : List Nat} {Δ : List Fact}

-- Follow an unchanged shared parameter through back edges.
def echo (r : Nat) : Nat → List Task → Bool
  | n+1,.ins (.set d _)::l => r != d && echo r n l
  | n+1,[.last (.switch _ cs)] => cs.all fun b => echo r n (tasks b)
  | _+1,[.last (.again xs)] => match xs[r]? with
    | some (.var d) => d == r
    | _ => false
  | _+1,[.last (.give xs)] => match xs[(1 : Nat)]? with
    | some (.var d) => d == r
    | _ => false
  | _,_ => false

variable {w : Workers} {p : UnpackTable} {r : Nat} {v : Value}

def Tracks (i r : Nat) (v : Value) : Workers.Point → Prop
  | .enter j _ xs => i = j ∧ xs[r]? = some v
  | .run j z k => i = j ∧ eval z (.var r) = v ∧ ∃ n, echo r n k = true

theorem echoed (lt : r < (w.body i).params)
    (ok : echo r n (tasks ((w.body i).code,(w.body i).last)) = true)
    (ev : Workers.Eval w p pt out) (pre : Tracks i r v pt) :
    ∀ t ys, out = .ok (t,ys) → ys[1]? = some v := by
  induction ev with
  | enter body ih =>
    obtain ⟨rfl,hit⟩ := pre
    exact ih ⟨rfl,Borrow.assigned (i := r) List.nodup_range
      (by rw [List.getElem?_eq_getElem (by simpa [Workers.params] using lt)]; simp [Workers.params]) hit,n,ok⟩
  | step one _ ih =>
    obtain ⟨rfl,eq,fuel,test⟩ := pre
    cases fuel with
    | zero => cases one <;> simp [echo] at test
    | succ fuel =>
      cases one <;> simp only [echo,Bool.and_eq_true,bne_iff_ne] at test <;> try contradiction
      case set => exact ih ⟨rfl,(Workers.set_off (by assumption) test.1).trans eq,fuel,test.2⟩
      case endCase =>
        refine ih ⟨rfl,?_,fuel,List.all_eq_true.mp test _ (List.mem_of_getElem? (by assumption))⟩
        unfold arm; split <;> exact eq
  | again last _ ih =>
    obtain ⟨rfl,eq,fuel,test⟩ := pre
    cases last
    cases fuel <;> simp only [echo] at test <;> try contradiction
    split at test <;> try contradiction
    next d hit =>
      have e := beq_iff_eq.mp test
      subst d
      exact ih ⟨rfl,by simp [hit,eq]⟩
  | give last =>
    obtain ⟨_,eq,fuel,test⟩ := pre
    cases last
    rintro _ _ h
    cases h
    cases fuel <;> simp only [echo] at test <;> try contradiction
    split at test <;> try contradiction
    next d hit => simp [hit,beq_iff_eq.mp test,eq]
  | tail last direct =>
    obtain ⟨_,_,fuel,test⟩ := pre
    cases last <;> cases fuel <;> contradiction
  | call =>
    obtain ⟨_,_,fuel,test⟩ := pre
    cases fuel <;> contradiction
  | stop | propagate | fuel => intros; contradiction

end Surface.Wasm.Memory.Path.LinearIR.Rows.Multi.Mixed
