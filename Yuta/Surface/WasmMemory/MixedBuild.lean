import Yuta.Surface.WasmMemory.MixedSpine
namespace Surface.Wasm.Memory.Path.LinearIR.Rows.Multi.Mixed
open Borrow
variable {D : Schema} {h t : Heap} {ns bs : Bank} {ks : List IR.Kind} {vs : List Value}
  {i j n : Nat} {s : State} {Γ : List Fact} {args : List Operand} {f : IR.Sig}
  {out : Workers.Outcome}
variable {m : Image} {pt : Workers.Point} {l : List Task} {ds : List Nat} {Δ : List Fact}

variable {w : Workers} {p : UnpackTable} {env : Nat → Env} {ss : Bank}

inductive Builds (i : Nat) : List Task → Prop where
  | skip {d e k} (rest : Builds i k) : Builds i (.ins (.set d e)::k)
  | branch {op cs} (arms : ∀ (j : Nat) b, cs[j]? = some b → Builds i (tasks b)) :
      Builds i [.last (.switch op cs)]
  | nil : Builds i [.last (.give [.const 0])]
  | cons {d args v name} : Builds i [.ins (.call [d] i args),
      .ins (.set v (.make [.const 1,.const 0,.var d] name)),.last (.give [.var v])]

def Makes (out : Workers.Outcome) :=
  ∀ h ys, out = .ok (h,ys) → ∃ v, ys = [v] ∧ Built h v.1

theorem wrap {d v name}
    (ev : Workers.Eval w p (.run i s
      [.ins (.set v (.make [.const 1,.const 0,.var d] name)),.last (.give [.var v])]) out)
    (good : Good s.heap) (prev : Built s.heap (s.val d)) : Makes out := by
  intro h ys e
  subst out
  cases ev with
  | step one rest =>
    cases one with
    | set ok =>
      simp only [setExp,build,next] at ok
      split at ok <;> try contradiction
      next u q made =>
        cases ok
        cases rest with
        | step one => cases one
        | give last =>
          cases last
          refine ⟨_,rfl,?_⟩
          simp [eval,Path.bind,put]
          exact push good prev made
        | again last | tail last => cases last

def Produces (w : Workers) (p : UnpackTable) (i : Nat) (ss : Bank) : Workers.Point → Prop
  | .enter j h vs => i = j ∧ ∃ sig ns spent extra, w.Input j h vs sig ns spent extra ∧ ss ⊆ ns
  | .run j s k => i = j ∧ Builds i k ∧ ∃ sig a ns extra, w.Inside p j s k sig a ns extra ∧ ss ⊆ ns

theorem built (table : w.CheckedFor env) (valid : p.Valid w.abi)
    (code : Builds i (tasks ((w.body i).code,(w.body i).last)))
    (pub : ∀ x ∈ ss, x.privateCell = false) (ev : Workers.Eval w p pt out)
    (reads : Workers.SharedArgs env ss ev) (pre : Produces w p i ss pt) : Makes out := by
  induction ev with
  | enter body ih =>
    obtain ⟨rfl,sig,ns,spent,extra,input,inc⟩ := pre
    obtain ⟨a,bs,rest,inv,sub,_⟩ := table.prepare (p := p) pub reads.1 input inc
    exact ih reads.2 ⟨rfl,code,_,_,_,_,inv,sub⟩
  | step one rest ih =>
    obtain ⟨rfl,rule,sig,a,ns,extra,inv,inc⟩ := pre
    obtain ⟨b,bs,flow,next⟩ := Workers.Inside.step table valid inv one
    refine ih reads ⟨rfl,?_,_,_,_,_,next,flow.shared inc pub⟩
    cases one with
    | set => cases rule with | skip tail => exact tail
    | endCase hit => cases rule with | branch arms => exact arms _ _ hit
    | direct ok => simp [call,Workers.localContext,UnpackTable.direct] at ok
    | _ => cases rule
  | give last =>
    obtain ⟨_,rule,_,_,_,_,_,_⟩ := pre
    cases last
    cases rule
    rintro _ _ e
    cases e
    exact ⟨_,rfl,[],by constructor <;> simp,.nil,by change 0 < modulus; decide⟩
  | again last | tail last =>
    obtain ⟨_,rule,_⟩ := pre
    cases last <;> cases rule
  | call child rest ih _ =>
    obtain ⟨rfl,rule,sig,a,ns,extra,inv,inc⟩ := pre
    cases rule with
    | cons =>
      obtain ⟨constants,words,_,_,program,res⟩ := inv.assigned
      obtain ⟨callee,xs,b,hit,_,tuple,linear,_⟩ := site (extra := extra) program rfl
        constants words res inv.safe.1 (front inv.backed)
      have input : w.Input _ _ _ callee ns xs extra :=
        ⟨hit,inv.safe.1,inv.sizes,constants,inv.backed,tuple,linear⟩
      obtain ⟨v,eq,prev⟩ := ih reads.1 ⟨rfl,_,_,_,_,input,inc⟩ _ _ rfl
      subst_vars
      obtain ⟨_,_,flow,_⟩ := inv.nested inc (Workers.sound_shared table valid child pub reads.1)
      apply wrap rest
      · rw [resume_heap]; exact flow.good
      · simpa [resumeAt,assign,Path.bind,barrier] using prev
  | stop | propagate | fuel => intro _ _ eq; contradiction

end Surface.Wasm.Memory.Path.LinearIR.Rows.Multi.Mixed
