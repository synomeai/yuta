import research.B54.World
import research.K76Interaction

namespace B55
open B54.World
open Research.K76 (Interface Comp bind)

-- Boolean replies to one operation. No access to a future reply.
def port : Interface Unit where
  Cmd _ := Unit
  Reply _ := Bool
  next _ _ := ()

abbrev Strategy := Comp port (fun _ => Unit) ()
def strategy : Job → Strategy
  | .done => .ret ()
  | .ask l r => .ask () (fun (b : Bool) => if b then strategy l else strategy r)

def seqJ : Job → Job → Job
  | .done,k => k
  | .ask l r,k => .ask (seqJ l k) (seqJ r k)

theorem strategy_bind (j k : Job) :
    strategy (seqJ j k) = bind (strategy j) (fun _ _ => strategy k) := by
  induction j with
  | done => rfl
  | ask l r hl hr =>
    change Comp.ask (J := port) (V := fun _ => Unit) (i := ()) () (fun (b : Bool) => if b then strategy (seqJ l k) else strategy (seqJ r k)) = Comp.ask () (fun (b : Bool) => bind (if b then strategy l else strategy r) (fun _ _ => strategy k))
    congr 1
    funext b
    cases b <;> simp [hl,hr]

theorem assoc (a b c : Job) :
    seqJ (seqJ a b) c = seqJ a (seqJ b c) := by
  induction a <;> simp_all [seqJ]

-- One free variable at all termination sites. The job is pure data.
open B53 (Term)
open B53.Logic
def hole : Job → Term 1
  | .done => .var 0
  | .ask l r => .node K ⟨1,by decide⟩ fun i => if i.val = 0 then hole l else hole r

theorem plug (j k : Job) : B53.inst (hole j) (source k) = source (seqJ j k) := by
  unfold B53.inst
  induction j with
  | done => rfl
  | ask l r hl hr =>
    rw [hole,B53.sub,seqJ,source]
    congr 1
    funext i
    split <;> assumption

def context : G 1 := fun _ => .ref K
theorem openTyped (j : Job) : Has context (hole j) (.ref K) := by
  induction j with
  | done => exact .var 0
  | ask l r hl hr =>
    rw [hole]
    apply Has.node
    intro i
    have f : (YutaRun.Direct.row K.decl ⟨1,by decide⟩).get i = .child := by revert i; decide
    rw [f]; split <;> assumption

theorem provided (j : Job) : Has B54.World.env.ty (source j) (.ref K) := by
  induction j with
  | done => apply Has.node; intro i; exact Fin.elim0 i
  | ask l r hl hr =>
    rw [source]
    apply Has.node
    intro i
    have f : (YutaRun.Direct.row K.decl ⟨1,by decide⟩).get i = .child := by revert i; decide
    rw [f]; split <;> assumption

theorem filled (j k : Job) :
    Has B54.World.env.ty (B53.inst (hole j) (source k)) (.ref K) := by
  apply (openTyped j).substitute (σ := B53.single (source k))
  intro i
  cases i using Fin.cases
  · exact provided k
  · next i => exact Fin.elim0 i

-- The second run must inherit the unused suffix and the updated state.
def resume (a : Report) (rs : List Bool) (k : Job) : Report :=
  if a.complete then
    let b := spec k (rs.drop a.log.length) a.cell a.ticket
    {b with log := a.log ++ b.log}
  else a

theorem preserve (b : Bool) (a : Report) (rs : List Bool) (k : Job) :
    resume (record b a) (b::rs) k = record b (resume a rs k) := by
  cases a with | mk c s g log => cases c <;> simp [resume,record]

theorem run_bind (j k : Job) (rs : List Bool) (s g : Nat) :
    spec (seqJ j k) rs s g = resume (spec j rs s g) rs k := by
  induction j generalizing rs s g with
  | done => simp [seqJ,spec,resume]
  | ask l r hl hr =>
    cases rs with
    | nil => rfl
    | cons b bs => cases b <;> simp only [seqJ,spec,hl,hr,preserve]

-- Full operational bridge for this family, including missing replies.
theorem construct_run (j k : Job) :
    ∃ c n, B54.compile table (B53.inst (hole j) (source k)) = .ok c ∧
      ∀ fuel ≥ n, ∀ rs s g,
        (YutaRun.eval fuel [] c).bind (fun v => drive v rs s g) =
          .ok (resume (spec j rs s g) rs k) := by
  rw [plug]
  simpa only [run_bind] using execute (seqJ j k)

def once : Job := .ask .done .done
example : spec (seqJ once once) [true,false] 0 0 = ⟨true,1,2,[true,false]⟩ := rfl
example : spec (seqJ once once) [true] 0 0 = ⟨false,1,1,[true]⟩ := rfl
example : spec (seqJ once once) [] 0 0 = ⟨false,0,0,[]⟩ := rfl

-- A comeback after failure would add work that never took place.
example : spec (seqJ once .done) [] 0 0 ≠ spec .done [] 0 0 := by decide
-- Feeding the entire original reply stream to both jobs loses causality.
example : (spec (seqJ once once) [true,false] 0 0).cell ≠
    (spec once [true,false] 1 1).cell := by decide

end B55

namespace B55
open B54.World
-- At exhaustion the interaction is suspended with the observed prefix.
def interact : Strategy → List Bool → Nat → Nat → Report
  | .ret _,_,s,g => ⟨true,s,g,[]⟩
  | .ask ..,[],s,g => ⟨false,s,g,[]⟩
  | .ask _ k,x::rs,s,g => record x (interact (k x) rs (if x then s+1 else s) (g+1))
termination_by _ rs _ _ => rs.length

theorem causal (j : Job) (rs : List Bool) (s g : Nat) :
    interact (strategy j) rs s g = spec j rs s g := by
  induction j generalizing rs s g with
  | done => rw [strategy,interact]; rfl
  | ask l r hl hr =>
    rw [strategy]
    cases rs with
    | nil => rw [interact.eq_def]; rfl
    | cons b rs => cases b <;> rw [interact.eq_def] <;> simp [spec,hl,hr]

end B55
