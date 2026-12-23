import research.B55.Composition

namespace B55
open B54.World
open B53 (IR E)
open YutaRun.Direct.Elim (collect)

def tree : Job → B53.Value
  | .done => .node K ⟨0,by decide⟩ Fin.elim0
  | .ask l r => .node K ⟨1,by decide⟩ fun i => if i.val = 0 then tree l else tree r

def depth : Job → Nat
  | .done => 1
  | .ask l r => 1 + max (depth l) (depth r)

theorem step (j : YutaRun.Direct.Tag K.decl) (n : Nat)
    (f : B53.Pos K j → IR) (v : B53.Pos K j → B53.Value)
    (h : ∀ i, B53.run n [] (f i).forget = .ok (v i)) :
    B53.run (n+1) [] (IR.node K j f).forget = .ok (.node K j v) := by
  rw [IR.forget,B53.run,B53.Eval.run,allOK _ _ v h]
  rfl

theorem structured (j : Job) (n : Nat) (h : depth j ≤ n) :
    B53.run n [] (ir j).forget = .ok (tree j) := by
  induction j generalizing n with
  | done =>
    cases n with
    | zero => contradiction
    | succ n => exact step ⟨0,by decide⟩ n Fin.elim0 Fin.elim0 (fun i => Fin.elim0 i)
  | ask l r hl hr =>
    simp only [depth] at h
    cases n with
    | zero => omega
    | succ n =>
      rw [ir,tree]
      apply step
      intro i
      split
      · exact hl n (by omega)
      · exact hr n (by omega)

-- Observe a structured value without running the six-instruction decoder.
def observe (v : B53.Value) (rs : List Bool) (s g : Nat) : E Report := do
  let .node u j xs := v | throw "node"
  if u = K then
    if j.val = 0 then return ⟨true,s,g,[]⟩
    if a : (YutaRun.Direct.row u.decl j).length = 2 then
      match rs with
      | [] => return ⟨false,s,g,[]⟩
      | x::rest =>
        let child := if x then xs ⟨0,by omega⟩ else xs ⟨1,by omega⟩
        return record x (← observe child rest (if x then s+1 else s) (g+1))
    else throw "arity"
  else throw "foreign"

theorem seen (j : Job) (rs : List Bool) (s g : Nat) :
    observe (tree j) rs s g = .ok (spec j rs s g) := by
  induction j generalizing rs s g with
  | done => rw [tree,observe.eq_def]; simp [spec,pure,Except.pure]
  | ask l r hl hr =>
    have len : (YutaRun.Direct.row K.decl ⟨1,by decide⟩).length = 2 := rfl
    rw [tree,observe.eq_def]
    cases rs with
    | nil => simp [spec,pure,Except.pure,len]
    | cons b rs => cases b <;> simp [len,hl,hr,spec,bind,Except.bind,pure,Except.pure]

end B55

namespace B55
open B54.World
abbrev Behavior := List Bool → Nat → Nat → Report

-- Exact refinement for deterministic reports. A shared source witness ties
-- every stage to the original job. No equivalence test on arbitrary programs.
def Eventually (eval : Nat → List Bool → Nat → Nat → B53.E Report) (b : Behavior) :=
  ∃ n, ∀ k ≥ n, ∀ rs s g, eval k rs s g = .ok (b rs s g)

def high (t : B53.IR) (n : Nat) (rs : List Bool) (s g : Nat) :=
  (B53.run n [] t.forget).bind fun v => observe v rs s g
def low (c : YutaRun.Code) (n : Nat) (rs : List Bool) (s g : Nat) :=
  (YutaRun.eval n [] c).bind fun v => drive v rs s g

def projects (j : Job) (t : B53.IR) :=
  B53.infer table true env (source j) = .ok {info j with ir := t} ∧
    Eventually (high t) (spec j)

def lowers (j : Job) (t : B53.IR) (c : YutaRun.Code) :=
  B54.lower t = some c ∧ Eventually (low c) (spec j)

theorem projection (j : Job) : projects j (ir j) := by
  refine ⟨inference j,depth j,?_⟩
  intro n hn rs s g
  rw [high,structured j n hn]
  exact seen j rs s g

theorem compiler (j : Job) : lowers j (ir j) (code j) := by
  obtain ⟨n,h⟩ := (evaluated j).eventually
  refine ⟨lowered j,n,?_⟩
  intro k hk rs s g
  rw [low,h k hk]
  exact agreement j rs s g

-- Contracts are indexed by the same job, and the same intermediate value.
theorem compose {j : Job} {t : B53.IR} {c : YutaRun.Code}
    (a : projects j t) (b : lowers j t c) :
    B54.compile table (source j) = .ok c ∧
    ∃ n, ∀ k ≥ n, ∀ rs s g,
      high t k rs s g = low c k rs s g ∧ low c k rs s g = .ok (spec j rs s g) := by
  obtain ⟨ht,n,h⟩ := a
  obtain ⟨hc,m,f⟩ := b
  constructor
  · unfold B54.compile
    change (do
      let a ← B53.infer table true env (source j)
      let some out := B54.lower a.ir | throw "no runtime representation"
      return out) = _
    rw [ht]
    simp [bind,Except.bind,hc,pure,Except.pure]
  · refine ⟨max n m,fun k hk rs s g => ?_⟩
    rw [h k (by omega),f k (by omega)]
    exact ⟨rfl,rfl⟩

-- Completion under all finite response prefixes alone separates job trees.
theorem separate (a b : Job)
    (e : ∀ rs s g, (spec a rs s g).complete = (spec b rs s g).complete) : a = b := by
  induction a generalizing b with
  | done => cases b with
    | done => rfl
    | ask l r => have := e [] 0 0; contradiction
  | ask l r hl hr =>
    cases b with
    | done => have := e [] 0 0; contradiction
    | ask u v =>
      -- Completion is independent of initial cell and generation.
      have independent (j : Job) (rs : List Bool) (s g x y : Nat) :
          (spec j rs s g).complete = (spec j rs x y).complete := by
        induction j generalizing rs s g x y with
        | done => rfl
        | ask l r a b =>
          cases rs with
          | nil => rfl
          | cons z xs =>
            cases z
            · exact b xs s (g+1) x (y+1)
            · exact a xs (s+1) (g+1) (x+1) (y+1)
      congr 1
      · exact hl u fun rs s g => (independent l rs s g 1 1).trans
          ((e (true::rs) 0 0).trans (independent u rs 1 1 s g))
      · exact hr v fun rs s g => (independent r rs s g 0 1).trans
          ((e (false::rs) 0 0).trans (independent v rs 0 1 s g))

end B55
