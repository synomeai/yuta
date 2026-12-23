import research.B54.Differential
import research.B54.Binding

namespace B54.World
open YutaRun (Code Value)
open B53 (IR Term Key E)
open YutaRun.Meaning (Runs)

-- Each request asks to increment a cell. Only one continuation receives
-- control. The host, not either suspended branch, owns the current ticket.
inductive Job where
  | done
  | ask (yes no : Job)

def K : Key := ⟨1,⟨⟨false,[[],[.child,.child]]⟩,rfl⟩⟩
def source : Job → Term 0
  | .done => .node K ⟨0,by decide⟩ Fin.elim0
  | .ask l r => .node K ⟨1,by decide⟩ fun i => if i.val = 0 then source l else source r
def ir : Job → IR
  | .done => .node K ⟨0,by decide⟩ Fin.elim0
  | .ask l r => .node K ⟨1,by decide⟩ fun i => if i.val = 0 then ir l else ir r

def code : Job → Code
  | .done => .pair (selector 2 0) endFields
  | .ask l r => .pair (selector 2 1) (fields [code l,code r])

def stop : Value := .pair .absent .absent
def val : Job → Value
  | .done => .pair (.closure true (.lam true (.slot 1)) []) stop
  | .ask l r => .pair (.closure true (.lam true (.slot 0)) []) (.pair (val l) (.pair (val r) stop))

open B53 (Info infer)
open YutaRun.Direct (Tag row)
open YutaRun.Direct.Elim (collect)
def table := [B53.natK.decl,K.decl]
def info (j : Job) : Info 0 := ⟨.ref K,Fin.elim0,ir j⟩
def env : B53.Scope 0 := ⟨Fin.elim0,Fin.elim0⟩

theorem allOK (n : Nat) (f : Fin n → E (Info 0)) (g : Fin n → Info 0)
    (h : ∀ i, f i = .ok (g i)) : collect (B := fun _ => Info 0) f = .ok g := by
  induction n with
  | zero => rw [collect]; congr 1; funext i; exact Fin.elim0 i
  | succ n ih =>
    rw [collect,h,ih (fun i => f i.succ) (fun i => g i.succ) (fun i => h _)]
    simp [bind,Except.bind,pure,Except.pure]
    funext i
    cases i using Fin.cases <;> rfl

theorem inferNode (j : Tag K.decl) (js : B53.Pos K j → Job)
    (fields : ∀ i, (row K.decl j).get i = .child)
    (h : ∀ i, infer table true env (source (js i)) = .ok (info (js i))) :
    infer table true env (.node K j (fun i => source (js i))) =
      .ok ⟨.ref K,Fin.elim0,.node K j (fun i => ir (js i))⟩ := by
  have hk : B53.valid table K = .ok () := by simp [B53.valid,table,K,B53.natK]; rfl
  have eq : B53.same (n := 0) (.ref K) (.ref K) = .ok () := by simp [B53.same]; rfl
  rw [infer,hk,allOK _ _ (fun i => info (js i))]
  · simp [bind,Except.bind,pure,Except.pure,info]
    funext i
    exact Fin.elim0 i
  · intro i
    rw [fields,h]
    exact show (do
      let _ ← B53.same (n := 0) (.ref K) (.ref K)
      pure (info (js i))) = .ok _ from by rw [eq]; rfl

theorem inference (j : Job) : infer table true env (source j) = .ok (info j) := by
  induction j with
  | done =>
    have h := inferNode ⟨0,by decide⟩ Fin.elim0 (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
    have s : (fun i : B53.Pos K ⟨0,by decide⟩ => source (Fin.elim0 i)) = Fin.elim0 := funext fun i => Fin.elim0 i
    have t : (fun i : B53.Pos K ⟨0,by decide⟩ => ir (Fin.elim0 i)) = Fin.elim0 := funext fun i => Fin.elim0 i
    rw [s,t] at h
    exact h
  | ask l r hl hr =>
    have h := inferNode ⟨1,by decide⟩ (fun i => if i.val = 0 then l else r)
      (by decide) (by intro i; split <;> assumption)
    simpa [source,info,ir,apply_ite] using h

theorem lowered (j : Job) : lower (ir j) = some (code j) := by
  induction j with
  | done => rfl
  | ask l r hl hr =>
    rw [ir,lower]
    have eq : List.finRange (YutaRun.Direct.row K.decl ⟨1,by decide⟩).length =
        [⟨0,by decide⟩,⟨1,by decide⟩] := rfl
    simp [eq,List.mapM_cons,hl,hr]
    rfl

theorem evaluated (j : Job) : Runs [] (code j) (val j) := by
  induction j with
  | done => exact .pair .lam (.pair .absent .absent)
  | ask _ _ l r => exact .pair .lam (.pair l (.pair r (.pair .absent .absent)))

structure Report where
  complete : Bool
  cell : Nat
  ticket : Nat
  log : List Bool
  deriving DecidableEq, Repr

def record (b : Bool) (r : Report) := {r with log := b::r.log}

def spec : Job → List Bool → Nat → Nat → Report
  | .done,_,s,g => ⟨true,s,g,[]⟩
  | .ask ..,[],s,g => ⟨false,s,g,[]⟩
  | .ask l _,true::rs,s,g => record true (spec l rs (s+1) (g+1))
  | .ask _ r,false::rs,s,g => record false (spec r rs s (g+1))

-- Missing responses consume no ticket. Denial consumes and reissues the
-- right but leaves the cell unchanged. This protocol rules out ambiguous writes.
theorem conservation (j : Job) (rs : List Bool) (s g : Nat) :
    let r := spec j rs s g
    r.ticket = g + r.log.length ∧ r.cell = s + (r.log.filter id).length ∧ r.log <+: rs := by
  induction j generalizing rs s g with
  | done => simp [spec]
  | ask l r hl hr =>
    cases rs with
    | nil => simp [spec]
    | cons b rs =>
      cases b
      · obtain ⟨h,e,p⟩ := hr rs s (g+1)
        simp only [spec,record,List.length_cons]
        exact ⟨by omega,by simpa using e,by obtain ⟨zs,hz⟩ := p; exact ⟨zs,congrArg (List.cons _) hz⟩⟩
      · obtain ⟨h,e,p⟩ := hl rs (s+1) (g+1)
        simp only [spec,record,List.length_cons]
        exact ⟨by omega,by simp; omega,by obtain ⟨zs,hz⟩ := p; exact ⟨zs,congrArg (List.cons _) hz⟩⟩

inductive View where
  | done
  | ask (l r : Value)

def readJob : Value → E View
  | .pair sel payload => do
    match ← Differential.tag 2 sel, payload with
    | 0,.pair .absent .absent => return .done
    | 1,.pair l (.pair r (.pair .absent .absent)) => return .ask l r
    | _,_ => throw "malformed fields"
  | _ => .error "expected request"

theorem done : readJob (val .done) = .ok .done := by rfl
theorem ask (l r : Job) : readJob (val (.ask l r)) = .ok (.ask (val l) (val r)) := by rfl

-- The reply list bounds interaction, independently of the VM execution budget.
def drive (v : Value) (rs : List Bool) (s g : Nat) : E Report := do
  match ← readJob v with
  | .done => return ⟨true,s,g,[]⟩
  | .ask l r =>
    match rs with
    | [] => return ⟨false,s,g,[]⟩
    | b::bs => return record b (← drive (if b then l else r) bs (if b then s+1 else s) (g+1))

theorem agreement (j : Job) (rs : List Bool) (s g : Nat) :
    drive (val j) rs s g = .ok (spec j rs s g) := by
  induction j generalizing rs s g with
  | done => rw [drive,done]; rfl
  | ask l r hl hr =>
    rw [drive,ask]
    cases rs with
    | nil => rfl
    | cons b rs => cases b <;> simp [bind,Except.bind,hl,hr,spec,pure,Except.pure]

theorem compiled (j : Job) : compile table (source j) = .ok (code j) := by
  unfold compile
  rw [show infer table true ⟨Fin.elim0,Fin.elim0⟩ (source j) = .ok (info j) from inference j]
  simp [bind,Except.bind,info,lowered,pure,Except.pure]

theorem execute (j : Job) :
    ∃ c n, compile table (source j) = .ok c ∧ ∀ fuel ≥ n, ∀ rs s g,
      (YutaRun.eval fuel [] c).bind (fun v => drive v rs s g) = .ok (spec j rs s g) := by
  obtain ⟨n,h⟩ := (evaluated j).eventually
  refine ⟨code j,n,compiled j,?_⟩
  intro fuel hf rs s g
  rw [h fuel hf]
  exact agreement j rs s g

def submit (v : Value) (rs : List Bool) (s current presented : Nat) : E Report :=
  if current = presented then drive v rs s current else .error "stale ticket"

theorem stale (v : Value) (rs : List Bool) (s current presented : Nat)
    (h : current ≠ presented) :
    submit v rs s current presented = .error "stale ticket" := by simp [submit,h]

theorem handoff (j : Job) (rs : List Bool) (s g : Nat) :
    ∃ r, submit (val j) rs s g g = .ok r ∧ r.log <+: rs ∧
      r.cell = s + (r.log.filter id).length ∧
      r.ticket = g + r.log.length ∧
      (r.log ≠ [] → ∀ v rest, submit v rest r.cell r.ticket g = .error "stale ticket") := by
  obtain ⟨h,e,hp⟩ := conservation j rs s g
  refine ⟨spec j rs s g,by simp [submit,agreement],hp,e,h,?_⟩
  intro nonempty v rest
  apply stale
  have pos : (spec j rs s g).log.length ≠ 0 := by simpa using nonempty
  omega

def casesOf : Nat → List Job
  | 0 => [.done]
  | n+1 => .done :: (casesOf n).flatMap fun l => (casesOf n).map (.ask l)

def replies : Nat → List (List Bool)
  | 0 => [[]]
  | n+1 => [] :: (replies n).flatMap fun rs => [true::rs,false::rs]

def test : E Unit := do
  let mut count := 0
  for j in casesOf 3 do
    let c ← compile [B53.natK.decl,K.decl] (source j)
    unless c == code j do throw "projection"
    let v ← YutaRun.eval 128 [] c
    for rs in replies 3 do
      let r ← submit v rs 4 5 5
      unless r == spec j rs 4 5 do throw "history"
      if r.ticket != 5 && (submit v rs r.cell r.ticket 5).isOk then throw "stale ticket"
      count := count + 1
  unless count == 390 do throw "coverage"
  -- A successful write followed by a missing reply must survive the fault.
  unless spec (.ask (.ask .done .done) .done) [true] 4 5 ==
    ⟨false,5,6,[true]⟩ do throw "lost prefix"
#eval test
#guard test.isOk
end B54.World
