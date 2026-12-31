import Yuta.Surface.WasmMemory.Paths
import Yuta.Surface.WasmMemory.Run

namespace Surface.Wasm.Memory.Path
open Pool Pool.Budget

-- The branch comes from the running locals. The checker has no choice of
-- a different arm in this replay.
def audit (ts : Types) (a : Facts) (s : State) : List Task → Test Facts
  | .ins (.switch w cs _)::_ => Pool.arm ts a w cs.length (branch cs.length (eval s w).1)
  | .ins x::_ => scan ts a x
  | .join ds xs::_ => rename ts a ds xs
  | .last (.switch w cs)::_ => Pool.arm ts a w cs.length (branch cs.length (eval s w).1)
  | _ => throw .join

structure Policy where
  ts : Types
  id : Nat
  result : Row
  logs : List (List Event)

inductive Replay (c : Context) (p : Policy) :
    Facts → State → List Task → State → Exit → Prop where
  | stop {a s e x u} (last : Finish s e x)
      (ok : close p.ts p.id p.result a e = .ok u)
      (empty : u.roots.isEmpty = true) (mem : u.log.reverse ∈ p.logs) :
      Replay c p a s [.last e] s x
  | more {a s k b t l u x} (step : Step c s k t l) (ok : audit p.ts a s k = .ok b)
      (rest : Replay c p b t l u x) : Replay c p a s k u x

def Covered (c : Context) (p : Policy) (a : Facts) (k : List Task) :=
  ∀ {s t e x}, Steps c s k t [.last e] → Finish t e x → Replay c p a s k t x

-- Unlike Replay, this tree needs no successful execution, even of a prefix.
inductive Schedule (p : Policy) : Facts → List Task → Prop where
  | atom {a b i k} (ok : scan p.ts a i = .ok b) (tail : Schedule p b k) :
      Schedule p a (.ins i :: k)
  | join {a b ds xs k} (ok : rename p.ts a ds xs = .ok b) (tail : Schedule p b k) :
      Schedule p a (.join ds xs :: k)
  | choose {a w cs ds k} (arms : ∀ code ys j, cs[j]? = some (code,ys) →
      (∃ b, Pool.arm p.ts a w cs.length j = .ok b))
      (rest : ∀ code ys j, cs[j]? = some (code,ys) → ∀ b, Pool.arm p.ts a w cs.length j = .ok b →
        Schedule p b (code.map Task.ins ++ .join ds ys :: k)) :
      Schedule p a (.ins (.switch w cs ds) :: k)
  | last {a b e} (ok : close p.ts p.id p.result a e = .ok b)
      (mem : b.log.reverse ∈ p.logs) : Schedule p a [.last e]
  | branch {a w cs} (arms : ∀ block j, cs[j]? = some block →
      (∃ b, Pool.arm p.ts a w cs.length j = .ok b))
      (rest : ∀ block j, cs[j]? = some block → ∀ b, Pool.arm p.ts a w cs.length j = .ok b → Schedule p b (tasks block)) :
      Schedule p a [.last (.switch w cs)]

-- One traversal of the checker suffices for both the static schedule
-- and replay along any successful execution. Only replay needs empty roots.
structure Follows (P : Policy → Facts → List Task → Prop) (p : Policy) : Prop where
  atom : ∀ {a b i k}, scan p.ts a i = .ok b → P p b k → P p a (.ins i :: k)
  join : ∀ {a b ds xs k}, rename p.ts a ds xs = .ok b → P p b k → P p a (.join ds xs :: k)
  choose : ∀ {a w cs ds k}, (∀ code ys j, cs[j]? = some (code,ys) →
    ∃ b, Pool.arm p.ts a w cs.length j = .ok b ∧ P p b (code.map Task.ins ++ .join ds ys :: k)) →
    P p a (.ins (.switch w cs ds) :: k)
  last : ∀ {a b e}, close p.ts p.id p.result a e = .ok b →
    b.roots.isEmpty = true → b.log.reverse ∈ p.logs → P p a [.last e]
  branch : ∀ {a w cs}, (∀ block j, cs[j]? = some block →
    ∃ b, Pool.arm p.ts a w cs.length j = .ok b ∧ P p b (tasks block)) →
    P p a [.last (.switch w cs)]

variable {P : Policy → Facts → List Task → Prop}
variable {p : Policy} {a : Facts} {n : Nat} {code : List Ins} {k : List Task}
  {ss out : List Facts}

theorem Follows.blocks_ok (rules : Follows P p) (ok : Done (blocks p.ts n ss code) out) (m : a ∈ ss)
    (cont : ∀ b ∈ out, P p b k) : P p a (code.map Task.ins ++ k) := by
  induction n generalizing ss out code k a with
  | zero =>
    cases code with
    | nil => rw [blocks.eq_1] at ok; rw [ok.pure] at cont; exact cont _ m
    | cons => rw [blocks.eq_2] at ok; exact False.elim ok.impossible; simp
  | succ n ih =>
    cases code with
    | nil => rw [blocks.eq_1] at ok; rw [ok.pure] at cont; exact cont _ m
    | cons i is =>
      obtain ⟨mid,h,tail⟩ := blocks_head ok
      have check := h a m
      simp only [List.map_cons,List.cons_append]
      cases i with
      | set | call | callPtr =>
        obtain ⟨b,u,v⟩ := check
        exact rules.atom v (ih tail u cont)
      | switch =>
        apply rules.choose
        intro c ys j hit
        obtain ⟨b,ends,u,v,joins⟩ := check.2 c ys j hit
        refine ⟨b,u,ih v (by simp) ?_⟩
        intro t tm
        obtain ⟨z,q,e⟩ := joins t tm
        exact rules.join e (ih tail q cont)

theorem Follows.paths_ok (rules : Follows P p) {e : Last} {logs : List (List Event)}
    (d : Done (paths p.ts p.id p.result n a code e) logs) (inc : logs ⊆ p.logs) :
    P p a (tasks (code,e)) := by
  induction n generalizing a code e logs with
  | zero => rw [paths.eq_1] at d; exact False.elim d.impossible
  | succ n ih =>
    obtain ⟨ends,b,each⟩ := paths_head d
    apply rules.blocks_ok b (by simp)
    intro t m
    have h := each t m
    cases e with
    | switch =>
      apply rules.branch
      rintro ⟨c,e⟩ j hit
      obtain ⟨z,ls,d,sub,incl⟩ := h.2 c e j hit
      exact ⟨z,d,ih sub (List.Subset.trans incl inc)⟩
    | give | again | call | callPtr =>
      obtain ⟨z,d,empty,mem⟩ := h
      exact rules.last d empty (inc mem)

theorem schedule_rules : Follows Schedule p := by
  refine ⟨.atom,.join,?_,fun ok _ mem => .last ok mem,?_⟩
  · intro a w cs ds k arms
    apply Schedule.choose
    · intro c ys j hit; obtain ⟨b,d,_⟩ := arms c ys j hit; exact ⟨b,d⟩
    intro c ys j hit b e
    obtain ⟨_,d,t⟩ := arms c ys j hit
    cases d.symm.trans e; exact t
  · intro a w cs arms
    apply Schedule.branch
    · intro b j hit; obtain ⟨z,d,_⟩ := arms b j hit; exact ⟨z,d⟩
    intro b j hit z e
    obtain ⟨_,d,t⟩ := arms b j hit
    cases d.symm.trans e; exact t

theorem replay_rules {c : Context} : Follows (Covered c) p := by
  constructor
  · intro a b i k ok tail s t e x steps fin
    cases steps with | cons one rest =>
      cases one <;> first | contradiction | exact .more (by constructor <;> assumption) ok (tail rest fin)
  · intro a b ds xs k ok tail s t e x steps fin
    cases steps with | cons one rest => cases one; exact .more .join ok (tail rest fin)
  · intro a w cs ds k arms s t e x steps fin
    cases steps with | cons one rest =>
      cases one with | choose hit =>
        obtain ⟨_,ok,tail⟩ := arms _ _ _ hit
        exact .more (.choose hit) ok (tail rest fin)
  · intro a b e ok empty mem s t last x steps fin
    cases steps with
    | nil => exact .stop fin ok empty mem
    | cons one => cases one; contradiction
  · intro a w cs arms s t e x steps fin
    cases steps with
    | nil => cases fin
    | cons one rest =>
      cases one with | endCase hit =>
        obtain ⟨_,ok,tail⟩ := arms _ _ hit
        exact .more (.endCase hit) ok (tail rest fin)

theorem schedule_next {c : Context} {s t : State} {l : List Task}
    (h : Schedule p a k) (one : Step c s k t l) :
    ∃ b, audit p.ts a s k = .ok b ∧ Schedule p b l := by
  cases one with
  | set | direct | indirect =>
    cases h with
    | atom ok tail => exact ⟨_,ok,tail⟩
  | join => cases h with | join ok tail => exact ⟨_,ok,tail⟩
  | choose hit =>
    cases h with
    | atom ok => contradiction
    | choose arms rest =>
      obtain ⟨b,d⟩ := arms _ _ _ hit
      exact ⟨b,d,rest _ _ _ hit b d⟩
  | endCase hit =>
    cases h with
    | last ok => contradiction
    | branch arms rest =>
      obtain ⟨b,d⟩ := arms _ _ hit
      exact ⟨b,d,rest _ _ hit b d⟩

theorem Follows.plan (rules : ∀ p, Follows P p) {ts : Types} {id : Nat} {f : Body} {sig : Signature} {cert : Certificate}
    (accepted : localPlan ts id f sig = .ok cert) :
    ∃ a, Facts.bindRow {} (List.range f.params) sig.args = .ok a ∧
      P ⟨ts,id,sig.result,cert.logs⟩ a (tasks (f.code,f.last)) := by
  obtain ⟨a,logs,b,d,v⟩ := done_plan accepted
  refine ⟨a,b,(rules ⟨ts,id,sig.result,cert.logs⟩).paths_ok d ?_⟩
  change logs ⊆ cert.logs
  rw [(validate_inv v).1]
  exact List.Subset.refl _

theorem schedule_plan {ts : Types} {id : Nat} {f : Body} {sig : Signature} {cert : Certificate}
    (accepted : localPlan ts id f sig = .ok cert) :
    ∃ a, Facts.bindRow {} (List.range f.params) sig.args = .ok a ∧
      Schedule ⟨ts,id,sig.result,cert.logs⟩ a (tasks (f.code,f.last)) :=
  Follows.plan (fun _ => schedule_rules) accepted

variable {c : Context}
theorem local_replay {ts : Types} {id : Nat} {f : Body} {sig : Signature} {cert : Certificate}
    {s t : State} {x : Exit} (accepted : localPlan ts id f sig = .ok cert)
    (run : Run c f s t x) :
    ∃ start, Facts.bindRow {} (List.range f.params) sig.args = .ok start ∧
      Replay c ⟨ts,id,sig.result,cert.logs⟩ start s (tasks (f.code,f.last)) t x := by
  obtain ⟨a,b,cover⟩ := Follows.plan (P := Covered c) (fun _ => replay_rules) accepted
  obtain ⟨_,path,fin⟩ := run
  exact ⟨a,b,cover path fin⟩

end Surface.Wasm.Memory.Path
