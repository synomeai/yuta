import Yuta.Surface.WasmMemory.Forward

namespace Surface.Wasm.Memory.Path.LinearIR.Rows.Multi.Workers
open Pool
variable {w : Workers} {p : UnpackTable} {i : Nat} {s : State} {k : List Task}
  {sig : Signature} {a : Facts} {ns extra : Bank} {c : Context}

inductive Can (c : Context) (s : State) : List Task → Prop where
  | step {k z l} (one : Step c s k z l) : Can c s k
  | stop {k why} (fail : Stops c s k why)
      (localOnly : ∀ ds j args l, k ≠ .ins (.call ds j args)::l) : Can c s k
  | give {xs} : Can c s [.last (.give xs)]
  | again {xs} : Can c s [.last (.again xs)]
  | tail {j xs} : Can c s [.last (.call j xs)]
  | call {ds j args l} : Can c s (.ins (.call ds j args)::l)

theorem Can.set {d e} : Can c s (.ins (.set d e)::k) := by
  cases h : setExp c s d e with
  | ok => exact .step (.set h)
  | error => exact .stop (.set h) (by intro _ _ _ _ eq; cases eq)

theorem Can.choose {x cs ds} : Can c s (.ins (.switch x cs ds)::k) := by
  by_cases emp : cs = []
  · subst cs; exact .stop .empty (by intro _ _ _ _ eq; cases eq)
  have lt : branch cs.length (eval s x).1 < cs.length := by
    have : cs.length ≠ 0 := by simpa using emp
    unfold branch; omega
  have hit := List.getElem?_eq_getElem lt
  generalize cs[branch cs.length (eval s x).1] = pair at hit
  obtain ⟨code,ys⟩ := pair
  exact .step (.choose hit)

theorem Can.branching {x cs} : Can c s [.last (.switch x cs)] := by
  by_cases emp : cs = []
  · subst cs; exact .stop .emptyLast (by intro _ _ _ _ eq; cases eq)
  have lt : branch cs.length (eval s x).1 < cs.length := by
    have : cs.length ≠ 0 := by simpa using emp
    unfold branch; omega
  exact .step (.endCase (List.getElem?_eq_getElem lt))

theorem Inside.progress (inv : w.Inside p i s k sig a ns extra) :
    Can (w.localContext p i) s k := by
  obtain ⟨_,_,_,_,reach,_,_,_,_,code,res⟩ := inv
  clear reach res
  induction code with
  | make | tag | load | scalar | bin | closure => exact .set
  | choose | split => exact .choose
  | branch | cases => exact .branching
  | done => exact .give
  | tail => exact .tail
  | again => exact .again
  | direct => exact .call
  | join | copy => exact .step .join
  | reorder _ _ _ ih => exact ih
  | @ptr _ _ _ r _ ds d op =>
    cases get : request s r [op] with
    | error => exact .stop (.header get) (by intro _ _ _ _ eq; cases eq)
    | ok q =>
      cases run : Path.call (w.localContext p i) s (d::ds) q (some r) with
      | ok => exact .step (.indirect get run)
      | error => exact .stop (.indirect get run) (by intro _ _ _ _ eq; cases eq)

-- Count IR steps, including joins and terminal instructions. Entry
-- itself costs nothing. A nested execution shares the caller's budget.
def cost {q out} (ev : Eval w p q out) : Nat :=
  match ev with
  | .fuel => 0
  | .enter body => cost body
  | .give .. | .stop .. => 1
  | .step _ body | .again _ body | .tail _ _ body | .propagate body => cost body + 1
  | .call child body => cost child + cost body + 1

def Fits (w : Workers) (p : UnpackTable) (n : Nat) (q : Point) :=
  ∃ out, ∃ ev : Eval w p q out, cost ev ≤ n ∧ (out = .error .fuel → cost ev = n)

variable {env : Nat → Env} {ss : Bank}

def Routing (w : Workers) (env : Nat → Env) := env = (fun _ => []) ∨ w.Forward env

theorem compatible {vs h spent out} (table : w.CheckedFor env)
    (route : w.Routing env) (valid : p.Valid w.abi)
    (pub : ∀ x ∈ ss, x.privateCell = false)
    (input : w.Input i h vs sig ns spent extra) (inc : ss ⊆ ns)
    (read : Reads w env ss i (w.start i h vs))
    (ev : Eval w p (.enter i h vs) out) : SharedArgs env ss ev := by
  rcases route with rfl|flow
  · have unit : ∀ {q o} (e : Eval w p q o), SharedArgs (fun _ => []) ss e := by
      intro q o e; induction e <;> simp_all [SharedArgs,Locals]
    exact unit ev
  exact forward table flow valid pub ev ⟨read,_,_,_,_,input,inc⟩

def Tracking (w : Workers) (env : Nat → Env) (ss : Bank) (i : Nat) (s : State) (k : List Task) :=
  env = (fun _ => []) ∨ Tracked w env ss i s k

theorem launch {n h vs spent} (table : w.CheckedFor env) (route : w.Routing env)
    (pub : ∀ x ∈ ss, x.privateCell = false) (inc : ss ⊆ ns)
    (read : Reads w env ss i (w.start i h vs))
    (input : w.Input i h vs sig ns spent extra)
    (run : ∀ {j t l sg b bs xs}, w.Inside p j t l sg b bs xs → ss ⊆ bs →
      Tracking w env ss j t l → Fits w p n (.run j t l)) :
    Fits w p n (.enter i h vs) := by
  obtain ⟨_,_,_,inv,sub,_⟩ := table.prepare (p := p) pub read input inc
  obtain ⟨_,ev,le,eq⟩ := run inv sub (route.imp_right fun f => ⟨read,f _ _ input.decl⟩)
  exact ⟨_,.enter ev,le,eq⟩


theorem fill (table : w.CheckedFor env) (route : w.Routing env)
    (valid : p.Valid w.abi) (pub : ∀ x ∈ ss, x.privateCell = false) (n : Nat)
    (inv : w.Inside p i s k sig a ns extra) (inc : ss ⊆ ns)
    (tr : Tracking w env ss i s k) : Fits w p n (.run i s k) := by
  induction n using Nat.strongRecOn generalizing i s k sig a ns extra with
  | ind n ih =>
    cases n with
    | zero => exact ⟨_,.fuel,Nat.le_refl _,fun _ => rfl⟩
    | succ n =>
      have enter : ∀ {j h vs sg bank spent rest}, w.Input j h vs sg bank spent rest →
          ss ⊆ bank → Reads w env ss j (w.start j h vs) → Fits w p n (.enter j h vs) :=
        fun input sub read => launch table route pub sub read input (fun inv => ih n (by omega) inv)
      cases inv.progress with
      | step one =>
        obtain ⟨_,_,flow,next⟩ := inv.step table valid one
        obtain ⟨_,ev,le,eq⟩ := ih n (by omega) next (flow.shared inc pub)
          (tr.imp_right fun b => b.step one flow.start)
        exact ⟨_,.step one ev,Nat.succ_le_succ le,fun e => congrArg Nat.succ (eq e)⟩
      | stop fail loc =>
        have good := inv.excludes table valid fail loc
        refine ⟨_,.stop fail loc,Nat.succ_le_succ (Nat.zero_le _),?_⟩
        intro e; cases e; exact False.elim (good.2 rfl)
      | give => exact ⟨_,.give .give,Nat.succ_le_succ (Nat.zero_le _),by intro e; cases e⟩
      | again =>
        obtain ⟨_,tuple,lin⟩ := inv.close table .again
        obtain ⟨_,ev,le,eq⟩ := enter ⟨inv.decl,inv.safe.1,inv.sizes,inv.assigned.1,inv.backed,tuple,lin⟩ inc (by
          rcases tr with rfl|⟨read,n,ok⟩
          · simp [Reads,Locals]
          cases n with
          | zero => contradiction
          | succ => exact read.send ok)
        exact ⟨_,.again .again ev,Nat.succ_le_succ le,fun e => congrArg Nat.succ (eq e)⟩
      | tail =>
        obtain ⟨_,_,hit,_,_,tuple,lin⟩ := inv.close table .tail
        obtain ⟨_,ev,le,eq⟩ := enter ⟨hit,inv.safe.1,inv.sizes,inv.assigned.1,inv.backed,tuple,lin⟩ inc (by
          rcases tr with rfl|⟨read,n,ok⟩
          · simp [Reads,Locals]
          cases n with
          | zero => contradiction
          | succ => exact read.send ok)
        exact ⟨_,.tail .tail rfl ev,Nat.succ_le_succ le,fun e => congrArg Nat.succ (eq e)⟩
      | @call ds id args l =>
        obtain ⟨constants,words,_,_,code,res⟩ := inv.assigned
        obtain ⟨_,_,_,hit,_,tuple,lin,_⟩ := site (extra := extra) code rfl
          constants words res inv.safe.1 (front inv.backed)
        have input : w.Input _ _ _ _ ns _ extra :=
          ⟨hit,inv.safe.1,inv.sizes,constants,inv.backed,tuple,lin⟩
        have read : Reads w env ss id (w.start id s.heap (args.map (eval s))) := by
          rcases tr with rfl|tracking
          · simp [Reads,Locals]
          exact tracking.site.1
        obtain ⟨out,ev,le,eq⟩ := enter input inc read
        cases out with
        | error => exact ⟨_,.propagate ev,Nat.succ_le_succ le,fun e => congrArg Nat.succ (eq e)⟩
        | ok pair =>
          obtain ⟨t,ys⟩ := pair
          obtain ⟨_,_,flow,next⟩ := inv.nested inc
            (sound_shared table valid ev pub (compatible table route valid pub input inc read ev))
          obtain ⟨_,rest,bound,full⟩ := ih (n-cost ev) (by omega) next
            (flow.shared inc pub) (tr.imp_right fun b => b.site.2 _ _ flow.start)
          refine ⟨_,.call ev rest,?_,?_⟩
          · rw [cost]; omega
          intro e; rw [cost,full e]; omega

theorem progress_shared (table : w.CheckedFor env) (route : w.Routing env) (valid : p.Valid w.abi) {h vs spent}
    (input : w.Input i h vs sig ns spent []) (inc : ss ⊆ ns)
    (pub : ∀ x ∈ ss, x.privateCell = false) (read : Reads w env ss i (w.start i h vs)) (n : Nat) :
    ∃ out, ∃ ev : Eval w p (.enter i h vs) out, cost ev ≤ n ∧
      (out = .error .fuel → cost ev = n) ∧ w.ReturnedTo h ns spent [] sig.result out := by
  obtain ⟨out,ev,le,eq⟩ := launch table route pub inc read input
    (fun inv => fill table route valid pub n inv)
  exact ⟨out,ev,le,eq,sound_shared table valid ev pub (compatible table route valid pub input inc read ev)
    sig ns spent [] input inc⟩

theorem progress (table : w.Checked) (valid : p.Valid w.abi) {h vs spent}
    (input : w.Input i h vs sig ns spent []) (n : Nat) :
    ∃ out, ∃ ev : Eval w p (.enter i h vs) out, cost ev ≤ n ∧
      (out = .error .fuel → cost ev = n) ∧ w.ReturnedTo h ns spent [] sig.result out :=
  progress_shared (ss := []) table (.inl rfl) valid input (by simp) (by simp)
    (by simp [Reads,Locals]) n

end Surface.Wasm.Memory.Path.LinearIR.Rows.Multi.Workers
