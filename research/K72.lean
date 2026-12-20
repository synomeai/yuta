import research.K71

namespace Research.K72
open K71 K70.Rights

def input : Op → Phase
  | .acquire => .free
  | .lend => .owned
  | .peek | .close => .loan

def output : Op → Phase
  | .acquire | .close => .owned
  | .lend | .peek => .loan

def after (o : Op) (b : Bool) := if b then output o else input o

-- A: a finite first-order interchange format. Both successors are checked.
inductive Tree (α : Type) where
  | ret (result : α)
  | ask (op : Op) (addr : Nat) (yes no : Tree α)
  deriving DecidableEq

abbrev Program := Tree Phase
abbrev Code := Tree Unit

def valid (p : Phase) : Program → Bool
  | .ret q => decide (p = q)
  | .ask o _ y n => decide (p = input o) && valid (output o) y && valid (input o) n

def erase : Program → Code
  | .ret _ => .ret ()
  | .ask o a y n => .ask o a (erase y) (erase n)

-- B: prototype of a library datatype, in Lean (K7 has no inductive families).
inductive Plan : Phase → Type where
  | ret (p : Phase) : Plan p
  | ask (o : Op) (a : Nat) (k : (b : Bool) → Plan (after o b)) : Plan (input o)

def lower : Plan p → Program
  | .ret q => .ret q
  | .ask o a k => .ask o a (lower (k true)) (lower (k false))

theorem lowerValid (t : Plan p) : valid p (lower t) = true := by
  induction t with
  | ret => simp [lower,valid]
  | ask o a k ih =>
    have y := ih true
    have n := ih false
    simp [after] at y n
    simp [valid,lower]
    exact ⟨y,n⟩

theorem represent (t : Program) (h : valid p t = true) : ∃ x : Plan p, lower x = t := by
  induction t generalizing p with
  | ret q =>
    simp [valid] at h
    subst p
    exact ⟨.ret q,rfl⟩
  | ask o a y n iy ine =>
    simp [valid] at h
    obtain ⟨⟨rfl,hy⟩,hn⟩ := h
    obtain ⟨l,rfl⟩ := iy hy
    obtain ⟨r,rfl⟩ := ine hn
    exact ⟨.ask o a (fun b => match b with | true => l | false => r),rfl⟩

-- C: compose a single explicit request with a reply-indexed continuation.
-- The two constructors suffice; sequencing need not be a kernel rule.
def bind (t : Plan p) (f : (q : Phase) → Plan q) : Plan p :=
  match t with
  | .ret q => f q
  | .ask o a k => .ask o a fun b => bind (k b) f

def once (o : Op) (a : Nat) : Plan (input o) := .ask o a (fun b => .ret (after o b))

def append (f : Phase → Program) : Program → Program
  | .ret q => f q
  | .ask o a y n => .ask o a (append f y) (append f n)

theorem lowerBind (t : Plan p) (f : (q : Phase) → Plan q) :
    lower (bind t f) = append (fun q => lower (f q)) (lower t) := by
  induction t with
  | ret => rfl
  | ask o a k ih => simp [lower,bind,append,ih]

-- Equal post-phases do not imply interchangeable replies (peek).
def request (o : Op) (a : Nat) (y : Plan (output o)) (n : Plan (input o)) :
    Plan (input o) := .ask o a (fun b => match b with | true => y | false => n)

theorem lowerRequest (o : Op) (a : Nat) (y : Plan (output o)) (n : Plan (input o)) :
    lower (request o a y n) = .ask o a (lower y) (lower n) := rfl

-- A phase-only continuation forces identical branches after a read.
theorem phaseOnly (a : Nat) (f : (q : Phase) → Plan q) :
    lower (bind (once .peek a) f) =
      .ask .peek a (lower (f .loan)) (lower (f .loan)) := rfl

abbrev Event := Op × Nat × Option Answer
structure Result (S α : Type) where
  log : List Event
  state : S
  result : α
  deriving DecidableEq

-- Admission is public and shared by both providers. A denial leaves state intact.
abbrev Allow := Op → Nat → Bool
def allowAll : Allow := fun _ _ => true

def pushEvent (e : Event) (r : Result S α) := {r with log := e :: r.log}

def run (f : Exec S) (allow : Allow) (s : S) : Tree α → Result S α
  | .ret x => ⟨[],s,x⟩
  | .ask o a y n =>
    match (if allow o a then f s a o else none) with
    | none => pushEvent (o,a,none) (run f allow s n)
    | some (r,u) => pushEvent (o,a,some r) (run f allow u y)

theorem changes (w : World) (a : Nat) (o : Op)
    (h : spec w a o = some (r,u)) : u.phase = output o := by
  unfold spec at h
  split at h
  · contradiction
  split at h <;> cases h <;> first | rfl | assumption

theorem post (allow : Allow) (w : World) (t : Program) (h : valid w.phase t = true) :
    (run spec allow w t).state.phase = (run spec allow w t).result := by
  induction t generalizing w with
  | ret p => simpa [valid,run] using h
  | ask o a y n iy ine =>
    simp [valid] at h
    have no := ine w (h.1.1.symm ▸ h.2)
    cases e : allow o a with
    | false => exact by simpa [run,e,pushEvent] using no
    | true =>
      cases q : spec w a o with
      | none => simpa [run,e,q,pushEvent] using no
      | some z =>
        rcases z with ⟨r,u⟩
        have yes := iy u (by rw [changes w a o q]; exact h.1.2)
        simpa [run,e,q,pushEvent] using yes

def forget (p : Provider S) (r : Result World Phase) : Result S Unit :=
  ⟨r.log,p.erase r.state,()⟩

theorem preserve {p : Provider S} (ok : Laws p) (allow : Allow) (w : World) (t : Program) :
    run p.run allow (p.erase w) (erase t) = forget p (run spec allow w t) := by
  induction t generalizing w with
  | ret => rfl
  | ask o a y n iy ine =>
    cases e : allow o a
    · simp [run,erase,e,ine,forget,pushEvent]
    · cases q : spec w a o with
      | none => simp [run,erase,e,ok.simulate,q,ine,forget,pushEvent]
      | some z =>
        rcases z with ⟨r,u⟩
        simp [run,erase,e,ok.simulate,q,iy,forget,pushEvent]

-- C: the execution boundary needs one request with an address and two exits.
-- A shared exit still executes the request, even when no status is consumed.
inductive Instr where
  | halt
  | branch (o : Op) (a : Nat) (y n : Instr)
  | perform (o : Op) (a : Nat) (next : Instr)
  deriving DecidableEq

def emit : Code → Instr
  | .ret _ => .halt
  | .ask o a y n =>
    if y = n then .perform o a (emit y) else .branch o a (emit y) (emit n)

def execute (f : Exec S) (allow : Allow) (s : S) : Instr → Result S Unit
  | .halt => ⟨[],s,()⟩
  | .branch o a y n =>
    match (if allow o a then f s a o else none) with
    | none => pushEvent (o,a,none) (execute f allow s n)
    | some (r,u) => pushEvent (o,a,some r) (execute f allow u y)
  | .perform o a t =>
    match (if allow o a then f s a o else none) with
    | none => pushEvent (o,a,none) (execute f allow s t)
    | some (r,u) => pushEvent (o,a,some r) (execute f allow u t)

theorem optimized (f : Exec S) (allow : Allow) (s : S) (t : Code) :
    execute f allow s (emit t) = run f allow s t := by
  induction t generalizing s with
  | ret x => rfl
  | ask o a y n iy ine =>
    by_cases h : y = n
    · subst n
      simp [emit,execute,run,iy]
    · simp [emit,h,execute,run,iy,ine]

theorem compiled {p : Provider S} (ok : Laws p) (allow : Allow) (w : World) (t : Program)
    (h : valid w.phase t = true) :
    let ref := run (fun u => backed (p.claims u) u) allow w t
    execute p.run allow (p.erase w) (emit (erase t)) = forget p ref ∧
    ref.state.phase = ref.result ∧
    p.claims ref.state = books ref.state := by
  rw [ticketStep ok]
  exact ⟨(optimized _ _ _ _).trans (preserve ok allow w t),post allow w t h,ok.balance _⟩

theorem swap {p : Provider S} {q : Provider T} (hp : Laws p) (hq : Laws q)
    (allow : Allow) (w : World) (t : Program) :
    (execute p.run allow (p.erase w) (emit (erase t))).log =
    (execute q.run allow (q.erase w) (emit (erase t))).log := by
  rw [optimized,optimized,preserve hp,preserve hq]
  rfl

-- Return all outstanding permissions, even on denial. Never assume a successful close.
def recover (a : Nat) : Plan .loan := request .close a (.ret .owned) (.ret .loan)
def inspect (a : Nat) : Plan .loan := request .peek a (recover a) (.ret .loan)
def client (a : Nat) : Plan .free :=
  request .acquire a (request .lend a (inspect a) (.ret .owned)) (.ret .free)

theorem needReply (a : Nat) (f : (q : Phase) → Plan q) :
    lower (bind (once .peek a) f) ≠ lower (inspect a) := by
  rw [phaseOnly]
  intro h
  have e : lower (f .loan) = lower (recover a) ∧ lower (f .loan) = .ret .loan :=
    (Tree.ask.inj h).2.2
  cases e.1.symm.trans e.2

-- No dummy variable. Even the erased return branches of close have merged.
theorem closeCode (a : Nat) :
    emit (erase (lower (recover a))) = .perform .close a .halt := rfl

theorem agreement (k : Key) (v : Nat) :
    let w : World := ⟨k,.free,v⟩
    let t := lower (client k.address)
    let r := run spec allowAll w t
    r.state = ⟨next k,.owned,v⟩ ∧
    r.log = [(.acquire,k.address,some none),(.lend,k.address,some none),
      (.peek,k.address,some (some v)),(.close,k.address,some none)] := by
  simp [client,inspect,recover,request,lower,run,allowAll,spec,pushEvent]

def deny (o : Op) : Allow := fun x _ => decide (x ≠ o)

theorem deniedClose (k : Key) (v : Nat) :
    let w : World := ⟨k,.free,v⟩
    let r := run spec (deny .close) w (lower (client k.address))
    r.state = ⟨k,.loan,v⟩ ∧ r.result = .loan ∧
      (books r.state).2 = [⟨k,.left⟩,⟨k,.right⟩] := by
  simp [client,inspect,recover,request,lower,run,deny,spec,pushEvent,books,inventory,after,input]

-- Same terminal permission, different public observation.
theorem skipRead (k : Key) (v : Nat) :
    let w : World := ⟨k,.loan,v⟩
    let x := run spec allowAll w (lower (inspect k.address))
    let y := run spec allowAll w (lower (recover k.address))
    x.state = y.state ∧ x.result = y.result ∧ x.log ≠ y.log := by
  simp [inspect,recover,request,lower,run,allowAll,spec,pushEvent]

-- Separate compilation: a caller may need to distinguish the exits.
def retry (a : Nat) : (p : Phase) → Plan p
  | .free => .ret .free
  | .owned => .ret .owned
  | .loan => recover a

def combined (a : Nat) : Plan .loan := bind (recover a) (retry a)

theorem openCode (a : Nat) :
    emit (erase (lower (combined a))) =
      .branch .close a .halt (.perform .close a .halt) := by
  rfl

-- Swapping the two exit certificates leaves identical machine code.
def forged (a : Nat) : Program := .ask .close a (.ret .loan) (.ret .owned)
theorem erasedAmbiguity (a : Nat) :
    erase (forged a) = erase (lower (recover a)) ∧ valid .loan (forged a) = false := by
  exact ⟨rfl,rfl⟩

-- Compare the success path against the concrete K7.1 receiver, not all its branches.
def success : Program → List Op
  | .ret _ => []
  | .ask o _ y _ => o :: success y

theorem k71Path (a : Nat) :
    some (success (lower (client a))) = (route true).map (Op.acquire :: ·) ∧
    some (success (lower (client a))) ≠ (route false).map (Op.acquire :: ·) := by
  rw [routed,lostClose]
  exact ⟨rfl,by change some [Op.acquire,.lend,.peek,.close] ≠ some [Op.acquire,.lend,.peek]; decide⟩

-- Preserve distinct public exits as placeholders until the caller supplies code.
-- The phase indexes the continuation at link time, not a runtime ticket.
def linkCode (exit : Phase → Code) : Program → Code
  | .ret q => exit q
  | .ask o a y n => .ask o a (linkCode exit y) (linkCode exit n)

theorem separate (t : Program) (f : Phase → Program) :
    linkCode (fun q => erase (f q)) t = erase (append f t) := by
  induction t with
  | ret => rfl
  | ask o a y n iy ine => simp [append,linkCode,erase,iy,ine]

theorem linkedRun {p : Provider S} (ok : Laws p) (allow : Allow) (w : World)
    (t : Plan w.phase) (f : (q : Phase) → Plan q) :
    execute p.run allow (p.erase w)
        (emit (linkCode (fun q => erase (lower (f q))) (lower t))) =
      forget p (run spec allow w (lower (bind t f))) := by
  rw [lowerBind,separate (lower t) (fun q => lower (f q)),optimized,preserve ok]

-- No universal linker can recover the exit labels from the closed erasure.
def exits : Phase → Program
  | .free => .ret .free
  | .owned => .ret .owned
  | .loan => lower (recover 3)

theorem earlyLoss : ¬ ∃ link : Code → Code,
    ∀ t : Program, link (erase t) = erase (append exits t) := by
  rintro ⟨link,h⟩
  have e := (h (.ret .owned)).symm.trans (h (.ret .loan))
  cases e

end Research.K72
