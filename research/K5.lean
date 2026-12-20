import research.LinkedAllocation
import research.Strategy

namespace Research.K5
open Ownership Linked Yuta.K2 Yuta.K2.Conv Yuta.K2.Conv.Strategy

inductive Provider where
  | direct | preflight | refuse | unreliable | redirect
  deriving DecidableEq

variable {n : Nat}

def request (b : Provider) (a : Packet n) (p v : Nat) : Reply n :=
  match b with
  | .preflight => if (a.heap p).value.isSome then .denied a else grant a p v
  | .refuse => .denied a
  | .redirect => grant a (p+1) v
  | _ => grant a p v

def dropHead (b : Provider) (a : Packet (n+1)) (h : Handle) : Option (Packet n) :=
  if h = a.slots 0 ∧ a.localRights h.addr = some h.gen ∧
      (a.heap h.addr).gen = h.gen ∧ (b ≠ .unreliable ∨ h.addr ≠ 5) then some (pop a) else none

-- Same status, different state. Re-resolving after verification loses the law.
def initial : Packet 1 := ⟨write empty 7 0, ticket 7 0, fun _ => ⟨7,0⟩⟩
def observe (b : Provider) :=
  match request b initial 5 42 with
  | .denied _ => (false,none)
  | .granted a => (true,(a.heap 5).value)

example : observe .direct = (true,some 42) ∧ observe .redirect = (true,none) := ⟨rfl,rfl⟩

inductive Goal where
  | restore | available
  deriving DecidableEq

structure Laws (g : Goal) (b : Provider) : Prop where
  alloc : ∀ {k} (a : Packet k) p v, request b a p v = grant a p v ∨
    (g = .restore ∧ request b a p v = .denied a)
  release : ∀ {k} {Γ : Ctx (k+1)} {a : Packet (k+1)} {f},
    Backed Γ a f → dropHead b a (a.slots 0) = some (pop a)

theorem reliable {b : Provider} (ok : b ≠ .unreliable)
    {Γ : Ctx (n+1)} {a : Packet (n+1)} {f} (s : Backed Γ a f) :
    dropHead b a (a.slots 0) = some (pop a) := by
  simp [dropHead,s.holds 0,(current s.valid (s.holds 0)).1,ok]

theorem conditionalRelease {Γ : Ctx (n+1)} {a : Packet (n+1)} {f}
    (s : Backed Γ a f) (extra : (a.slots 0).addr ≠ 5) :
    dropHead .unreliable a (a.slots 0) = some (pop a) := by
  simp [dropHead,s.holds 0,(current s.valid (s.holds 0)).1,extra]

theorem preflightEq (a : Packet n) (p v : Nat) :
    request .preflight a p v = grant a p v := by
  simp only [request]
  split
  · rename_i h
    simp [grant,alloc,h]
  · rfl

-- The evidence is indexed by both the requested guarantee and the selected entry.
def certify (g : Goal) (b : Provider) : Option (PLift (Laws g b)) :=
  match b, g with
  | .direct, _ => some ⟨⟨fun _ _ _ => .inl rfl, reliable (by decide)⟩⟩
  | .preflight, _ => some ⟨⟨fun a p v => .inl (preflightEq a p v), reliable (by decide)⟩⟩
  | .refuse, .restore => some ⟨⟨fun _ _ _ => .inr ⟨rfl,rfl⟩, reliable (by decide)⟩⟩
  | _, _ => none

structure Binding (g : Goal) (wanted : Provider) where
  entry : Provider
  selected : entry = wanted
  laws : Laws g entry

def link (g : Goal) (wanted evidence target : Provider) : Option (Binding g wanted) := do
  if h : target = wanted ∧ evidence = target then
    let proof ← certify g evidence
    return ⟨target,h.1,h.2 ▸ proof.down⟩
  else none

-- n counts scratch slots above Old. The two continuations start at distinct depths.
inductive Program (X : Type) : Nat → Type where
  | ret : Program X 0
  | alloc (addr : X) (value : Nat) (ok : Program X (k+1)) (busy : Program X k) : Program X k
  | free (next : Program X k) : Program X (k+1)

inductive Event where
  | alloc (b : Provider) (p v : Nat) (result : Option Handle)
  | free (b : Provider) (h : Handle)
  deriving DecidableEq

abbrev Output := List Event × Packet 1
def recordEvent (e : Event) (r : Option Output) := r.map fun o => (e :: o.1,o.2)

variable {X : Type} {g : Goal} {w : Provider}

def exec (b : Provider) (eval : X → Nat) : {k : Nat} →
    Program X k → Packet (k+1) → Option Output
  | _, .ret, a => some ([],a)
  | _, .alloc x v ok busy, a =>
    match request b a (eval x) v with
    | .denied old => recordEvent (.alloc b (eval x) v none) (exec b eval busy old)
    | .granted out => recordEvent (.alloc b (eval x) v (some (out.slots 0))) (exec b eval ok out)
  | _, .free next, a => do
    let rest ← dropHead b a (a.slots 0)
    recordEvent (.free b (a.slots 0)) (exec b eval next rest)

def scratch (x : X) (v : Nat) : Program X 0 := .alloc x v (.free .ret) .ret

def slotTy : Term n := .pi .once .linear (.univ 0) (.univ 0)
def ctx : (k : Nat) → Ctx (k+1)
  | 0 => .bind .nil .linear slotTy
  | k+1 => .bind (ctx k) .linear slotTy

theorem safe (b : Binding g w) (eval : X → Nat) (t : Program X n)
    {a : Packet (n+1)} {f} (s : Backed (ctx n) a f) :
    ∃ trace out, exec b.entry eval t a = some (trace,out) ∧
      Backed (ctx 0) out f ∧ out.slots 0 = a.slots (Fin.last n) ∧
      ∀ e ∈ trace, (match e with | .alloc q _ _ _ | .free q _ => q) = w := by
  induction t with
  | ret => exact ⟨[],a,rfl,s,rfl,by simp⟩
  | @free k next ih =>
    obtain ⟨tr,out,run,valid,old,events⟩ := ih (popOK (Γ := ctx k) (A := slotTy) s).1
    refine ⟨.free b.entry (a.slots 0) :: tr,out,?_,valid,old,?_⟩
    · simp [exec,b.laws.release s,run,recordEvent]
    · intro e h
      rcases List.mem_cons.mp h with rfl|h
      · exact b.selected
      · exact events e h
  | @alloc k x v ok busy yes no =>
    have post := grantOK s (A := slotTy) (S := .univ 1)
      (Conv.sound (fuel := 8) rfl) (Path.refl (a := .univ 1)) (eval x) v
    have law := b.laws.alloc a (eval x) v
    cases h : request b.entry a (eval x) v with
    | denied d =>
      have same : d = a := by
        rw [h] at law
        rcases law with eq|⟨_,eq⟩
        · rw [← eq] at post; exact post.1
        · exact Reply.denied.inj eq
      subst d
      obtain ⟨tr,out,run,valid,old,events⟩ := no s
      refine ⟨.alloc b.entry (eval x) v none :: tr,out,?_,valid,old,?_⟩
      · simp [exec,h,run,recordEvent]
      · intro e he
        rcases List.mem_cons.mp he with rfl|he
        · exact b.selected
        · exact events e he
    | granted d =>
      rw [h] at law
      rcases law with eq|⟨_,eq⟩
      · rw [← eq] at post
        obtain ⟨tr,out,run,valid,old,events⟩ := yes post.1
        refine ⟨.alloc b.entry (eval x) v (some (d.slots 0)) :: tr,out,?_,valid,
          old.trans (post.2.2.1 (Fin.last k)),?_⟩
        · simp [exec,h,run,recordEvent]
        · intro e he
          rcases List.mem_cons.mp he with rfl|he
          · exact b.selected
          · exact events e he
      · contradiction

-- Closed K2 selectors for the two example addresses. Only data is decoded.
structure Arg where
  first : Bool
  helper : Bool

def address (x : Arg) : Nat := if x.first then 5 else 7

def selector (first : Bool) : Term 0 :=
  .lam .many .reuse (.univ 0) (.lam .many .reuse (.univ 0)
    (if first then .var 1 else .var 0))

def source (x : Arg) : Term 0 :=
  if x.helper then .app (.lam .once .ghostReuse (.univ 1) (wk (selector x.first))) (.univ 0)
  else selector x.first

def project (s : Policy) (t : Term 0) : Option Nat := do
  let c ← generate s 10 .nil t
  let r ← match s with
    | .name => Code.run 4 c
    | .value => strictRun 4 c
  match r with
  | .lam (.lam (.var i)) => some (if i.val = 1 then 5 else 7)
  | _ => none

theorem projection (s : Policy) (x : Arg) : project s (source x) = some (address x) := by
  obtain ⟨f,h⟩ := x
  cases s <;> cases f <;> cases h <;> rfl

def emitProgram (s : Policy) : {k : Nat} → Program Arg k → Option (Program Nat k)
  | _, .ret => some .ret
  | _, .free t => return .free (← emitProgram s t)
  | _, .alloc x v ok busy => do
    return .alloc (← project s (source x)) v (← emitProgram s ok) (← emitProgram s busy)

def translate : {k : Nat} → Program Arg k → Program Nat k
  | _, .ret => .ret
  | _, .free t => .free (translate t)
  | _, .alloc x v ok busy => .alloc (address x) v (translate ok) (translate busy)

theorem emits (s : Policy) (t : Program Arg n) :
    emitProgram s t = some (translate t) := by
  induction t <;> simp_all [emitProgram,translate,projection]

theorem sameRun (b : Provider) (t : Program Arg n) (a : Packet (n+1)) :
    exec b id (translate t) a = exec b address t a := by
  induction t with
  | ret => rfl
  | free next ih => simp only [translate,exec,ih]
  | alloc x v ok busy yes no => simp only [translate,exec,id,yes,no]

structure Image (g : Goal) (w : Provider) (s : Policy) (src : Program Arg n) where
  binding : Binding g w
  code : Program Nat n
  emitted : emitProgram s src = some code

variable {s : Policy} {src : Program Arg n}

def Image.run (img : Image g w s src) (a : Packet (n+1)) :=
  exec img.binding.entry id img.code a

theorem Image.agrees (img : Image g w s src) (a : Packet (n+1)) :
    img.run a = exec w address src a := by
  have eq := Option.some.inj (img.emitted.symm.trans (emits s src))
  unfold run
  rw [eq,img.binding.selected,sameRun]

-- Observable result of the strong contract. Provider identity stays in the audit trace.
def expected (b : Provider) (a : Packet 1) (p v : Nat) : Output :=
  match grant a p v with
  | .denied d => ([.alloc b p v none],d)
  | .granted d => ([.alloc b p v (some (d.slots 0)),.free b (d.slots 0)],pop d)

theorem scratchRun {x : Arg} {v : Nat} (img : Image .available w s (scratch x v))
    {a : Packet 1} {f} (h : Backed (ctx 0) a f) :
    img.run a = some (expected w a (address x) v) := by
  have law : Laws .available w := img.binding.selected ▸ img.binding.laws
  have post := grantOK h (A := slotTy) (S := .univ 1)
    (Conv.sound (fuel := 8) rfl) (Path.refl (a := .univ 1)) (address x) v
  have eq := (law.alloc a (address x) v).resolve_right (by simp)
  rw [img.agrees,scratch,exec,eq,expected]
  cases e : grant a (address x) v with
  | denied d => rfl
  | granted d =>
    rw [e] at post
    simp [exec,law.release post.1,recordEvent]

theorem vacantRun {x : Arg} {v : Nat} (img : Image .available w s (scratch x v))
    {a : Packet 1} {f} (h : Backed (ctx 0) a f) (emptyAt : (a.heap (address x)).value = none) :
    let p := address x
    let fresh : Handle := ⟨p,(a.heap p).gen⟩
    ∃ out, img.run a = some ([.alloc w p v (some fresh),.free w fresh],out) ∧
      out.slots = a.slots ∧ out.localRights = a.localRights ∧
      out.heap = put a.heap p ⟨fresh.gen+1,none⟩ := by
  have unheld : a.localRights (address x) = none := by
    cases e : a.localRights (address x) with
    | none => rfl
    | some g =>
      obtain ⟨v,hv⟩ := (current h.valid e).2
      rw [emptyAt] at hv
      contradiction
  dsimp only
  rw [scratchRun img h]
  simp only [expected,grant,alloc,emptyAt,Option.isSome_none,Bool.false_eq_true,ite_false]
  refine ⟨_,rfl,rfl,?_,?_⟩
  · funext i
    by_cases eq : i = address x <;> simp [pop,put,eq,unheld]
  · funext i
    by_cases eq : i = address x <;> simp [pop,free,put,eq]

theorem busyRun {x : Arg} {v z : Nat} (img : Image .available w s (scratch x v))
    {a : Packet 1} {f} (h : Backed (ctx 0) a f) (busy : (a.heap (address x)).value = some z) :
    img.run a = some ([.alloc w (address x) v none],a) := by
  rw [scratchRun img h]
  simp [expected,grant,alloc,busy]

theorem exchange {w' : Provider} {s' : Policy} {x : Arg} {v : Nat}
    (left : Image .available w s (scratch x v)) (right : Image .available w' s' (scratch x v))
    {a : Packet 1} {f} (h : Backed (ctx 0) a f) :
    (left.run a).map Prod.snd = (right.run a).map Prod.snd := by
  rw [scratchRun left h,scratchRun right h]
  unfold expected
  cases grant a (address x) v <;> rfl

theorem Image.restores (img : Image g w s src) {a : Packet (n+1)} {f}
    (h : Backed (ctx n) a f) :
    ∃ trace out, img.run a = some (trace,out) ∧ Backed (ctx 0) out f ∧
      out.slots 0 = a.slots (Fin.last n) ∧
      ∀ e ∈ trace, (match e with | .alloc q _ _ _ | .free q _ => q) = w := by
  unfold run
  exact safe img.binding id img.code h

-- A failed build carries the unmet obligation. Success carries its actual proof.
inductive Issue where
  | route | evidence | location | release | availability
  deriving DecidableEq

def build (g : Goal) (w evidence target : Provider) (s : Policy) (src : Program Arg n) :
    Except Issue (Image g w s src) :=
  match link g w evidence target with
  | some b =>
    match h : emitProgram s src with
    | some code => .ok ⟨b,code,h⟩
    | none => by rw [emits] at h; contradiction
  | none =>
    if target ≠ w then .error .route
    else if evidence ≠ target then .error .evidence
    else if target = .redirect then .error .location
    else if target = .unreliable then .error .release
    else .error .availability

end Research.K5
