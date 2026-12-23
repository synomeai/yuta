import research.B56.Program
namespace B56
open YutaRun (Value Code)
open YutaRun.Meaning (Runs live)
abbrev Env := List Value
def endV : Value := .pair .absent .absent
def sel (i : Nat) (g : Env) : Value := .closure true (.lam true (.slot i)) g
def nilV (g : Env) : Value := .pair (sel 1 g) endV
def succV (g : Env) (x : Value) : Value := .pair (sel 0 g) (.pair x endV)
def consV (g : Env) (x xs : Value) : Value := .pair (sel 0 g) (.pair x (.pair xs endV))

inductive Num : Value → Nat → Prop where
  | zero : Num (nilV g) 0
  | add : Num v n → Num (succV g v) (n+1)
inductive Seq : Value → List Nat → Prop where
  | nil : Seq (nilV g) []
  | cons : Num h x → Seq t xs → Seq (consV g h t) (x::xs)

theorem Num.live (h : Num v n) : live v = true := by cases h <;> rfl
theorem Seq.live (h : Seq v xs) : live v = true := by cases h <;> rfl

def self (g : Env) : Value := .closure true stepCode g
def step (_g : Env) := Code.split (.slot 0) dispatch

set_option maxRecDepth 4096
set_option maxHeartbeats 1500000
theorem descent {v xs} (a : Seq v xs) (g : Env) :
    ∃ w, Runs (v::self g::g) (step g) w ∧ Seq w (xs.map Nat.succ) := by
  induction a with
  | @nil cap =>
    refine ⟨nilV (endV::endV::sel 1 cap::nilV cap::self g::g), ?_, .nil⟩
    refine Runs.split (.slot (x := .pair (sel 1 cap) endV) ?_ ?_) ?_ <;> try rfl
    refine Runs.app (b := true) (c := nilBody) (d := endV::sel 1 cap::nilV cap::self g::g) (.app (.app (.slot (x := .closure true (.lam true (.slot 1)) cap) ?_ ?_) .lam ?_ .lam)
      .lam ?_ (.slot ?_ ?_)) (.slot (x := endV) ?_ ?_) ?_ ?_ <;> try rfl
    refine .pair .lam (.pair .absent .absent) <;> rfl
  | @cons h x t xs cap hx ht ih =>
    obtain ⟨r,recRun,hr⟩ := ih
    let p := Value.pair h (.pair t endV)
    let d := r::Value.absent::h::endV::t::Value.pair t endV::h::p::p::sel 0 cap::consV cap h t::self g::g
    refine ⟨consV d (succV d h) r, ?_, .cons (.add hx) hr⟩
    refine Runs.split (.slot (x := .pair (sel 0 cap) (.pair h (.pair t endV))) ?_ ?_) ?_ <;> try rfl
    refine Runs.app (b := true) (c := armBody) (d := p::sel 0 cap::consV cap h t::self g::g) (.app (.app (.slot (x := .closure true (.lam true (.slot 0)) cap) ?_ ?_) .lam ?_ .lam)
      .lam ?_ (.slot ?_ ?_)) (.slot (x := .pair h (.pair t endV)) ?_ ?_) ?_ ?_ <;> try rfl
    refine Runs.split (.slot (x := .pair h (.pair t endV)) ?_ ?_)
      (.split (.slot (x := .pair t endV) ?_ ?_) ?_) <;> try rfl
    refine Runs.app (.app (.app .lam (.slot (x := h) ?_ hx.live) hx.live .lam)
      .absent ?_ .lam) ?_ hr.live ?_ <;> try rfl
    · refine .app (.app (.slot (x := .closure true stepCode g) ?_ ?_) (.slot (x := self g) ?_ ?_) ?_ .lam)
        (.slot (x := t) ?_ ht.live) ht.live recRun <;> rfl
    · refine .pair .lam (.pair (.pair .lam (.pair (.slot ?_ hx.live) (.pair .absent .absent)))
        (.pair (.slot ?_ hr.live) (.pair .absent .absent))) <;> rfl


-- The same closed instruction sequence is applied to a runtime argument.
def entry (c : Code) := Code.app c (.slot 0)
theorem invoke {v xs d f g z} (a : Seq v xs)
    (hf : Runs g f (.closure true loopCode d)) (hz : Runs g z v) :
    ∃ w, Runs g (.app f z) w ∧ Seq w (xs.map Nat.succ) := by
  obtain ⟨w,hw,ok⟩ := descent a (v::d)
  refine ⟨w,?_,ok⟩
  refine Runs.app hf hz a.live
    (.app (.app .lam .lam ?_ (.app (.slot (x := .closure true stepCode (v::d)) ?_ ?_)
      (.slot (x := self (v::d)) ?_ ?_) ?_ .lam)) (.slot (x := v) ?_ a.live) a.live hw) <;> rfl

theorem machine (a : Seq v xs) :
    ∃ w, Runs [v] (entry binary) w ∧ Seq w (xs.map Nat.succ) := by
  exact invoke a .lam (.slot rfl a.live)

def readN : Nat → Value → Option Nat
  | _+1,.pair (.closure true (.lam true (.slot 1)) _) (.pair .absent .absent) => some 0
  | k+1,.pair (.closure true (.lam true (.slot 0)) _) (.pair x (.pair .absent .absent)) =>
    (readN k x).map Nat.succ
  | _,_ => none
def readL : Nat → Value → Option (List Nat)
  | _+1,.pair (.closure true (.lam true (.slot 1)) _) (.pair .absent .absent) => some []
  | k+1,.pair (.closure true (.lam true (.slot 0)) _)
      (.pair h (.pair t (.pair .absent .absent))) => do
    return (← readN k h) :: (← readL k t)
  | _,_ => none

theorem number (a : Num v n) : ∀ k > n, readN k v = some n := by
  induction a with
  | zero => intro k h; cases k with | zero => omega | succ => rfl
  | add _ ih =>
    intro k h
    cases k with
    | zero => omega
    | succ k => simp [readN,succV,sel,endV,ih k (by omega)]

theorem decoded (a : Seq v xs) : ∃ m, ∀ k ≥ m, readL k v = some xs := by
  induction a with
  | nil => exact ⟨1,fun k h => by cases k with | zero => omega | succ => rfl⟩
  | @cons h x t xs cap hx ht ih =>
    obtain ⟨m,ih⟩ := ih
    refine ⟨m+x+2,?_⟩
    intro k hk
    cases k with
    | zero => omega
    | succ k => simp [readL,consV,sel,endV,number hx k (by omega),ih k (by omega)]

def execute (c : Code) (v : Value) (k : Nat) : Option (List Nat) :=
  (YutaRun.eval k [v] (entry c)).toOption.bind (readL k)

theorem correct (a : Seq v xs) :
    ∃ m, ∀ k ≥ m, execute binary v k = some (xs.map Nat.succ) := by
  obtain ⟨w,h,b⟩ := machine a
  obtain ⟨m,e⟩ := h.eventually
  obtain ⟨n,r⟩ := decoded b
  refine ⟨max m n,fun k hk => ?_⟩
  rw [execute,e k (by omega)]
  exact r k (by omega)
end B56
