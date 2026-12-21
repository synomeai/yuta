import research.K91
import research.K80

namespace Research.K91A
open Yuta.K7 Yuta.Mixed K76.Data

-- A world supplies the interpretation of each fibre; a legitimate Eq
-- transports the payload, not a new authority. The proof is by path induction.
structure Fibre (I : Type) where
  data : I → Type
  mode : I → Mode
  calls : I → Calls
  encode : (i : I) → data i → Value

def move (F : Fibre I) {i j : I} (p : Val (idD i) j) (x : F.data i) : F.data j :=
  J (fun k _ => F.data k) x p

theorem eraseMove (F : Fibre I) {i j : I} (p : Val (idD i) j) (x : F.data i) :
    F.encode j (move F p x) = F.encode i x ∧ F.mode j = F.mode i ∧
    F.calls j = F.calls i := by
  exact (J (x := i) (fun k e => PLift (F.encode k (move F e x) = F.encode i x ∧
    F.mode k = F.mode i ∧ F.calls k = F.calls i)) ⟨⟨rfl,rfl,rfl⟩⟩ p).down

-- An erased field still carries logical demand. The open term uses
-- an abstract erased proof once and forwards the only live slot.
def ctx := Ctx.bind (.bind (.bind (.bind .nil .ghostReuse (.univ 0))
    .ghostReuse (.univ 0)) .linear (.var 1)) .erased (.var 1)
def box : Term 4 := .sigma .linear .erased (.var 3) (.var 3)
def forward : Term 4 := .pack box (.var 1) (.var 0)
theorem erasedCode : compile 20 ctx forward = some (.pack (some (.var 0)) none) := rfl

-- Keeping the same runtime bit layout does not justify changing the
-- projection or promoting a once-only closure.
def reprBit (flip x : Bool) := if flip then !x else x
theorem sameLayout : reprBit true false ≠ reprBit false false := by decide
theorem promote : (live .linear = live .reuse) ∧
    within .linear (1+1) = false ∧ within .reuse (1+1) = true := by decide
end Research.K91A

namespace Research.K91B
open Yuta.K1 Yuta.Mixed K80

-- Nonempty alternatives. Never enumerate Cartesian products of nested paths.
structure Band (n : Nat) where
  low : Demand n
  high : Demand n

def lower (x y : Q) := if rank x ≤ rank y then x else y
def upper (x y : Q) := if rank x ≤ rank y then y else x
theorem lrank (x y : Q) : rank (lower x y) = min (rank x) (rank y) := by
  unfold lower; split <;> omega
theorem urank (x y : Q) : rank (upper x y) = max (rank x) (rank y) := by
  unfold upper; split <;> omega
def meet (a b : D) : D := ⟨fun i => lower (a.get i) (b.get i),by
  intro i j h
  rw [lrank,lrank]; have := a.ordered i j h; have := b.ordered i j h; omega⟩
def join (a b : D) : D := ⟨fun i => upper (a.get i) (b.get i),by
  intro i j h
  rw [urank,urank]; have := a.ordered i j h; have := b.ordered i j h; omega⟩

variable {n m : Nat}
def exactD (x : Demand n) : Band n := ⟨x,x⟩
def alt (x y : Band n) : Band n :=
  ⟨fun i => meet (x.low i) (y.low i),fun i => join (x.high i) (y.high i)⟩
def seqB (x y : Band n) : Band n := ⟨plus x.low y.low,plus x.high y.high⟩
def mapB (M : Mat D m n) (x : Band n) : Band m := ⟨act M x.low,act M x.high⟩
def inside (x : Band n) (d : Demand n) := Below x.low d ∧ Below d x.high
def fits (G : Env n) (x : Band n) :=
  Below (lo ∘ G) x.low ∧ Below x.high (hi ∘ G)

theorem sound (h : fits G x) (a : inside x d) : OK G d :=
  ⟨h.1.trans a.1,a.2.trans h.2⟩

theorem both (G : Env n) (x y : Band n) :
    fits G (alt x y) ↔ fits G x ∧ fits G y := by
  simp only [fits,alt,Below,meet,join,lrank,urank,Nat.le_min,Nat.max_le]
  constructor
  · rintro ⟨a,b⟩
    exact ⟨⟨fun i c => (a i c).1,fun i c => (b i c).1⟩,
           ⟨fun i c => (a i c).2,fun i c => (b i c).2⟩⟩
  · rintro ⟨⟨a,b⟩,⟨c,d⟩⟩
    exact ⟨fun i j => ⟨a i j,c i j⟩,fun i j => ⟨b i j,d i j⟩⟩

theorem sequence {x y : Band n} (a : inside x u) (b : inside y v) :
    inside (seqB x y) (plus u v) :=
  ⟨fun i c => addMono _ _ _ _ (a.1 i c) (b.1 i c),
   fun i c => addMono _ _ _ _ (a.2 i c) (b.2 i c)⟩

theorem substitute (M : Mat D m n) {x : Band n} (a : inside x u) :
    inside (mapB M x) (act M u) := ⟨Yuta.Mixed.monotone M a.1,Yuta.Mixed.monotone M a.2⟩

theorem typedMap {G : Env n} {H : Env m} {M : Mat D m n} {x : Band n}
    (h : Maps G H M) (ok : fits G x) : fits H (mapB M x) := by
  have e := (endpoints M).mp h
  exact ⟨e.1.trans (Yuta.Mixed.monotone M ok.1),
    (Yuta.Mixed.monotone M ok.2).trans e.2⟩

-- Independent extrema forget the fact that exactly one variable was used.
def left : Demand 2 := fun i => if i = 0 then 1 else 0
def right : Demand 2 := fun i => if i = 0 then 0 else 1
def merge : Mat D 1 2 := fun _ _ => 1
def owner : Env 1 := fun _ => .linear
theorem correlation : OK owner (act merge left) ∧ OK owner (act merge right) ∧
    ¬ fits owner (mapB merge (alt (exactD left) (exactD right))) := by
  unfold fits OK Below
  decide +kernel
end Research.K91B

namespace Research.K91B
open Yuta.Mixed
theorem selected {x y : Band n} (h : inside x d ∨ inside y d) :
    inside (alt x y) d := by
  simp only [inside,alt,Below,meet,join,lrank,urank] at *
  rcases h with h|h <;> constructor <;> intro i c <;>
    have a := h.1 i c <;> have b := h.2 i c <;> omega
end Research.K91B
