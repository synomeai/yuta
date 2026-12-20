import research.K75Family

namespace Research.K76.Shares
open K70.Rights

-- A fragment can contain arbitrary named slots from multiple allocations.
-- Validity is checked against the current world, independently of syntax.
abbrev Part (n : Nat) := Key → Fin n → Nat
abbrev Current := Nat → Key
def add (a b : Part n) : Part n := fun k j => a k j + b k j
def empty : Part n := fun _ _ => 0
def valid (w : Current) (a : Part n) :=
  ∀ k j, a k j ≤ 1 ∧ (0 < a k j → w k.address = k)
def join (w : Current) (a b c : Part n) := add a b = c ∧ valid w c

theorem comm (w : Current) (a b c : Part n) : join w a b c ↔ join w b a c := by
  have h : add a b = add b a := by funext k j; exact Nat.add_comm _ _
  simp only [join,h]
theorem unit (w : Current) (a : Part n) : join w a empty a ↔ valid w a := by
  have e : add a empty = a := by funext k j; rfl
  simp [join,e]
theorem subvalid (h : valid w (add a b)) : valid w a := by
  intro k j
  have x := h k j
  simp only [add] at x
  exact ⟨by omega,fun e => x.2 (by omega)⟩
theorem regroup {a b c t : Part n} (h : valid w (add (add a b) c))
    (e : add (add a b) c = t) : join w a (add b c) t ∧ valid w (add b c) := by
  have assoc : add (add a b) c = add a (add b c) := by funext k j; exact Nat.add_assoc _ _ _
  subst t
  have j : join w a (add b c) (add (add a b) c) := ⟨assoc.symm,h⟩
  have z := (comm _ _ _ _).mp j
  exact ⟨j,subvalid (z.1.symm ▸ h)⟩

def cut (a : Part n) (p : Key → Fin n → Bool) : Part n :=
  fun k j => if p k j then a k j else 0
theorem partition (a f : Part n) (p : Key → Fin n → Bool) :
    add (add (cut a p) (cut a fun k j => !p k j)) f = add a f := by
  funext k j
  cases e : p k j <;> simp [add,cut,e]

def full (k : Key) : Part n := fun u _ => if u = k then 1 else 0
theorem exclusive (w : Current) (k : Key) (f : Part n)
    (h : valid w (add (full k) f)) (j : Fin n) : f k j = 0 := by
  have z := (h k j).1
  simp [add,full] at z
  omega
theorem stale (w : Current) (a : Part n) (h : valid w a) (k : Key)
    (old : w k.address ≠ k) (j : Fin n) : a k j = 0 := by
  have z := (h k j).2
  have e : ¬ 0 < a k j := fun v => old (z v)
  omega
theorem noClone (a : Part n) (h : valid w (add a a)) : a = empty := by
  funext k j
  have z := (h k j).1
  unfold add at z
  change _ = 0
  omega

-- A full return permits advancing this address only. Other clients retain
-- their claims. Use a nonempty slot space so full is not the empty fragment.
def advance (w : Current) (k : Key) : Current :=
  fun i => if i = k.address then next k else w i
theorem recover (w : Current) (k : Key) (f : Part (n+1))
    (h : valid w (add (full k) f)) : valid (advance w k) (add (full (next k)) f) := by
  have fresh := (h k 0).2 (by simp [add,full]; omega)
  intro u j
  have z := h u j
  by_cases e : u.address = k.address
  · have hf : f u j = 0 := by
      by_cases eq : u = k
      · subst u; exact exclusive w k f h j
      · have a : w u.address ≠ u := by rw [e,fresh]; exact Ne.symm eq
        have zero := stale w _ h u a j
        simp [add,full,eq] at zero
        exact zero
    simp only [add,full,hf,Nat.add_zero,advance,e,ite_true]
    split <;> simp_all
  · have ne : u ≠ next k := by intro s; subst u; exact e rfl
    have nk : u ≠ k := fun s => e (congrArg Key.address s)
    simpa [advance,e,add,full,ne,nk] using z

end Research.K76.Shares

namespace Research.K76.Modal
open Yuta.Mixed Yuta.K1

-- Factor the four upper demands into erasure and permission to repeat.
def hide : D := hi .erased
def repeatUse : D := hi .reuse
def factor (b : Mode) : D :=
  (if Yuta.K7.live b then 1 else hide) * (if Yuta.K7.many b then repeatUse else 1)
theorem factorHi (b : Mode) : factor b = hi b := by
  apply Grade.ext; intro i; rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl <;> cases b <;> rfl
theorem mask (v : D) : hide * (hide * v) = hide * v := by
  have e : hide * hide = hide := by
    apply Grade.ext; intro i; rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl <;> rfl
  rw [← Rig.ma,e]
theorem commute (v : D) : hide * (repeatUse * v) = repeatUse * (hide * v) := by
  rw [← Rig.ma,← Rig.ma,Rig.mc hide]
theorem distribute (u v : D) : hide * (u + v) = hide * u + hide * v := Rig.dist _ _ _

-- Erasure does not license weakening. Type-only dependency costs zero;
-- a hidden one-shot use is nonzero on the logical channel.
example : Yuta.K7.within .erased 0 = false := by decide
example : Yuta.K7.within .erased hide = true := by decide
example : Yuta.K7.within .erased (hide + hide) = false := by decide
example : hi .ghostReuse ≠ lo .ghostReuse := by
  intro h
  have e := congrArg (fun d : D => d.get 0) h
  contradiction
end Research.K76.Modal

namespace Research.K76.Modal
open Yuta.Mixed Yuta.K1
-- Factored upper and lower constraints. A hidden use is not an unused one.
def floorUse (b : Mode) : D := if Yuta.K7.many b then 0 else factor b
theorem factorLo (b : Mode) : floorUse b = lo b := by
  unfold floorUse
  rw [factorHi]
  cases b <;> rfl

theorem sameTest (b : Mode) (d : D) :
    Yuta.K7.within b d = decide (∀ i,
      rank ((floorUse b).get i) ≤ rank (d.get i) ∧ rank (d.get i) ≤ rank ((factor b).get i)) := by
  simp only [factorLo,factorHi]
  rfl

-- A variable in a type does not pay even the hidden one-shot demand.
example : Yuta.K7.scan Yuta.K7.exactView (.bind .nil .ghostReuse (.univ 0))
    (.pi .once .linear (.var 0) (.var 1)) = some (fun _ => 0,.missing) := rfl
end Research.K76.Modal
