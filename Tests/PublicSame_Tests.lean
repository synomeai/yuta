import Yuta.Surface_PublicSame_Certificate
import Tests.PublicSame_Kernel
import Yuta.Surface_PublicSame_Public

namespace Yuta.Foundation.PublicSame
open Surface

def bits : Enum Bool := ⟨[false,true],by intro x; cases x <;> simp⟩
def unit : Enum Unit := ⟨[()],by simp⟩
def stranded : Machine Bool Bool Bool := ⟨false,fun x _ => x,id⟩
def single : Machine Unit Bool Bool := ⟨(),fun x _ => x,fun _ => false⟩
def delayed : Machine Bool Bool Bool := ⟨false,fun x a => x || a,id⟩

#guard check stranded single bits bits unit == (true,false)
#guard check single stranded bits unit bits == (true,true)
#guard check delayed single bits bits unit == (false,false)
#guard check delayed delayed bits bits bits == (true,true)

#guard !checkMove delayed delayed bits bits bits (!·)
#guard checkWitness delayed delayed bits bits id [(false,false),(true,true)]
#guard !checkWitness delayed delayed bits bits id [(false,false),(true,true),(true,false)]

-- Same label, extra successor on the right. Forward simulation alone misses it.
private def branches (x : Nat) : List (Unit × Nat) :=
  if x == 0 then [((),2)] else if x == 1 then [((),2),((),3)] else []
#guard !Certificate.check (· == 3) branches [(0,1),(2,2)]
#guard Certificate.check (· == 3) branches [(0,0),(2,2)]

theorem gap : Agree stranded single stranded.start single.start ∧ ¬ Possible stranded single := by
  constructor
  · intro w
    have stay (x : Bool) : w.foldl stranded.step x = x := by
      induction w with
      | nil => rfl
      | cons a w ih => exact ih
    rw [stay]
    rfl
  · rintro ⟨_,⟨_,h⟩,move⟩
    exact Bool.false_ne_true (h.see (move true)).symm

theorem wrong : ¬ ∃ c : Representation delayed delayed, ∀ x, c.val x (!x) := by
  rintro ⟨⟨_,h⟩,move⟩
  exact Bool.false_ne_true (h.see (move false))

theorem tooLarge : ¬ B64D.Laws delayed delayed (fun _ _ => True) := by
  intro h
  exact Bool.false_ne_true (h.see (s := false) (m := true) trivial)

def empty : Kernel := default
def extra := KernelTest.setCache empty (({} : KernelTest.Cache).insert "x" (.univ 0))
#guard KernelTest.check empty extra
#guard !KernelTest.check empty {empty with level := empty.level.insert "x" 0}

-- Law equivalence concerns classes of possible observations.
-- A criterion for inferring the behaviour of *arbitrary* chosen implementations.
theorem laws {B : Type} (P Q : B → Prop) (p : ∃ x, P x) (q : ∃ y, Q y) :
    (∀ x y, P x → Q y → x = y) ↔
    (∀ x, P x ↔ Q x) ∧ (∀ x y, P x → P y → x = y) := by
  obtain ⟨a,ha⟩ := p
  obtain ⟨b,hb⟩ := q
  constructor
  · intro h
    refine ⟨fun x => ⟨fun px => (h x b px hb).symm ▸ hb,fun qx => h a x ha qx ▸ ha⟩,?_⟩
    exact fun x y px py => (h x b px hb).trans (h y b py hb).symm
  · rintro ⟨eq,unique⟩ x y px qy
    exact unique x y px ((eq y).mpr qy)

#print axioms KernelTest.sound
#print axioms Certificate.sound
#print axioms correct
#print axioms move_iff
#print axioms witness_iff
#print axioms reachable
#print axioms laws
#print axioms gap
end Yuta.Foundation.PublicSame
