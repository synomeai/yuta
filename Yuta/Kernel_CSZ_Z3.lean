import Yuta.Kernel_Information
open Yuta.Information (Image emit Keeps Factors total_iff)

-- Adapt the reachable residual construction of foundations/drafts/YutaR2.
-- Compare operation encodings as well as histories. No external states in the carrier.
namespace Z3
variable {I O S J : Type}

def future (f : List I → O) (h k : List I) := f (h ++ k)
def State (f : List I → O) := Image (future f)
def save (f : List I → O) (h : List I) : State f := emit (future f) h
def read {f : List I → O} (s : State f) := s.val []
def act (f : List I → O) (a : I) (s : State f) : State f :=
  ⟨fun k => s.val (a::k),by
    obtain ⟨h,e⟩ := s.property
    exact ⟨h++[a],by rw [← e]; funext k; simp [future]⟩⟩

theorem next (f : List I → O) (h : List I) (a : I) :
    act f a (save f h) = save f (h++[a]) := by
  apply Subtype.ext; funext k; simp [act,save,emit,future]

theorem distinguish (f : List I → O) (h g : List I) :
    save f h = save f g ↔ ∀ k, f (h++k) = f (g++k) :=
  ⟨fun e k => congrFun (congrArg Subtype.val e) k,fun e => Subtype.ext (funext e)⟩

theorem operation (f : List I → O) (a b : I) :
    act f a = act f b ↔ ∀ h k, f (h ++ a::k) = f (h ++ b::k) := by
  constructor
  · intro e h k
    exact congrFun (congrArg Subtype.val (congrFun e (save f h))) k
  · intro e; funext s
    obtain ⟨r,h,eq⟩ := s
    subst r; apply Subtype.ext; funext k; exact e h k

-- The action code and state code are independent of one another.
structure Machine (f : List I → O) (mem : List I → S) (op : I → J) where
  step : J → S → S
  output : S → O
  update : ∀ h a, step (op a) (mem h) = mem (h++[a])
  correct : ∀ h, output (mem h) = f h

def canonical (f : List I → O) : Machine f (save f) (act f) where
  step t s := t s
  output := read
  update := next f
  correct h := by simp [read,save,emit,future]

variable {f : List I → O} {mem : List I → S} {op : I → J}

theorem simulate (m : Machine f mem op) (h k : List I) :
    k.foldl (fun s a => m.step (op a) s) (mem h) = mem (h++k) := by
  induction k generalizing h with
  | nil => simp
  | cons a k ih => simp only [List.foldl_cons,m.update,ih]; simp

/-- One-step stability propagates current observations to every continuation. -/
theorem keepsFuture (stable : ∀ x y, mem x = mem y → ∀ a, mem (x++[a]) = mem (y++[a]))
    (obs : Keeps mem f) : Keeps mem (future f) := by
  intro x y e
  funext k
  apply obs
  induction k generalizing x y with
  | nil => simpa
  | cons a k ih => simpa using ih (x++[a]) (y++[a]) (stable x y e a)

theorem lower (m : Machine f mem op) :
    Keeps mem (save f) ∧ Keeps op (act f) := by
  have residual : Keeps mem (future f) :=
    keepsFuture (fun x y e a => by rw [← m.update,← m.update y a,e])
      (fun x y e => by rw [← m.correct,← m.correct y,e])
  have hst : Keeps mem (save f) := fun x y e => Subtype.ext (residual x y e)
  refine ⟨hst,?_⟩
  intro a b e
  apply (operation ..).mpr
  intro h k
  have eq : mem (h++[a]) = mem (h++[b]) := by rw [← m.update,← m.update h b,e]
  simpa using (distinguish ..).mp (hst _ _ eq) k

-- A new observer can only refine distinctions when the old observer is retained.
theorem refine {P : Type} (g : List I → P) (project : P → O)
    (e : ∀ h, project (g h) = f h) :
    (∀ x y, save g x = save g y → save f x = save f y) ∧
    (∀ a b, act g a = act g b → act f a = act f b) := by
  constructor
  · intro x y h
    apply (distinguish ..).mpr; intro k
    rw [← e,← e (y++k),(distinguish ..).mp h k]
  · intro a b h
    apply (operation ..).mpr; intro x k
    rw [← e,← e (x++b::k),(operation ..).mp h x k]

#print axioms lower
end Z3

namespace Z3
-- Histories may have a different vocabulary from future operations.
variable {H I O S : Type}
theorem upgrade (old : H → S) (interpret : H → List I) (g : List I → O) :
    Factors (fun h => save g (interpret h)) old ↔
    ∀ x y, old x = old y → ∀ k, g (interpret x ++ k) = g (interpret y ++ k) := by
  letI : Nonempty (State g) := ⟨save g []⟩
  rw [total_iff]
  simp only [Keeps,distinguish]

theorem migrate (old : List I → S) (g : List I → O) :
    Factors (save g) old ↔
    ∀ x y, old x = old y → ∀ k, g (x++k) = g (y++k) := upgrade old id g

#print axioms upgrade
end Z3

namespace Z3
variable {I S O J : Type}

-- Check a proposed pair of encodings without assuming a transition function.
theorem implementable (f : List I → O) (mem : List I → S) (op : I → J) :
    Nonempty (Machine f mem op) ↔
    (∀ x y, mem x = mem y → f x = f y) ∧
    (∀ x y a b, mem x = mem y → op a = op b → mem (x++[a]) = mem (y++[b])) := by
  constructor
  · rintro ⟨m⟩
    exact ⟨fun x y e => by rw [← m.correct,← m.correct y,e],
      fun x y a b e u => by rw [← m.update,← m.update y b,e,u]⟩
  · rintro ⟨obs,stable⟩
    letI : Nonempty O := ⟨f []⟩
    letI : Nonempty S := ⟨mem []⟩
    obtain ⟨out,r⟩ := (total_iff mem f).mpr obs
    obtain ⟨step,u⟩ := (total_iff (fun p : List I × I => (op p.2,mem p.1))
      (fun p => mem (p.1++[p.2]))).mpr (fun x y e =>
        stable _ _ _ _ (congrArg Prod.snd e) (congrArg Prod.fst e))
    exact ⟨⟨fun a s => step (a,s),out,fun h a => u (h,a),r⟩⟩
#print axioms implementable
end Z3
