import Init

-- Adapt the reachable residual construction of foundations/drafts/YutaR2.
-- Compare operation encodings as well as histories. No external states in the carrier.
namespace Z3
variable {I O S J : Type}

def future (f : List I → O) (h k : List I) := f (h ++ k)
def State (f : List I → O) := {r : List I → O // ∃ h, future f h = r}
def save (f : List I → O) (h : List I) : State f := ⟨future f h,h,rfl⟩
def read {f : List I → O} (s : State f) := s.val []
def act (f : List I → O) (a : I) (s : State f) : State f :=
  ⟨fun k => s.val (a::k),by
    obtain ⟨h,e⟩ := s.property
    exact ⟨h++[a],by rw [← e]; funext k; simp [future]⟩⟩

theorem next (f : List I → O) (h : List I) (a : I) :
    act f a (save f h) = save f (h++[a]) := by
  apply Subtype.ext; funext k; simp [act,save,future]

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
  correct h := by simp [read,save,future]

variable {f : List I → O} {mem : List I → S} {op : I → J}

theorem simulate (m : Machine f mem op) (h k : List I) :
    k.foldl (fun s a => m.step (op a) s) (mem h) = mem (h++k) := by
  induction k generalizing h with
  | nil => simp
  | cons a k ih => simp only [List.foldl_cons,m.update,ih]; simp

theorem lower (m : Machine f mem op) :
    (∀ h g, mem h = mem g → save f h = save f g) ∧
    (∀ a b, op a = op b → act f a = act f b) := by
  have hst : ∀ h g, mem h = mem g → save f h = save f g := by
    intro h g e
    apply (distinguish ..).mpr
    intro k
    rw [← m.correct,← m.correct (g++k),← simulate m,← simulate m g,e]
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
    (∃ d : S → State g, ∀ h, d (old h) = save g (interpret h)) ↔
    ∀ x y, old x = old y → ∀ k, g (interpret x ++ k) = g (interpret y ++ k) := by
  constructor
  · rintro ⟨d,e⟩ x y eq
    exact (distinguish ..).mp (by rw [← e,← e y,eq])
  · intro h
    have each (s : S) : ∃ t : State g, ∀ x, old x = s → t = save g (interpret x) := by
      by_cases seen : ∃ y, old y = s
      · obtain ⟨y,e⟩ := seen
        exact ⟨save g (interpret y),fun x p => (distinguish ..).mpr (h y x (e.trans p.symm))⟩
      exact ⟨save g [],fun x p => (seen ⟨x,p⟩).elim⟩
    obtain ⟨d,e⟩ := Classical.axiomOfChoice each
    exact ⟨d,fun x => e _ x rfl⟩
theorem migrate (old : List I → S) (g : List I → O) :
    (∃ d : S → State g, ∀ h, d (old h) = save g h) ↔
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
    have factor {X Y Z : Type} (key : X → Y) (target : X → Z) (d : Z)
        (h : ∀ x y, key x = key y → target x = target y) :
        ∃ g : Y → Z, ∀ x, g (key x) = target x := by
      have each (y : Y) : ∃ z, ∀ x, key x = y → z = target x := by
        by_cases has : ∃ x, key x = y
        · obtain ⟨x,p⟩ := has
          exact ⟨target x,fun x' q => h _ _ (p.trans q.symm)⟩
        exact ⟨d,fun x p => (has ⟨x,p⟩).elim⟩
      obtain ⟨g,k⟩ := Classical.axiomOfChoice each
      exact ⟨g,fun x => k _ x rfl⟩
    obtain ⟨out,r⟩ := factor mem f (f []) obs
    obtain ⟨step,u⟩ := factor (fun p : List I × I => (op p.2,mem p.1))
      (fun p => mem (p.1++[p.2])) (mem []) (fun x y e =>
        stable _ _ _ _ (congrArg Prod.snd e) (congrArg Prod.fst e))
    exact ⟨⟨fun a s => step (a,s),out,fun h a => u (h,a),r⟩⟩
#print axioms implementable
end Z3
