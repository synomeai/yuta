import research.WorldHistory
namespace Z4
variable {I O : Type} {n m p q : Nat}

-- A word acts in execution order. The rightmost operation runs last.
def run (f : List I → O) (w : List I) (s : Z3.State f) :=
  w.foldl (fun z a => Z3.act f a z) s

theorem sequence (f : List I → O) (u v : List I) :
    run f (u++v) = run f v ∘ run f u := by
  funext s; exact List.foldl_append

theorem residual (f : List I → O) (h w : List I) :
    run f w (Z3.save f h) = Z3.save f (h++w) :=
  Z3.simulate (Z3.canonical f) h w

theorem contextual (f : List I → O) (u v : List I) :
    run f u = run f v ↔ ∀ h k, f (h++u++k) = f (h++v++k) := by
  constructor
  · intro e h
    apply (Z3.distinguish ..).mp
    rw [← residual,← residual f h v,e]
  · intro h
    funext s
    obtain ⟨_,x,rfl⟩ := s
    change run f u (Z3.save f x) = run f v (Z3.save f x)
    rw [residual,residual]
    exact (Z3.distinguish ..).mpr (h x)

-- Expanding each instruction by a word is the unique concatenation-preserving
-- operation that implements those single-instruction expansions.
theorem expand {J : Type} (s : I → List J) (f : List I → List J)
    (nil : f [] = []) (one : ∀ i, f [i] = s i)
    (cat : ∀ u v, f (u++v) = f u ++ f v) : f = fun w => w.flatMap s := by
  funext w
  induction w with
  | nil => exact nil
  | cons i w ih => exact (cat [i] w).trans (by rw [one,ih]; rfl)

abbrev Wire (T : Nat → Type) (n m : Nat) := Fin n → T m
def row {T : Nat → Type} (x : T m) : Wire T 1 m := fun _ => x

structure Plug (T : Nat → Type) where
  var : {n : Nat} → Fin n → T n
  fill : {n m : Nat} → Wire T n m → T n → T m
  lookup : ∀ {n m} (s : Wire T n m) i, fill s (var i) = s i
  keep : ∀ {n} (x : T n), fill var x = x
  nested : ∀ {n m p} (s : Wire T n m) (t : Wire T m p) x,
    fill t (fill s x) = fill (fill t ∘ s) x

structure Network (T : Nat → Type) where
  unit : {n : Nat} → Wire T n n
  link : {n m p : Nat} → Wire T n m → Wire T m p → Wire T n p
  left : ∀ {n m} (s : Wire T n m), link unit s = s
  right : ∀ {n m} (s : Wire T n m), link s unit = s
  assoc : ∀ {n m p q} (s : Wire T n m) (t : Wire T m p) (u : Wire T p q),
    link (link s t) u = link s (link t u)
  select : ∀ {n m} (s : Wire T n m) i, link (row (unit i)) s = row (s i)

variable {T : Nat → Type}
def network (P : Plug T) : Network T where
  unit := P.var
  link s t := P.fill t ∘ s
  left _ := funext fun i => P.lookup _ i
  right _ := funext fun _ => P.keep _
  assoc _ t u := funext fun _ => P.nested t u _
  select s i := funext fun _ => P.lookup s i

def insert (N : Network T) (s : Wire T n m) (x : T n) := N.link (row x) s 0

theorem coordinate (N : Network T) (s : Wire T n m) (t : Wire T m p) :
    N.link s t = insert N t ∘ s := by
  funext i
  have h := N.assoc (row (N.unit i)) s t
  rw [N.select,N.select] at h
  exact (congrFun h 0).symm

def plug (N : Network T) : Plug T where
  var := N.unit
  fill := insert N
  lookup s i := congrFun (N.select s i) 0
  keep x := congrFun (N.right (row x)) 0
  nested s t x := by
    rw [← coordinate N s t]
    have h := N.assoc (row x) s t
    rw [coordinate N (row x) s] at h
    exact congrFun h 0

theorem recoverPlug (P : Plug T) : plug (network P) = P := by cases P; rfl
theorem recoverNetwork (N : Network T) : network (plug N) = N := by
  have h : @N.link = @(network (plug N)).link := by
    funext n m p s t; exact coordinate N s t
  cases N
  simp only [network,plug] at h ⊢
  congr
  exact h.symm

-- Composition and identities can exist while contraction is impossible.
def exclusive (s : Fin n → Fin m) := Function.Injective s
theorem closed {s : Fin n → Fin m} {t : Fin m → Fin p}
    (a : exclusive s) (b : exclusive t) : exclusive (t ∘ s) := Function.Injective.comp b a
theorem missing : ¬ ∃ s : Fin 2 → Fin 1, exclusive s := by
  rintro ⟨s,h⟩
  have e : (0 : Fin 2) = 1 := h (Subsingleton.elim _ _)
  contradiction

#print axioms recoverPlug
#print axioms recoverNetwork
end Z4

namespace Z4
variable {I J O P : Type}

-- Compiling words factors through the source action exactly when no
-- source-equivalent pair can be separated by a target context.
theorem descent (f : List I → O) (g : List J → P) (s : I → List J) :
    (∃ F : (Z3.State f → Z3.State f) → (Z3.State g → Z3.State g),
      ∀ w, F (run f w) = run g (w.flatMap s)) ↔
    ∀ u v, (∀ h k, f (h++u++k) = f (h++v++k)) →
      ∀ h k, g (h++u.flatMap s++k) = g (h++v.flatMap s++k) := by
  constructor
  · rintro ⟨F,h⟩ u v e
    apply (contextual ..).mp
    rw [← h,← h,(contextual ..).mpr e]
  · intro h
    classical
    refine ⟨fun a => if e : ∃ w, run f w = a then
      run g (e.choose.flatMap s) else id, ?_⟩
    intro w
    have e : ∃ v, run f v = run f w := ⟨w,rfl⟩
    simp only [dite_eq_left e]
    exact (contextual ..).mpr (h _ _ ((contextual ..).mp e.choose_spec))
end Z4
