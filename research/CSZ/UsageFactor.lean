import research.CSZ.UsageTrace
namespace UsageTrace.Factor
open YutaCore YutaUsage OriginGrades
variable {S : Type}
-- S may include an absorbing failure. The first function is ghost, second live.
def run (G L : S → S) : Word 1 → S → S
  | [] => id
  | (_,b)::w => fun s => (if b then L else G) (run G L w s)

def canon (G L : S → S) (d : D) (s : S) :=
  match d.get 0,d.get 1 with
  | .none,_ => s
  | .once,.none => G s
  | .once,_ => L s
  | .many,.none => G (G s)
  | .many,.once => G (L s)
  | .many,.many => L (L s)

structure Laws (G L : S → S) : Prop where
  commute : ∀ s, L (G s) = G (L s)
  ghost : ∀ s, G (G (G s)) = G (G s)
  live : ∀ s, L (L (L s)) = L (L s)
  absorb : ∀ s, G (L (L s)) = L (L s)
  mixed : ∀ s, G (G (L s)) = G (L s)

theorem factor (G L : S → S) :
    (∃ f : D → S → S, ∀ w, run G L w = f (record w 0)) ↔ Laws G L := by
  constructor
  · rintro ⟨f,h⟩
    have eq (u v : Word 1) (e : record u 0 = record v 0) (s : S) :
        run G L u s = run G L v s := congrFun ((h u).trans ((congrArg f e).trans (h v).symm)) s
    let a : Fin 1 × Bool := (0,false)
    let b : Fin 1 × Bool := (0,true)
    constructor
    · exact eq [b,a] [a,b] (by apply Grade.ext; exact (by decide +revert))
    · exact eq [a,a,a] [a,a] (by apply Grade.ext; exact (by decide +revert))
    · exact eq [b,b,b] [b,b] (by apply Grade.ext; exact (by decide +revert))
    · exact eq [a,b,b] [b,b] (by apply Grade.ext; exact (by decide +revert))
    · exact eq [a,a,b] [a,b] (by apply Grade.ext; exact (by decide +revert))
  · intro h
    refine ⟨canon G L,?_⟩
    intro w
    induction w with
    | nil => rfl
    | cons e w ih =>
      obtain ⟨i,b⟩ := e
      have z : i = 0 := by omega
      subst i
      funext s
      rw [run,ih,record]
      dsimp only
      obtain ⟨j,e⟩ := covers (record w 0)
      rw [← e]
      have step : ∀ j : Fin 6, ∀ b : Bool,
          (if b then L else G) (canon G L (grade j) s) =
          canon G L (weight b * basis (0 : Fin 1) 0 + grade j) s := by
        intro k p
        have cases6 : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 := by omega
        rcases cases6 with rfl|rfl|rfl|rfl|rfl|rfl <;> cases p <;> first
          | rfl
          | exact h.commute s
          | exact h.ghost s
          | exact h.live s
          | exact h.absorb s
          | exact h.mixed s
          | exact (h.commute (G s)).trans ((congrArg G (h.commute s)).trans (h.mixed s))
          | exact (h.commute (L s)).trans (h.absorb s)
      exact step j b
end UsageTrace.Factor

namespace UsageTrace.Factor
open YutaCore YutaUsage
variable {S : Type}
theorem reversed (w : Word 1) : record w.reverse = record w := by
  induction w with
  | nil => rfl
  | cons e w ih =>
    rw [List.reverse_cons,concat,ih]
    funext i
    simp only [record]
    rw [Rig.ac (_ * _) 0,Rig.za,Rig.ac]

def forward (G L : S → S) (w : Word 1) (s : S) :=
  w.foldl (fun x e => if e.2 then L x else G x) s
theorem reverseRun (G L : S → S) (w : Word 1) :
    forward G L w.reverse = run G L w := by
  induction w with
  | nil => rfl
  | cons e w ih =>
    funext s
    obtain ⟨i,b⟩ := e
    rw [run,← ih]
    cases b <;> simp [forward,List.foldl_append]

theorem forwardFactor (G L : S → S) :
    (∃ f : D → S → S, ∀ w, forward G L w = f (record w 0)) ↔ Laws G L := by
  rw [← factor]
  constructor
  · rintro ⟨f,h⟩
    exact ⟨f,fun w => by rw [← reverseRun,h,reversed]⟩
  · rintro ⟨f,h⟩
    refine ⟨f,fun w => ?_⟩
    simpa only [← reverseRun,List.reverse_reverse,reversed] using h w.reverse
#print axioms forwardFactor
end UsageTrace.Factor
