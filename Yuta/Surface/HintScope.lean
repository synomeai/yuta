import Yuta.Surface.Meets

/-! Substituting the slots cannot introduce a new reserved name. -/
namespace Surface.Reread.Hints
open Yuta.Term Yuta.Metatheory

private theorem ordinary {k : String} (h : k.startsWith "$" = false) : Plain k := by
  rw [String.startsWith_string_eq_false_iff] at h
  constructor <;> intro n e <;> apply h <;> subst k
  · exact ⟨(toString n).toList, by simp [freshName]⟩
  · exact ⟨"part".toList ++ (toString n).toList, by simp [partName]⟩

private theorem restrict (n : Nat) (t : Expr) : ∀ d,
    Yuta.Metatheory.mentions (·.startsWith "$") t = false → In Plain (n+d) (mapVars (restrictVars n) d t) := by
  induction t using Expr.rec (motive_2 := fun ts => ∀ d,
      (ts.map (Yuta.Metatheory.mentions (·.startsWith "$"))).any id = false →
      Ins Plain (n+d) (ts.map (mapVars (restrictVars n) d))) with
  | nil => trivial
  | univ => intros; rw [mapVars]; trivial
  | global => intro d h; rw [mapVars]; exact ordinary (by simpa [Yuta.Metatheory.mentions] using h)
  | var i =>
    intro d _
    rw [mapVars]
    split
    · change i < n+d; omega
    · unfold restrictVars; split
      · change i-d+d < n+d; omega
      · trivial
  | cons _ _ a b =>
    rename_i d h
    simp only [List.map_cons,List.any_cons,id,Bool.or_eq_false_iff] at h
    exact ⟨a _ h.1,b _ h.2⟩
  | pi _ _ _ _ a b | lam _ _ _ _ a b | sigma _ _ _ _ a b =>
    intro d h; simp only [Yuta.Metatheory.mentions,Bool.or_eq_false_iff] at h
    simp only [mapVars,In]; exact ⟨a d h.1,b (d+1) h.2⟩
  | app _ _ a b =>
    intro d h; simp only [Yuta.Metatheory.mentions,Bool.or_eq_false_iff] at h
    simp only [mapVars,In]; exact ⟨a d h.1,b d h.2⟩
  | split _ _ _ a b c =>
    intro d h; simp only [Yuta.Metatheory.mentions,Bool.or_eq_false_iff] at h
    simp only [mapVars,In]; exact ⟨a d h.1.1,b (d+1) h.1.2,c (d+2) h.2⟩
  | pack _ _ _ a b c | elim _ _ _ _ _ a b c =>
    intro d h; simp only [Yuta.Metatheory.mentions,Bool.or_eq_false_iff] at h
    simp only [mapVars,In]; exact ⟨a _ h.1.1,b _ h.1.2,c _ h.2⟩
  | fam _ _ a | intro _ _ _ a =>
    intro d h; simp only [Yuta.Metatheory.mentions] at h
    simp only [mapVars,In]; exact a d h

private theorem bounded {n t} (fix : fixedAt n t = true)
    (no : anyGlobal (·.startsWith "$") t = false) : In Plain n t := by
  have r := restrict n t 0 no
  rw [show mapVars (restrictVars n) 0 t = t from eq_of_beq fix] at r
  exact r

theorem mapMValues {α β ε} {xs : List α} {f : α → Except ε β} {ys}
    (ok : xs.mapM f = .ok ys) : xs.map f = ys.map Except.ok := by
  induction xs generalizing ys with
  | nil => cases ok; rfl
  | cons x xs ih =>
    rw [List.mapM_cons] at ok
    cases a : f x <;> rw [a] at ok
    · cases ok
    cases b : xs.mapM f <;> simp only [Bind.bind,Except.bind,b] at ok <;> cases ok
    simp only [List.map_cons,a,ih b]

private theorem mappedIn {α L} {xs : List α} {f : α → E Expr} {ys : List Expr}
    (live : ∀ x y, f x = .ok y → In L 0 y) (pairs : xs.map f = ys.map Except.ok) :
    Ins L 0 ys := by
  apply Ins.of
  intro y member
  have hit := List.mem_map_of_mem (f := Except.ok (ε := String)) member
  rw [← pairs] at hit
  obtain ⟨x,_,hx⟩ := List.mem_map.mp hit
  exact live x y hx

private theorem lookupMem {α : Type} {k : String} {x : α} :
    ∀ {xs : List (String × α)}, xs.lookup k = some x → (k,x) ∈ xs
  | [],h => by cases h
  | (j,y)::xs,h => by
    rw [List.lookup_cons] at h
    split at h
    · rename_i e; cases h; cases eq_of_beq e; exact .head _
    · exact .tail _ (lookupMem h)

theorem prepare_live {L v c h t a} (m : Made L v c) (q : prepare v c h = .ok (t,a)) :
    In L 0 t ∧ In L 0 a := by
  unfold prepare at q
  dsimp only at q
  split at q
  · rename_i pass
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at pass
    obtain ⟨ys,ok,end_⟩ := bindOK.mp q
    cases end_
    have good := mapMValues ok
    have size := congrArg List.length good
    simp only [List.length_map,List.length_zipIdx] at size
    have clean := mappedIn (L := L) (pairs := good) (by
      rintro ⟨slot,i⟩ y eq
      dsimp only at eq
      split at eq
      · cases eq; trivial
      · split at eq
        · split at eq
          · rename_i name u ty lookup
            exact settleIn' (fun k t j => (m.known.defs k t j).2.mono m.plain)
              m.prepared.scoped eq (m.vars _ (lookupMem lookup)).1
          · cases eq
        · cases eq)
    exact ⟨In.subst (by rw [Nat.zero_add,← size]; exact
        (bounded pass.1.1.1 pass.1.2).mono m.plain) clean,
      In.subst (by rw [Nat.zero_add,← size]; exact
        (bounded pass.1.1.2 pass.2).mono m.plain) clean⟩
  · cases q

#print axioms prepare_live
end Surface.Reread.Hints
