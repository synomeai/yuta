import research.UK3.Abstraction

/-! Two implementations of a hidden type give every client the same answer, if
one relation between their values is kept by all operations. The client is
checked once, while the type is hidden. -/
namespace UK3.Many
open UK2 Expr

variable {ι : Type}

/-! ### Filling a hidden type -/

/-- A term without its annotations. -/
def erase : Expr → Expr := @bare Unit ⟨fun _ => .global,fun _ _ _ => runGlobal ..⟩ ()

theorem eraseClosed {c : Expr} (h : ∀ s, run s c = c) (s : Sub) : run s (erase c) = erase c := by
  let z : Sub := fun _ => .univ 0
  letI : Sides Unit := ⟨fun _ => .global,fun _ _ _ => runGlobal ..⟩
  have e : run z (erase c) = erase c := by
    have := bareRun (i := ()) z c
    rw [h,show bare () ∘ z = z from funext fun _ => by simp [z,bare]] at this
    exact this.symm
  rw [← e,runRun,show run s ∘ z = z from funext fun _ => by simp [z]]

/-- The code of each side. The names in `types` are hidden constants. -/
abbrev sides (θ : ι → SigMap) (cl : ∀ i, (θ i).Closed) (types : String → Bool) : Sides ι where
  code i key := if types key then .global key else erase ((θ i).glob key)
  closed i key s := by
    split
    · exact runGlobal ..
    · exact eraseClosed (cl i key) s

/-- What a side puts in the place of the hidden types alone. -/
def SigMap.types (θ : SigMap) (types : String → Bool) : SigMap :=
  ⟨θ.fam,fun key => if types key then erase (θ.glob key) else .global key⟩

variable (θ : ι → SigMap) (cl : ∀ i, (θ i).Closed) (types : String → Bool)

include cl in
theorem typesClosed (i : ι) : (SigMap.types (θ i) types).Closed := by
  intro key s
  simp only [SigMap.types]
  split
  · exact eraseClosed (cl i key) s
  · exact runGlobal ..

/-- Filling a client is filling in the operations first and the types after. -/
theorem inTwoSteps (i : ι) (free : ∀ key, types key = false →
      (SigMap.types (θ i) types).act (erase ((θ i).glob key)) = erase ((θ i).glob key)) (t : Expr) :
    letI := sides θ cl types
    erase ((θ i).act t) = (SigMap.types (θ i) types).act (bare i t) := by
  letI := sides θ cl types
  induction t using Expr.rec (motive_2 := fun xs => (xs.map (θ i).act).map erase =
      (xs.map (bare i)).map (SigMap.types (θ i) types).act) with
  | global key =>
    simp only [SigMap.act,bare]
    change erase ((θ i).glob key) = (SigMap.types (θ i) types).act (if types key then .global key else erase ((θ i).glob key))
    split
    · rename_i h; simp [SigMap.act,SigMap.types,h]
    · rename_i h; exact (free key (by simpa using h)).symm
  | nil => rfl
  | cons _ _ a b => simp only [List.map_cons,a,b]
  | _ => simp_all [SigMap.act,erase,bare,SigMap.types]

/-! ### First-order answers -/

/-- `key` is a public family of data that holds only such data. -/
def firstOrder (hides : String → Bool) : List (String × Bool × Family) → String → Bool
  | [],_ => false
  | (k,_,f)::fs,key => if key = k then !hides key && f.rows.all fun r => r.fields.all fun
      | .stored ⟨_,.fam k' _⟩ => firstOrder hides fs k'
      | .stored _ => false
      | .child .. => true
    else firstOrder hides fs key

theorem answers [Sides ι] [Inhabited ι] {g : Given ι} (gd : g.Good) {fs key xs t}
    (h : firstOrder g.hides fs key = true) (m : (model g fs).data key xs t) :
    Settled (fun k => !g.hides k) t := by
  induction fs generalizing key xs t with
  | nil => simp [firstOrder] at h
  | cons z fs ih =>
    obtain ⟨k,b,f⟩ := z
    simp only [firstOrder] at h
    simp only [model] at m
    split at h
    · subst k
      simp only [Bool.and_eq_true] at h
      have none : g.family key = none := by simpa [Given.hides] using h.1
      simp only [ite_true,none,Option.getD_none] at m
      refine Data.settled h.1 ?_ m
      intro r hr b hb s Q x hQ hx
      have := List.all_eq_true.mp (List.all_eq_true.mp h.2 r hr) _ hb
      obtain ⟨mode,ty⟩ := b
      cases ty with
      | fam k' ix =>
        have e := hQ.ofFam (modelGood gd fs) (key := k') (xs := ix.map (image s)) (.eq fun i => by simp [image])
        exact ih this (e.1 ▸ hx)
      | _ => simp at this
    · rename_i ne
      simp only [ne,ite_false] at m
      exact ih h m

theorem Datum.erase {ok v} (h : Datum ok v) : Many.erase v = v := by
  induction h with
  | intro _ _ ih =>
    simp only [Many.erase,bare] at ih ⊢
    rw [List.map_congr_left ih,List.map_id']

theorem Datum.fixed {ok v} {φ : SigMap} (same : ∀ k, ok k = true → φ.fam k = k) (h : Datum ok v) : φ.act v = v := by
  induction h with
  | intro k _ ih => simp only [SigMap.act,same _ k]; rw [List.map_congr_left ih,List.map_id']

theorem Datum.stuck {ok v u} (h : Datum ok v) (p : Par v u) : u = v := by
  have all : ∀ {xs ys : List Expr}, (∀ x ∈ xs, ∀ {u}, Par x u → u = x) → Pars xs ys → ys = xs := by
    intro xs ys ih p
    induction xs generalizing ys with
    | nil => cases p; rfl
    | cons x xs k =>
      cases p with
      | cons a b => rw [ih x (List.mem_cons_self ..) a,k (fun y m => ih y (List.mem_cons_of_mem _ m)) b]
  induction h generalizing u with
  | intro _ _ ih => cases p with
    | intro p => rw [all (fun x m _ q => ih x m q) p]

theorem Datum.stays {ok v u} (h : Datum ok v) (p : Star v u) : u = v := by
  induction p with
  | refl => rfl
  | cons a _ ih => cases h.stuck a; exact ih h

/-! ### The exchange -/

/-- **Interchange.** Let `g` give a relation for every hidden type, kept by the
operations of all sides (`ground`). Then a checked client with first-order
answers has one answer: whatever a side computes is that value. -/
theorem interchange [Inhabited ι] {d finished t key xs}
    (free : ∀ i key, types key = false →
      (SigMap.types (θ i) types).act (erase ((θ i).glob key)) = erase ((θ i).glob key)) :
    letI := sides θ cl types
    ∀ {g : Given ι}, g.Good → d.audit finished = .ok () → Hides g d.families →
      Grounded d (model g d.families) → (∀ i k, g.hides k = false → (θ i).fam k = k) →
      Judges d [] t (.fam key xs) → avoids g.hides t = true → firstOrder g.hides d.families key = true →
      ∃ v, Datum (fun k => !g.hides k) v ∧ (∀ i, Join (erase ((θ i).act t)) v) ∧
        ∀ i w ok, Datum ok w → Star ((θ i).act t) w → w = v := by
  letI := sides θ cl types
  intro g gd ok hid ground names j av first
  obtain ⟨P,p,m⟩ := abstraction gd ok hid ground j av
  have e := p.ofFam (modelGood gd d.families) (key := key) (xs := xs.map fun x _ => x) (.eq fun i => by simp [Function.comp_def])
  obtain ⟨v,dv,h⟩ := answers gd first (e.1 ▸ m)
  have here : ∀ i, Join (erase ((θ i).act t)) v := by
    intro i
    rw [inTwoSteps θ cl types i (free i)]
    have := SigMap.join (typesClosed θ cl types i) (h i)
    rwa [dv.fixed (φ := SigMap.types (θ i) types) fun k h => names i k (by simpa using h)] at this
  refine ⟨v,dv,here,fun i w ok dw r => ?_⟩
  letI : Sides Unit := ⟨fun _ => .global,fun _ _ _ => runGlobal ..⟩
  have s : Join (erase ((θ i).act t)) w := by
    have q : Join (erase ((θ i).act t)) (erase w) := bareJoin (i := ()) r.join
    rwa [dw.erase] at q
  obtain ⟨_,a,b⟩ := s.symm.trans (here i)
  exact (dw.stays a).symm.trans (dv.stays b)

#print axioms interchange
end UK3.Many
