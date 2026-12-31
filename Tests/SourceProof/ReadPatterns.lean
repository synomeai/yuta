import Tests.SourceProof.Preservation

/-! The output bindings of a pattern are observed at their types.
The expression returned by reaching a pair may contain a different
representative of a function in a component. -/
namespace Surface.Reread.Judgement
open Yuta.Term Yuta.Metatheory
open Meaning (evalAt)

def Semantic (D : Language) (Φ : Equations) (Γ : Context) (e : Syn) (t a : Expr) :=
  ∀ all home, Result D all home Φ Γ e t a

variable {D : Language} {Φ : Equations} {Γ Δ Θ : Context} {p : Pos} {q : Pat}
    {x y t a u b : Expr} {e f : Syn} {out : Option Context}

/-- Demand only the behaviour that the continuation can observe. -/
def MatchAt (D : Language) (Φ : Equations) (q : Pat) (x a : Expr) (out : Option Context) :=
  ∀ {all K w}, TrueAt Φ → Relates D all K w x a → Fits D all K (Meaning.fits q w) out

def ObserveAt (D : Language) (Φ : Equations) (x y a : Expr) :=
  ∀ {all K w}, TrueAt Φ → Relates D all K w x a → Relates D all K w y a

theorem Pattern.observed (pat : Pattern D Φ q y a out) (step : ObserveAt D Φ x y a) :
    MatchAt D Φ q x a out :=
  fun ok h => pat.sound ok (step ok h)

theorem MatchAt.direct (pat : Pattern D Φ q x a out) : MatchAt D Φ q x a out :=
  pat.observed fun _ h => h

theorem MatchAt.move (pat : MatchAt D Φ q y a out) (step : ObserveAt D Φ x y a) :
    MatchAt D Φ q x a out :=
  fun ok h => pat ok (step ok h)

theorem ObserveAt.equal (eq : Equal Φ x y) : ObserveAt D Φ x y a :=
  fun ok h => At.conv h (eq.sound ok).symm (.refl _)

theorem ObserveAt.trans (p : ObserveAt D Φ x y a) (r : ObserveAt D Φ y u a) :
    ObserveAt D Φ x u a := fun ok h => r ok (p ok h)

/-- Source substitution for a successful let-pattern. -/
theorem Semantic.bind {mode ann} (first : Semantic D Φ Γ e x a)
    (pat : MatchAt D Φ q x a (some Δ)) (body : Semantic D Φ (Δ ++ Γ) f t b) :
    Semantic D Φ Γ (.bind p mode q ann e f) t b := by
  intro all home n k ρ w ok g env ev
  cases n with
  | zero => cases ev
  | succ n =>
    rw [evalAt.eq_def] at ev
    obtain ⟨val,ex,q⟩ := Option.bind_eq_some_iff.mp ev
    obtain ⟨xs,fit,eb⟩ := Option.bind_eq_some_iff.mp q
    have le := stepCost k n
    obtain ⟨vs,h,j⟩ := pat ok (first all home ok (g.down le) (env.down le) ex)
    cases fit.symm.trans h
    have sm := Nat.le_trans (Nat.le_add_right _ _) le
    exact body all home ok (g.down sm) (j.append (env.down sm)) eb

inductive Selects (D : Language) (Φ : Equations) (x a : Expr) :
    List (Pat × Syn) → Context → Syn → Prop where
  | hit {q Δ f alts} : MatchAt D Φ q x a (some Δ) → Selects D Φ x a ((q,f)::alts) Δ f
  | skip {q Δ e f alts} : MatchAt D Φ q x a none → Selects D Φ x a alts Δ f →
      Selects D Φ x a ((q,e)::alts) Δ f

theorem Selects.sound {alts all K w} (h : Selects D Φ x a alts Δ f)
    (ok : TrueAt Φ) (value : Relates D all K w x a) :
    ∃ xs, Meaning.choose alts w = some (xs,f) ∧ Values D all K xs Δ := by
  unfold Meaning.choose
  induction h with
  | hit pat =>
    obtain ⟨_,p,v⟩ := pat ok value
    exact ⟨_,by simp only [List.findSome?_cons,p,Option.map_some],v⟩
  | skip pat _ ih =>
    have p := pat ok value
    change Meaning.fits _ w = none at p
    simpa only [List.findSome?_cons,p,Option.map_none] using ih

theorem Semantic.casesOf {alts eq} (first : Semantic D Φ Γ e x a)
    (arm : Selects D Φ x a alts Δ f) (same : Equation D eq Θ)
    (body : Semantic D Φ (Δ ++ Θ ++ Γ) f t b) :
    Semantic D Φ Γ (.cases p e eq alts) t b := by
  intro all home n k ρ w ok g env ev
  cases n with
  | zero => cases ev
  | succ n =>
    rw [evalAt.eq_def] at ev
    obtain ⟨val,ex,q⟩ := Option.bind_eq_some_iff.mp ev
    obtain ⟨⟨xs,src⟩,fit,eb⟩ := Option.bind_eq_some_iff.mp q
    have le := stepCost k n
    obtain ⟨vs,h,j⟩ := arm.sound ok (first all home ok (g.down le) (env.down le) ex)
    cases fit.symm.trans h
    have sm := Nat.le_trans (Nat.le_add_right _ _) le
    exact body all home ok (g.down sm) ((j.append same.sound).append (env.down sm)) eb

#print axioms Pattern.observed
#print axioms Semantic.bind
#print axioms Semantic.casesOf

/-- If a binding discards its value the source computation supplies its
success. No representative for the discarded expression is required. -/
theorem Semantic.discard {mode ann pos} (body : Semantic D Φ Γ f t b) :
    Semantic D Φ Γ (.bind p mode (.wild pos) ann e f) t b := by
  intro all home n k ρ w ok g env ev
  cases n with
  | zero => cases ev
  | succ n =>
    rw [evalAt.eq_def] at ev
    obtain ⟨val,_,q⟩ := Option.bind_eq_some_iff.mp ev
    have le := Nat.add_le_add_left (costMono (Nat.le_succ n)) k
    apply body all home ok (g.down le) (env.down le)
    cases val <;> exact q
#print axioms Semantic.discard
end Surface.Reread.Judgement
