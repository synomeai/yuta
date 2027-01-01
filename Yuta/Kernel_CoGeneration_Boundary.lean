import Yuta.Kernel_CoGeneration_Replace

namespace CoGeneration.Kernel.Replace
open CompositionOrigin.Incidence

/-- The change in price caused by replacing one free name. -/
def uses : Expr → Nat → Nat
  | .empty, _ => 0
  | .var j, i => if j = i then 1 else 0
  | .push _ x, i => uses x i
  | .cat x y, i => uses x i + uses y i
  | .bind x y, i => uses x i + uses y (i+1)

theorem delta (x : Expr) (d e : Input) (i k : Nat)
    (h : ∀ j, e j = ((d j).1,(d j).2 + if j = i then k else 0)) :
    eval x e = ((eval x d).1,(eval x d).2 + uses x i * k) := by
  induction x generalizing i d e with
  | empty => simp [eval,val,uses]
  | var j =>
    rw [eval,h,eval,uses]
    split <;> simp
  | push b x u =>
    simp [eval,uses,u _ _ i h]
    omega
  | cat x y u v =>
    simp [eval,uses,u _ _ i h,v _ _ i h,Nat.add_mul]
    omega
  | bind x y u v =>
    have a := u _ _ i h
    have b := v (extend (eval x d).1 d) (extend (eval x d).1 e) (i+1) (by
      intro j
      cases j with
      | zero => rfl
      | succ j => simpa only [extend,cons,Nat.succ.injEq] using h j)
    simp only [eval,a,b,uses,Nat.add_mul,Prod.mk.injEq,true_and]
    omega

def inline (x y : Expr) := sub y (cons x Expr.var)

theorem price (x y : Expr) (d : Input) :
    let a := eval x d
    let b := eval y (extend a.1 d)
    eval (inline x y) d = (b.1,b.2 + uses y 0 * a.2) := by
  unfold inline
  rw [evalSub]
  apply delta
  intro j
  cases j with
  | zero => simp [route,cons,extend,val]
  | succ j => simp [route,cons,extend,eval]

/-- A universal observation criterion for let-inlining, including zero uses. -/
theorem inlineIff (x y : Expr) :
    le ok (.bind x y) (inline x y) ↔
    uses y 0 = 1 ∨ ∀ d, (eval x d).2 = 0 := by
  rw [exactObs]
  have eq (d : Input) : eval (.bind x y) d = eval (inline x y) d ↔
      (eval x d).2 = uses y 0 * (eval x d).2 := by
    simp only [eval,price,Prod.mk.injEq,true_and]
    omega
  constructor
  · intro h
    by_cases b : uses y 0 = 1
    · exact .inl b
    · right
      intro d
      apply Classical.byContradiction
      intro e
      apply b
      apply Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero e)
      rw [Nat.one_mul]
      exact ((eq d).mp (congrFun h d)).symm
  · intro h
    funext d
    rw [eq]
    cases h with
    | inl a => simp [a]
    | inr a => simp [a d]

def bit : Expr := .push true .empty
def twice : Expr := .cat (.var 0) (.var 0)

theorem shareGap :
    infer [] (.bind bit twice) = some (2,1) ∧
    infer [] (inline bit twice) = some (2,2) ∧
    run [] (.bind bit twice) 1 = some ([true,true],0) ∧
    run [] (inline bit twice) 1 = none := by decide

/-- Same signature and binder name, but failing to shift the old image
changes the result even when the length and price are unchanged. -/
theorem capture :
    let t := Expr.bind bit (.var 1)
    let s := fun _ : Nat => Expr.var 0
    let bad := walk id (.var 0) id t s
    infer [1] (sub t s) = some (1,1) ∧ infer [1] bad = some (1,1) ∧
    run [[false]] (sub t s) 1 = some ([false],0) ∧
    run [[false]] bad 1 = some ([true],0) := by decide

/-- Passing a free name at zero price cannot reveal its latent demand. -/
theorem openGap :
    let x := Expr.var 0
    let y := Expr.bind x (.cat .empty (.var 0))
    let z := Expr.bind x (.var 1)
    (∀ d, (d 0).2 = 0 → eval y d = eval z d) ∧ ¬ le ok y z := by
  dsimp only
  constructor
  · intro d h
    simp [eval,extend,cons,h,val]
  · intro h
    have e := congrFun ((exactObs ..).mp h) (fun _ => ([],1))
    contradiction

end CoGeneration.Kernel.Replace

namespace CoGeneration.Observation
open CompositionOrigin.Incidence
variable {I : Type} {S : Sig I} {i : I}

/-- Only the two queried trees need exact costs. -/
theorem budgetOrder (b : Alg S Amount) (x y : Tree S i)
    (hx : ∀ r, holds (fits b) x r → fold b i x ≤ r)
    (hy : ∀ r, holds (fits b) y r → fold b i y ≤ r) :
    le (holds (fits b)) x y ↔ fold b i y ≤ fold b i x :=
  ⟨fun h => hy _ (h _ ⟨allocate b _ x _ (Nat.le_refl _)⟩),
    fun h r e => ⟨allocate b _ y r (Nat.le_trans h (hx r e))⟩⟩

/-- Natural budgets are nested even if the fold overestimates the minimum.
Search downwards from any feasible budget for the candidate. -/
theorem budgetClosure (b : Alg S Amount) (P : Tree S i → Prop)
    (inh : ∃ t, P t) : cl (holds (fits b)) P = up (holds (fits b)) P := by
  funext y
  apply propext
  refine ⟨fun h => ?_,lower _ _ _⟩
  suffices ∀ n, holds (fits b) y n → up (holds (fits b)) P y from
    this _ ⟨allocate b _ y _ (Nat.le_refl _)⟩
  intro n
  induction n with
  | zero =>
    intro ok
    obtain ⟨x,k⟩ := inh
    exact ⟨x,k,fun _ _ => raiseBudget b y ok (Nat.zero_le _)⟩
  | succ n ih =>
    intro ok
    by_cases prev : holds (fits b) y n
    · exact ih prev
    apply Classical.byContradiction
    intro no
    apply prev
    apply h n
    intro x k
    apply Classical.byContradiction
    intro bad
    exact no ⟨x,k,fun r a => raiseBudget b y ok
      (Nat.lt_of_not_ge fun e => bad (raiseBudget b x a e))⟩

namespace Fork
/-- Each leaf accepts one colour. A unary wrapper can fund either of two
colours. This disjunction is invisible to pointwise replacement alone. -/
inductive Shape where
  | leaf (c : Fin 3)
  | wrap

abbrev arity : Shape → Type
  | .leaf _ => Empty
  | .wrap => Unit

abbrev lang : Sig Unit := ⟨fun _ => Shape,fun _ a => arity a,fun _ _ _ => ()⟩
abbrev T := Tree lang ()
def atom (c : Fin 3) : T := .node (.leaf c) (fun p => nomatch p)
def wrap (x : T) : T := .node .wrap (fun _ => x)

def law : Law lang (fun _ => Fin 3)
  | _, .leaf c, r, _ => c = r
  | _, .wrap, _, u => u () ≠ 2

abbrev ok : T → Fin 3 → Prop := holds law

theorem atomIff (i j : Fin 3) : ok (atom i) j ↔ i = j := by
  rw [ok,atom,localIff]
  exact ⟨fun ⟨_,h,_⟩ => h,fun h => ⟨(fun p => nomatch p),h,(fun p => nomatch p)⟩⟩

theorem wrapped (i j : Fin 3) : ok (wrap (atom i)) j ↔ i ≠ 2 := by
  rw [ok,wrap,localIff]
  constructor
  · rintro ⟨u,h,k⟩
    exact ((atomIff i _).mp (k ())).symm ▸ (show u () ≠ 2 from h)
  · exact fun h => ⟨fun _ => i,h,fun _ => (atomIff ..).mpr rfl⟩

theorem gap : Mono ok ok wrap ∧ ¬ Continuous ok ok wrap := by
  refine ⟨fun x y h => node law Shape.wrap (fun _ => x) (fun _ => y) (fun _ => h),?_⟩
  intro h
  apply (wrapped 2 0).mp
  · apply (continuity ok ok wrap).mp h 0
    intro c k
    have f (i : Fin 3) (a : i ≠ 2) : i = c :=
      (atomIff ..).mp (k _ ((wrapped i 0).mpr a))
    exact False.elim ((by decide : (0 : Fin 3) ≠ 1)
      ((f 0 (by decide)).trans (f 1 (by decide)).symm))
  · rfl

end Fork
end CoGeneration.Observation

namespace CoGeneration.Kernel.Replace
open CompositionOrigin.Incidence

/-- At length zero, a client can vary the price but cannot supply a bit.
Thus equality for typed experiments is strictly coarser than raw testing. -/
theorem lengthGap :
    let x := Expr.var 0
    let y := Expr.bind x .empty
    Valid (.vec [0] x 0) 0 ∧ Valid (.vec [0] y 0) 0 ∧
    passes [0] x = passes [0] y ∧ ¬ le ok x y := by
  let x := Expr.var 0
  let y := Expr.bind x .empty
  refine ⟨(checking ..).mpr rfl,(checking ..).mpr rfl,?_,?_⟩
  · obtain ⟨t⟩ := build [0] x 0 0 rfl
    obtain ⟨u⟩ := build [0] y 0 0 rfl
    funext c
    apply propext
    change passes [0] x c ↔ passes [0] y c
    rw [operational t,operational u]
    let a := route c.inst (input c.target c.env)
    have z : (a 0).1.length = 0 := (fundamental t c.valid c.env 0 (fun _ _ => True)).2.1
    have l := List.eq_nil_of_length_eq_zero z
    have h : eval x a = eval y a := by simp [x,y,eval,val]; exact Prod.ext l rfl
    simp only [ok,abstractTest,show route c.inst (input c.target c.env) = a from rfl,h]
  · intro h
    have e := congrFun ((exactObs ..).mp h) (fun _ => ([true],0))
    contradiction

end CoGeneration.Kernel.Replace
