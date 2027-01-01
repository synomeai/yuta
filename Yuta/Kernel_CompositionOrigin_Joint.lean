import Yuta.Kernel_CompositionOrigin_Vector
import Yuta.Kernel_CompositionOrigin_Capture

/-! One input and one captured address in the same heap. The vector
value/index are interpreted by Dependent. Its access effects are
compiled structurally into actual OpenCore terms, not cost labels. -/
namespace CompositionOrigin.Joint
open OpenCore Yuta.ResourceClients.Dependent
variable {a p n m : Nat} {h : H} {t : Term}

def trace : Term → T
  | .x => .act .spend (.var 0)
  | .nil | .bit _ => .unit
  | .ghost b => trace b
  | .cat b c => .pair (trace b) (trace c)

def env (a p : Nat) : Env := [.loc a,.loc p]
def closure (t : Term) (p : Nat) : V :=
  .clos (.letE (trace t) (.act .spend (.var 2))) [.loc p]

theorem upper {v j} (d : h a = some n) (e : Eval (env a p) h (trace t) v j) :
    cost t ≤ n ∧ j a = some (n - cost t) ∧ ∀ r, r ≠ a → j r = h r := by
  induction t generalizing h n v j with
  | nil | bit => cases e; simp [cost,d]
  | ghost _ ih => exact ih d e
  | x =>
    cases e with
    | act z l c =>
      cases z
      cases c
      simp [env] at *
      subst_vars
      simp_all [put,cost]
  | cat b c f g =>
    cases e with
    | pair i j =>
      obtain ⟨l,u,w⟩ := f d i
      obtain ⟨r,s,z⟩ := g u j
      simp only [cost]
      exact ⟨by omega,by rw [s,Nat.sub_sub],fun q e => (z q e).trans (w q e)⟩

theorem lower (d : h a = some n) (ok : cost t ≤ n) (p : Nat) :
    ∃ v j, Eval (env a p) h (trace t) v j := by
  induction t generalizing h n with
  | nil | bit => exact ⟨_,_,.unit⟩
  | ghost _ ih => exact ih d ok
  | x =>
    cases n with
    | zero => simp [cost] at ok
    | succ n => exact ⟨_,_,.act (.var rfl) d .spend⟩
  | cat b c f g =>
    simp only [cost] at ok
    obtain ⟨_,_,e⟩ := f d (by omega)
    have u := (upper d (t := b) e).2.1
    obtain ⟨_,_,i⟩ := g u (by omega)
    exact ⟨_,_,.pair e i⟩

def Works (t : Term) (a p : Nat) (h : H) :=
  ∃ v j, Call (closure t p) (.loc a) h v j

theorem work (d : h a = some n) (b : h p = some m) :
    Works t a p h ↔ cost t ≤ n ∧ (if p = a then cost t else 0) < m := by
  constructor
  · rintro ⟨v,j,e⟩
    cases beta.mp e with
    | bind i g =>
      obtain ⟨l,u,w⟩ := upper (t := t) (p := p) d i
      cases g with
      | act z f c =>
        cases z
        cases c
        simp at *
        subst_vars
        exact ⟨l,by split <;> grind⟩
  · rintro ⟨l,r⟩
    obtain ⟨v,j,i⟩ := lower d l p
    obtain ⟨_,u,w⟩ := upper (t := t) d i
    have g : ∃ z, j p = some (z+1) := by
      split at r
      · subst p; exact ⟨n-cost t-1,by rw [u]; congr 1; grind⟩
      · rename_i ne; exact ⟨m-1,by rw [w p ne,b]; congr 1; omega⟩
    obtain ⟨z,s⟩ := g
    exact ⟨_,_,beta.mpr (.bind i (.act (.var rfl) s .spend))⟩

theorem shared (d : h a = some n) : Works t a a h ↔ cost t < n := by
  rw [work d d,ite_eq_left rfl]
  omega

theorem erasureExact (t : Term) :
    (∀ a p h n m, h a = some n → h p = some m →
      (Works t a p h ↔ Works (compile t) a p h)) ↔ cost t = cost (compile t) := by
  constructor
  · intro e
    have b := e 0 0 (stock (cost t)) (cost t) (cost t) rfl rfl
    have d : stock (cost t) 0 = some (cost t) := rfl
    rw [shared d,shared d] at b
    have := fewer t
    omega
  · intro e a p h n m d b
    rw [work d b,work d b,e]

/-- One substitution, one actual environment. The call observation
here relates the cost trace to the pure vector semantics. -/
theorem joint {u : Term} {i j : Ix} (hu : Has u i) (ht : Has t j)
    (xs : List Bool) (d : h a = some n) (b : h p = some m) :
    let r := replace u t
    Has r (inst i j) ∧
    output xs (compile r) = output (output xs u) t ∧
    (output xs (compile r)).length = size xs.length (inst i j) ∧
    (Works (compile r) a p h ↔
      cost (compile t) * cost (compile u) ≤ n ∧
      (if p = a then cost (compile t) * cost (compile u) else 0) < m) := by
  dsimp only
  have ok := typedSubst hu ht
  refine ⟨ok,(compileOK _).2 xs |>.trans (semanticSubst xs u t),?_,?_⟩
  · rw [(compileOK _).2,lengthOK,ok]
  · rw [work d b,commute,substCost]

/-- A source-only access is affordable alone. With one captured
debit and aliasing, even the yes/no result changes. -/
theorem interference :
    let r := Term.ghost .x
    passes r ∧ passes (compile r) ∧
    Works r 0 1 (stock 1) ∧ ¬ Works r 0 0 (stock 1) ∧ Works (compile r) 0 0 (stock 1) := by
  have d (i) : stock 1 i = some 1 := rfl
  simp only [passesIff,work (d 0) (d 1),shared (d 0),compile,cost]
  decide

open Yuta.ResourceClients Yuta.ResourceClients.Erasure

/-- Allow all addresses, including equality, and all initial balances
up to K. Only the success bit of the WHOLE call is observed. -/
def indist (K : Nat) (r s : Term) :=
  ∀ (a p : Nat) (h : H) (n m : Nat), n ≤ K → m ≤ K →
    h a = some n → h p = some m → (Works r a p h ↔ Works s a p h)

theorem capped {K : Nat} (pos : 0 < K) (r s : Term) :
    indist K r s ↔ cap K (cost r) = cap K (cost s) := by
  rw [Fin.ext_iff]
  simp only [cap]
  constructor
  · intro e
    have d (i : Nat) (l : i ≤ K) : cost r ≤ i ↔ cost s ≤ i := by
      let f : H := fun a => if a = 0 then some i else some 1
      have a : f 0 = some i := rfl
      have b : f 1 = some 1 := rfl
      simpa [work a b] using e 0 1 f i 1 l pos a b
    by_cases x : cost r ≤ K
    · have := d _ x
      have := d (cost s) (by omega)
      omega
    · by_cases y : cost s ≤ K
      · have := d _ y; omega
      · omega
  · intro e a p h n m l u d f
    rw [work d f,work d f]
    split <;> omega

/-- The familiar six demand classes remain exact for independent
source/target probes, even with the option of aliasing the capture. -/
theorem six (r s : Term) :
    (indist 1 r s ∧ indist 1 (compile r) (compile s)) ↔ Vector.EqAt true r s := by
  rw [capped (by decide : 0 < 1),capped (by decide : 0 < 1),Vector.recheck]
  simp only [Same,both,use,Prod.mk.injEq]

/-- If every client MUST alias the capture, one unit is reserved for
the closure. This shifts the exact overflow boundary by one. -/
def aliased (K : Nat) (r s : Term) :=
  ∀ (a : Nat) (h : H) (n : Nat), n ≤ K →
    h a = some n → (Works r a a h ↔ Works s a a h)

theorem shifted (K : Nat) (r s : Term) :
    aliased (K+1) r s ↔ cap K (cost r) = cap K (cost s) := by
  rw [Fin.ext_iff]
  simp only [cap]
  constructor
  · intro e
    have d (n : Nat) (z : n ≤ K+1) : cost r < n ↔ cost s < n := by
      have a : stock n 0 = some n := rfl
      simpa only [shared a] using e 0 (stock n) n z a
    by_cases x : cost r ≤ K
    · have := d (cost r+1) (by omega)
      have := d (cost s+1) (by omega)
      omega
    · by_cases y : cost s ≤ K
      · have := d (cost s+1) (by omega); omega
      · omega
  · intro e a h n z d
    rw [shared d,shared d]
    omega

/-- With one shared unit the only question is whether the argument
made zero visits. All three triangular answers actually occur. -/
def zeroes (r : Term) := (decide (cost r = 0),decide (cost (compile r) = 0))

theorem three (r s : Term) :
    (aliased 1 r s ∧ aliased 1 (compile r) (compile s)) ↔ zeroes r = zeroes s := by
  rw [shifted 0,shifted 0]
  simp only [Fin.ext_iff,cap,zeroes,Prod.mk.injEq,decide_eq_decide]
  omega

theorem realized :
    zeroes .nil = (true,true) ∧ zeroes (.ghost .x) = (false,true) ∧
    zeroes .x = (false,false) ∧ ∀ r, zeroes r ≠ (true,false) := by
  refine ⟨rfl,rfl,rfl,fun r => ?_⟩
  have := fewer r
  simp [zeroes]
  omega
end CompositionOrigin.Joint
