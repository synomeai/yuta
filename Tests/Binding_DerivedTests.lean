import Yuta.Kernel_Binding_Derived

namespace Binding.Derived.Tests
open CompositionOrigin.Telescope

-- Two projections, the second typed by the first.
abbrev Base := Sigma (fun _ : Unit => Nat)
abbrev Vec (z : Base) := Vector Bool z.2
abbrev G := Sigma Vec
def tel : Tel G := .snoc (.snoc .nil (fun _ => Nat)) Vec
def cols : Col Nat tel := ⟨⟨(),id⟩,fun n => Vector.replicate n true⟩

-- The private cell chooses an index. Only extra stock may be framed.
abbrev State := Option Nat × Nat
def join : Join State := fun h f w => f.1 = none ∧ w = (h.1,h.2+f.2)
abbrev Index (g : G) := Fin (g.1.2 + 1)
abbrev Out (z : Sigma Index) := Vector Bool z.2.val

def takeIndex (n : Nat) : Op join (Fin (n+1)) where
  run h := h.1.bind fun i => if e : i < n+1 then some (⟨i,e⟩,(none,h.2)) else none
  localize := by
    rintro h x k f w e ⟨a,rfl⟩
    cases p : h.1 with
    | none => simp [p] at e
    | some i =>
      simp only [p,Option.bind_some] at e
      split at e
      · rename_i lt
        cases e
        exact ⟨(none,h.2+f.2),by simp [lt],a,rfl⟩
      · contradiction

def pay (z : Sigma Index) : Op join (Out z) where
  run h :=
    if z.2.val ≤ h.2 then
      some (Vector.ofFn (fun i => z.1.2.get ⟨i.val,by have := i.isLt; have := z.2.isLt; omega⟩),
        (h.1,h.2-z.2.val))
    else none
  localize := by
    rintro h x k f w e ⟨a,rfl⟩
    split at e
    · cases e
      refine ⟨(h.1,h.2+f.2-z.2.val),?_,a,?_⟩
      · exact ite_eq_left (by omega)
      · simp only [Prod.mk.injEq,true_and]
        omega
    · contradiction

def arg : Prog join Nat (Index ∘ read tel cols) := .ask takeIndex
def body : Prog join (Sigma Index) Out := .ask pay
def invoke : Prog join (Sigma Index) Out :=
  app (A := Index ∘ Sigma.fst) (B := Out ∘ keep Sigma.fst Index)
    (fun z => lam body z.1) Sigma.snd
def program := link (A := Index) tel cols arg invoke

theorem contract (n : Nat) (h : State)
    (Q : Result Index Out (read tel cols n) → State → Prop) :
    Safe program n h Q ↔
    ∃ i j v k, (takeIndex n).run h = some (i,j) ∧
      (pay ⟨read tel cols n,i⟩).run j = some (v,k) ∧ Q ⟨i,v⟩ k :=
  fundamental tel cols arg invoke n h Q

def sample (n : Nat) (i : Option Nat) (stock : Nat) :=
  (eval program n (i,stock)).map fun y => (y.1.2.toList,y.2)
#guard sample 3 (some 2) 4 == some ([true,true],none,2)
#guard sample 3 (some 3) 3 == some ([true,true,true],none,0)
#guard sample 3 (some 4) 9 == none
#guard sample 3 (some 2) 1 == none
#guard sample 3 (some 0) 0 == some ([],none,0)
#guard sample 3 none 9 == none

-- Reading all stock as data violates external preservation.
theorem probeImpossible : ¬ ∃ o : Op plus Nat, ∀ n, o.run n = some (n,n) := by
  rintro ⟨o,e⟩
  obtain ⟨k,b,_⟩ := o.localize 0 0 0 1 1 (e 0) rfl
  rw [e] at b
  cases b

#print axioms square
#print axioms fundamental
#print axioms characterized
#print axioms contract
#print axioms duplication
#print axioms probeImpossible
end Binding.Derived.Tests
