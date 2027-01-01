import Yuta.Ownership_Binding_Dynamic

/-! Can a successful client recover the whole compositional summary?
Only one further address/threshold request is allowed, chosen after
seeing a specified projection of the typed result. -/
namespace Binding.Clients
open Code
variable {G : Type} {A O : Ty G}

def test (t : Code G A) (read : ∀ g, A g → O g)
    (p : Nat) (n : ∀ g, O g → Nat) : Code G (SumT A (fun _ => Unit)) :=
  .bind t (.act (fun z => ⟨p,n z.1 (read z.1 z.2),0⟩) (.ret (fun _ => ())))

def passes (t : Code G A) (read : ∀ g, A g → O g) (g : G)
    (h : Heap) (p : Nat) (n : ∀ g, O g → Nat) :=
  ((test t read p n).eval g h).isSome = true

theorem characterize (t : Code G A) (read : ∀ g, A g → O g) (g : G)
    (h : Heap) (p : Nat) (n : ∀ g, O g → Nat) :
    passes t read g h p n ↔ ∃ v k, t.eval g h = some (v,k) ∧ n g (read g v) ≤ k p := by
  unfold passes test
  rw [eval]
  cases e : t.eval g h with
  | none => simp
  | some z =>
    obtain ⟨v,k⟩ := z
    simp only [Option.bind_some,eval,step]
    split <;> simp_all [and_assoc]

def Same (read : ∀ g, A g → O g) (g : G) (t u : Code G A) :=
  ∀ h p n, passes t read g h p n ↔ passes u read g h p n

theorem transfer (read : ∀ g, A g → O g) (g : G) (t u : Code G A)
    (e : Same read g t u) (h k : Heap) (v : A g) (a : t.eval g h = some (v,k)) :
    ∃ w, u.eval g h = some (w,k) ∧ read g v = read g w := by
  classical
  obtain ⟨w,j,b,_⟩ := (characterize u read g h 0 (fun _ _ => 0)).mp
    ((e h 0 _).mp ((characterize ..).mpr ⟨v,k,a,Nat.zero_le _⟩))
  have d (p : Nat) (n : ∀ g, O g → Nat) : n g (read g v) ≤ k p ↔ n g (read g w) ≤ j p := by
    simpa [characterize,a,b,and_assoc] using e h p n
  have eq : j = k := by
    funext p
    exact Nat.le_antisymm ((d p (fun _ _ => j p)).mpr (Nat.le_refl _))
      ((d p (fun _ _ => k p)).mp (Nat.le_refl _))
  subst j
  refine ⟨w,b,?_⟩
  let threshold : ∀ i, O i → Nat := fun i x =>
    if (⟨i,x⟩ : Sigma O) = ⟨g,read g v⟩ then 0 else k 0 + 1
  have ok := (d 0 threshold).mp (by simp [threshold])
  by_cases ne : read g v = read g w
  · exact ne
  · have z : (⟨g,read g w⟩ : Sigma O) ≠ ⟨g,read g v⟩ := by
      intro i
      exact ne (eq_of_heq (Sigma.mk.inj i).2).symm
    simp only [threshold,ite_eq_right_iff.mpr (fun e => False.elim (z e))] at ok
    omega

/-- Equality of all these client successes is exactly the projected
value plus the effective account. There is no trace test. -/
theorem exact (read : ∀ g, A g → O g) (g : G) (t u : Code G A) :
    Same read g t u ↔
    read g (plan t g).value = read g (plan u g).value ∧ account t g = account u g := by
  constructor
  · intro e
    have aux (x y : Code G A) (s : Same read g x y) (h k : Heap) (d : Pays (account x g) h k) :
        read g (plan x g).value = read g (plan y g).value ∧ Pays (account y g) h k := by
      obtain ⟨w,f,r⟩ := transfer read g x y s h k _ ((exactRun ..).mpr ⟨rfl,d⟩)
      obtain ⟨rfl,p⟩ := (exactRun ..).mp f
      exact ⟨r,p⟩
    have ready : Pays (account t g) (fun p => (account t g p).need)
        (fun p => (account t g p).give) := fun _ => ⟨Nat.le_refl _,Nat.add_comm ..⟩
    refine ⟨(aux t u e _ _ ready).1,observable.mp ?_⟩
    intro h k
    exact ⟨fun d => (aux t u e h k d).2,
      fun d => (aux u t (fun a b c => (e a b c).symm) h k d).2⟩
  · rintro ⟨r,s⟩ h p n
    simp only [characterize,exactRun,s]
    constructor
    · rintro ⟨_,k,⟨rfl,d⟩,l⟩
      exact ⟨_,k,⟨rfl,d⟩,by rwa [← r]⟩
    · rintro ⟨_,k,⟨rfl,d⟩,l⟩
      exact ⟨_,k,⟨rfl,d⟩,by rwa [r]⟩

theorem full (g : G) (t u : Code G A) :
    Same (O := A) (fun _ x => x) g t u ↔ ∀ h, t.eval g h = u.eval g h := by
  rw [exact,indist]


/- Pointwise condition for the continuation to respect a projected
input. The two result types need not be definitionally equal. -/
variable {B : Ty (Ext G A)} {R : Ty G}

def Compatible (read : ∀ g, A g → O g) (out : ∀ g, SumT A B g → R g)
    (b : Code (Ext G A) B) :=
  ∀ g x y, read g x = read g y →
    out g ⟨x,(b.plan ⟨g,x⟩).value⟩ = out g ⟨y,(b.plan ⟨g,y⟩).value⟩ ∧
    b.account ⟨g,x⟩ = b.account ⟨g,y⟩

/-- Stability across all typed substitutions including singleton
ones is equivalent to compatibility of the continuation alone. -/
theorem binder_iff (read : ∀ g, A g → O g) (out : ∀ g, SumT A B g → R g)
    (b : Code (Ext G A) B) :
    Compatible read out b ↔
    ∀ (D : Type) (s : D → G) (u v : Code D (A ∘ s)) (d : D),
      Same (O := O ∘ s) (fun i => read (s i)) d u v →
      Same (O := R ∘ s) (fun i => out (s i)) d (cut s u b) (cut s v b) := by
  constructor
  · intro c D s u v d e
    obtain ⟨r,a⟩ := (exact ..).mp e
    have m := c (s d) _ _ r
    rw [exact,charges,charges,planCut,planCut]
    refine ⟨m.1,?_⟩
    unfold total
    rw [a]
    exact congrArg (seq _) m.2
  · intro h g x y e
    let s : Unit → G := fun _ => g
    let u : Code Unit (A ∘ s) := .ret (fun _ => x)
    let v : Code Unit (A ∘ s) := .ret (fun _ => y)
    have r := (exact ..).mp (h Unit s u v () ((exact ..).mpr ⟨e,rfl⟩))
    rw [charges,charges,planCut,planCut] at r
    have left (w : Bill) : seq idle w = w := by
      funext p; simp [seq,idle,Yuta.ResourceBalance.Flow.seq]
    have q : seq idle (b.account ⟨g,x⟩) = seq idle (b.account ⟨g,y⟩) := r.2
    rw [left,left] at q
    exact ⟨r.1,q⟩

namespace Bit
abbrev Input (_ : Unit) := Bool
abbrev Output (z : Ext Unit Input) := Vector Bool z.2.toNat
def choose : Code (Ext Unit Input) Output :=
  .act (fun z => ⟨z.2.toNat,1,0⟩) (.ret fun z => Vector.replicate z.2.toNat true)

def blind (_ : Unit) (_ : Bool) : Unit := ()
def hide (_ : Unit) (_ : SumT Input Output ()) : Unit := ()

theorem lost :
    ¬ Compatible (O := fun _ => Unit) (R := fun _ => Unit) blind hide choose := by
  intro c
  have h := (c () false true rfl).2
  have z := congrArg (fun w : Bill => (w 0).need) h
  exact Nat.one_ne_zero z

/-- Two free argument values, both initially indistinguishable by
blind clients, are distinguished by a continuation's resource use. -/
theorem witness :
    let u : Code Unit Input := .ret (fun _ => false)
    let v : Code Unit Input := .ret (fun _ => true)
    let h : Heap := fun p => if p = 0 then 1 else 0
    Same (O := fun _ => Unit) blind () u v ∧
    ((cut id u choose).eval () h).isSome = true ∧
    (cut id v choose).eval () h = none :=
  ⟨(exact ..).mpr ⟨rfl,rfl⟩,rfl,rfl⟩
end Bit
end Binding.Clients
