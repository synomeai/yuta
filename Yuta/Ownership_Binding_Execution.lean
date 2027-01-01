import Yuta.Ownership_Binding_Syntax
import Yuta.Kernel_CompositionOrigin_Safety

namespace Binding
variable {X Y : Type} {G D : Type} {A : Ty G} {B : Ty (Ext G A)}

def force (p : Packet X) (h : Heap) : Option (X × Heap) :=
  (play p.events h).map (fun k => (p.value,k))

theorem play_append (l r : List Event) (h : Heap) :
    play (l ++ r) h = (play l h).bind (play r) := by
  induction l generalizing h with
  | nil => rfl
  | cons e l ih => simp [play,funext ih,Option.bind_assoc]

namespace Code
/-- An evaluator for the term tree. A closure is a pure function
returning a suspended packet. No body debit is performed on creation. -/
def eval {G : Type} {A : Ty G} : Code G A → (g : G) → Heap → Option (A g × Heap)
  | .ret v, g, h => some (v g,h)
  | .act e t, g, h => (step (e g) h).bind (eval t g)
  | .bind a b, g, h => (eval a g h).bind fun (x,j) =>
      (eval b ⟨g,x⟩ j).map fun (y,k) => (⟨x,y⟩,k)
  | .lam b, g, h => some ((fun x => plan b ⟨g,x⟩),h)
  | .app f x, g, h => (eval f g h).bind fun (c,j) => force (c (x g)) j
  | .map f a, g, h => (eval a g h).map fun (x,k) => (f g x,k)

theorem execute (t : Code G A) (g : G) (h : Heap) :
    eval t g h = force (plan t g) h := by
  induction t generalizing h with
  | ret | lam => rfl
  | act e _ ih =>
    rw [eval,plan]
    unfold force
    rw [play]
    cases step (e g) h with
    | none => rfl
    | some j => exact ih _ j
  | bind a b i j =>
    rw [eval,i,plan]
    simp only [force,play_append]
    cases play (plan a g).events h with
    | none => rfl
    | some m =>
      simp only [Option.map_some,Option.bind_some,j,force]
      cases play (plan b ⟨g,(plan a g).value⟩).events m <;> rfl
  | app f x i =>
    rw [eval,i,plan]
    simp only [force,play_append]
    cases play (plan f g).events h <;> rfl
  | map f a i =>
    rw [eval,i,plan]
    simp only [force]
    cases play (plan a g).events h <;> rfl

def account (t : Code G A) (g : G) := bill (plan t g).events

theorem exactRun (t : Code G A) (g : G) (h k : Heap) (v : A g) :
    eval t g h = some (v,k) ↔ v = (plan t g).value ∧ Pays (account t g) h k := by
  rw [execute]
  unfold force account
  simp only [Option.map_eq_some_iff,play_exact,Prod.mk.injEq]
  exact ⟨fun ⟨_,d,e,rfl⟩ => ⟨e.symm,d⟩,fun ⟨e,d⟩ => ⟨k,d,e.symm,rfl⟩⟩

theorem succeeds (t : Code G A) (g : G) (h : Heap) :
    (eval t g h).isSome = true ↔ Enough (account t g) h := by
  rw [Option.isSome_iff_exists]
  constructor
  · rintro ⟨⟨v,k⟩,e⟩
    exact (pays_iff.mp ((exactRun ..).mp e).2).1
  · exact fun d => ⟨(_, _),(exactRun ..).mpr ⟨rfl,pays_iff.mpr ⟨d,rfl⟩⟩⟩

theorem locality (t : Code G A) {g : G} {h k : Heap} {v : A g}
    (e : eval t g h = some (v,k)) (f : Heap) :
    eval t g (add h f) = some (v,add k f) := by
  obtain ⟨a,b⟩ := (exactRun ..).mp e
  exact (exactRun ..).mpr ⟨a,frame b f⟩

theorem run_sub (t : Code G A) (s : D → G) (d : D) (h : Heap) :
    eval (sub s t) d h = eval t (s d) h := by
  rw [execute,execute,natural]

theorem run_beta (b : Code (Ext G A) B) (x : Val A) (g : G) (h : Heap) :
    eval (.app (.lam b) x) g h = eval (sub (inst x) b) g h := by
  rw [execute,execute,beta]

/-- Observe all returned values and residual resources, including
failure. Latent packets in a higher-order value are visible here. -/
theorem indist (t u : Code G A) (g : G) :
    (∀ h, eval t g h = eval u g h) ↔
    (plan t g).value = (plan u g).value ∧ account t g = account u g := by
  constructor
  · intro e
    have witness (s : Code G A) (h k : Heap) :
        Pays (account s g) h k ↔ ∃ v, eval s g h = some (v,k) :=
      ⟨fun d => ⟨_,(exactRun ..).mpr ⟨rfl,d⟩⟩,
       fun ⟨_,d⟩ => ((exactRun ..).mp d).2⟩
    have q : account t g = account u g := by
      apply observable.mp
      intro h k; rw [witness,witness,e]
    refine ⟨?_,q⟩
    let h := fun p => (account t g p).need
    have d : Enough (account t g) h := fun _ => Nat.le_refl _
    have a := (exactRun t g h (rest (account t g) h) (plan t g).value).mpr
      ⟨rfl,pays_iff.mpr ⟨d,rfl⟩⟩
    rw [e] at a
    exact ((exactRun ..).mp a).1
  · rintro ⟨a,b⟩ h
    have d (v k) : eval t g h = some (v,k) ↔ eval u g h = some (v,k) := by
      rw [exactRun,exactRun,a,b]
    cases l : eval t g h with
    | some z => exact ((d z.1 z.2).mp l).symm
    | none =>
      cases m : eval u g h with
      | none => rfl
      | some z => have := (d z.1 z.2).mpr m; grind
end Code
end Binding
