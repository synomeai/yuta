import Foundations.F8

namespace Yuta.F9
open Research K76 OpenBoundary
variable {I : Type} {J K : Interface I} {i : I} {V U : I → Type}

def request (c : J.Cmd i) : Comp J (Answer J c) i :=
  .ask c fun r => .ret (.done r)

-- A translation preserving pure returns and sequencing is determined
-- by the environment it gives to individual source operations.
structure Morph (J K : Interface I) where
  apply : ∀ {i V}, Comp J V i → Comp K V i
  pure : ∀ {i : I} {V : I → Type} (v : V i), apply (V := V) (.ret v) = .ret v
  seq : ∀ {i V U} (x : Comp J V i) (k : ∀ j, V j → Comp J U j),
    apply (K76.bind x k) = K76.bind (apply x) (fun j y => apply (k j y))

def env (t : Morph J K) : Expansion J K := fun c => t.apply (request c)

def translate (e : Expansion J K) : Morph J K where
  apply := expand e
  pure _ := rfl
  seq := expandBind e

theorem unique (t : Morph J K) (p : Comp J V i) :
    t.apply p = expand (env t) p := by
  induction p with
  | ret v => exact t.pure v
  | ask c k ih =>
    change t.apply (K76.bind (request (J := J) c) (resume (J := J) (c := c) k)) = _
    rw [t.seq,expand]
    apply congrArg (K76.bind (t.apply (request (J := J) c)))
    funext j x
    cases x with
    | done r => exact ih r

theorem rightUnit (p : Comp K U i) :
    K76.bind p (fun _ x => Comp.ret x) = p := by
  induction p with
  | ret => rfl
  | ask c k ih => simp only [K76.bind]; exact congrArg (Comp.ask c) (funext ih)

theorem recover (e : Expansion J K) (c : J.Cmd i) :
    env (translate e) c = e c := by
  unfold env translate request
  simp only [expand]
  have eq : resume (J := J) (K := K) (V := Answer J c) (c := c)
      (fun r => Comp.ret (.done r)) = (fun _ x => Comp.ret x) := by
    funext j a
    cases a; rfl
  rw [eq,rightUnit]

-- A substitution can have the right answer type but skip the operation.
def bit : Interface Unit := ⟨fun _ => Unit,fun _ => Bool,fun _ _ => ()⟩
def poll : Comp bit (fun _ => Bool) () := .ask () fun r => .ret r
def fake : Expansion bit bit := fun _ => .ret (.done true)
def echo (value : Bool) : Handler bit (fun _ => Unit) (fun _ => Bool) Bool Bool where
  step _ _ := some ⟨value,value,()⟩
  finish x _ := x

theorem skipped :
    run (echo true) poll () = some ([true],true) ∧
    run (echo true) (expand fake poll) () = some ([],true) := ⟨rfl,rfl⟩
end Yuta.F9

namespace Yuta.F9.Private
open Research K76 K81 OpenBoundary
variable {I B : Type} {J : Interface I} {K : Interface B} {ρ : I → B} {V : I → Type}

-- Private target indices need the index map and the public return witness.
structure Lowering (J : Interface I) (K : Interface B) (ρ : I → B) where
  apply : ∀ {i V}, Comp J V i → Comp K (Out ρ V) (ρ i)
  pure : ∀ {i : I} {V : I → Type} (v : V i),
    apply (V := V) (.ret v) = .ret (.back i v)
  seq : ∀ {i V U} (x : Comp J V i) (k : ∀ j, V j → Comp J U j),
    apply (K76.bind x k) = K76.bind (apply x) (enter (ρ := ρ) (fun j y => apply (k j y)))

def ops (t : Lowering J K ρ) : Impl J K ρ := fun c => t.apply (request c)
def install (f : Impl J K ρ) : Lowering J K ρ := ⟨lower f,fun _ => rfl,lowerBind f⟩

theorem unique (t : Lowering J K ρ) (p : Comp J V i) :
    t.apply p = lower (ops t) p := by
  induction p with
  | ret v => exact t.pure v
  | ask c k ih =>
    change t.apply (K76.bind (request (J := J) c) (resume (J := J) (c := c) k)) = _
    rw [t.seq,lower]
    apply congrArg (K76.bind (t.apply (request (J := J) c)))
    funext j x
    cases x with
    | back _ a => cases a with | done r => exact ih r

theorem recover (f : Impl J K ρ) (c : J.Cmd i) :
    ops (install f) c = f c := by
  unfold ops install request
  simp only [lower]
  have eq : resumeAt (ρ := ρ) (J := J) (K := K) (T := Out ρ (Answer J c)) (c := c)
      (fun r => Comp.ret (.back _ (.done r))) = (fun _ x => Comp.ret x) := by
    funext j a
    cases a with | back _ v => cases v; rfl
  rw [eq,rightUnit]
end Yuta.F9.Private
