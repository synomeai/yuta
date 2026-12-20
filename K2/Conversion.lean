import K2.Resources

/-! Certified, bounded beta computation. Failure to find a common reduct
    is inconclusive. Conversion never rewrites the executable source. -/
namespace Yuta.K2
open Mixed
variable {n m : Nat}

inductive Path : Term n → Term n → Prop where
  | refl : Path a a
  | step : Step a b → Path b c → Path a c

variable {a b c : Term n}
theorem Path.trans (p : Path a b) (q : Path b c) : Path a c := by
  induction p with
  | refl => exact q
  | step s _ ih => exact .step s (ih q)

theorem Path.map (p : Path a b) (f : Term n → Term m)
    (h : ∀ {x y}, Step x y → Step (f x) (f y)) : Path (f a) (f b) := by
  induction p with
  | refl => exact .refl
  | step s _ ih => exact .step (h s) ih

def Join (a b : Term n) := ∃ z, Path a z ∧ Path b z

theorem Join.subst (e : Join a b) (σ : Sub n m) : Join (sub σ a) (sub σ b) := by
  obtain ⟨z,x,y⟩ := e
  exact ⟨_,x.map (sub σ) (fun s => s.subst σ),y.map (sub σ) (fun s => s.subst σ)⟩

theorem Path.piHead (p : Path (.pi k u a t) b) :
    ∃ A B, b = .pi k u A B := by
  generalize eq : Term.pi k u a t = x at p
  induction p generalizing a t with
  | refl => exact ⟨_,_,eq.symm⟩
  | step s _ ih =>
    cases eq
    cases s <;> exact ih rfl

theorem Join.contracts (e : Join (.pi k u a t) (.pi j v b s)) : k = j ∧ u = v := by
  obtain ⟨_,l,r⟩ := e
  obtain ⟨_,_,rfl⟩ := l.piHead
  obtain ⟨_,_,eq⟩ := r.piHead
  cases eq; exact ⟨rfl,rfl⟩

def reduce : {n : Nat} → Nat → Term n → Term n
  | _, 0, t => t
  | _, _+1, .univ i => .univ i
  | _, _+1, .var i => .var i
  | _, f+1, .pi k u A B => .pi k u (reduce f A) (reduce f B)
  | _, f+1, .lam k u A t => .lam k u (reduce f A) (reduce f t)
  | _, f+1, .app g x =>
    match reduce f g with
    | .lam _ _ _ t => reduce f (inst t (reduce f x))
    | h => .app h (reduce f x)
termination_by structural _ f _ => f

theorem reduces (f : Nat) (a : Term n) : Path a (reduce f a) := by
  induction f generalizing n with
  | zero => exact .refl
  | succ f ih =>
    cases a with
    | univ | var => exact .refl
    | pi k u A B =>
      exact ((ih A).map (fun a => .pi k u a B) Step.domainPi).trans
        ((ih B).map (.pi k u (reduce f A)) Step.bodyPi)
    | lam k u A t =>
      exact ((ih A).map (fun a => .lam k u a t) Step.domainLam).trans
        ((ih t).map (.lam k u (reduce f A)) Step.bodyLam)
    | app g x =>
      have p := ((ih g).map (fun a => .app a x) Step.fn).trans
        ((ih x).map (.app (reduce f g)) Step.arg)
      apply p.trans
      rw [reduce]
      split
      · rename_i h; rw [h]; exact .step .beta (ih _)
      · exact .refl

theorem meets {f : Nat} (h : reduce f a = reduce f b) : Join a b :=
  ⟨_,reduces f a,h.symm ▸ reduces f b⟩

end Yuta.K2
