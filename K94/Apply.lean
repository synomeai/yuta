import K92.Check
namespace Yuta.K94
open K92 K7

-- This interface consumes the two already checked summaries, not the
-- syntax of the function. Keep x for dependent instantiation.
def joinApp (e : Env) (n : Nat) (f a : Info) (x : T) : Result Info := do
  let .pi _ b dom body ← nf e n f.ty | throw .mismatch
  equal e n a.ty dom
  return ⟨plug e [x] body,add f.uses (scale b a.uses),
    if live b then .app f.ir a.ir else f.ir⟩

variable {e : Env} {n : Nat} {g : Context} {f x : T} {p q : Info}

theorem reuseApp (hf : judge e n g f = .ok p) (hx : judge e n g x = .ok q) :
    judge e (n+1) g (.app f x) = joinApp e n p q x := by
  unfold judge at *
  rw [judgeWith]
  simp only [hf,hx]
  rfl

-- This covers arbitrary terms, including folds, splits and open captures.
-- Neither evaluation of f nor the syntax of a particular component is assumed.
theorem application (hf : judge e n g f = .ok p) (hx : judge e n g x = .ok q)
    {k b a t} (head : nf e n p.ty = .ok (.pi k b a t))
    (matchTy : equal e n q.ty a = .ok ()) :
    judge e (n+1) g (.app f x) = .ok
      ⟨plug e [x] t,add p.uses (scale b q.uses),
       if live b then .app p.ir q.ir else p.ir⟩ := by
  rw [reuseApp hf hx]
  unfold joinApp
  rw [head]
  change (equal e n q.ty a >>= fun _ => pure _) = _
  rw [matchTy]
  rfl

-- One can replace only the provider's evidence while preserving all
-- executable code of an erased application. The logical types may differ.
theorem erased {k b a t y q'}
    (hf : judge e n g f = .ok p) (hx : judge e n g x = .ok q)
    (hy : judge e n g y = .ok q')
    (head : nf e n p.ty = .ok (.pi k b a t)) (ghost : live b = false)
    (mx : equal e n q.ty a = .ok ()) (my : equal e n q'.ty a = .ok ()) :
    (judge e (n+1) g (.app f x)).map Info.ir = .ok p.ir ∧
    (judge e (n+1) g (.app f y)).map Info.ir = .ok p.ir := by
  rw [application hf hx head mx,application hf hy head my,ghost]
  exact ⟨rfl,rfl⟩
end Yuta.K94

namespace Yuta.K94
open K92 K7

-- Check the public Sigma and its fields separately. The last comparison
-- must be made *after* instantiating the law with the chosen first field.
theorem assemblePair {e : Env} {g : Context} {n : Nat} {a x y : T}
    {s p q : Info} {b c l r i}
    (ha : judge e n g a = .ok s) (sort : sortOf e n s = .ok i)
    (head : nf e n a = .ok (.sigma b c l r))
    (hx : judge e n g x = .ok p) (hy : judge e n g y = .ok q)
    (first : equal e n p.ty l = .ok ())
    (second : equal e n q.ty (plug e [x] r) = .ok ()) :
    judge e (n+1) g (.pack a x y) = .ok
      ⟨a,add (scale b p.uses) (scale c q.uses),.tag 0
        [if live b then p.ir else .hole,if live c then q.ir else .hole]⟩ := by
  unfold judge at *
  rw [judgeWith]
  simp only [ha,hx,hy,head]
  change (sortOf e n s >>= fun _ =>
    equal e n p.ty l >>= fun _ => equal e n q.ty (plug e [x] r) >>= fun _ => pure _) = _
  rw [sort,first,second]
  rfl

end Yuta.K94
