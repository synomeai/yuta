import research.K76Interaction

namespace Research.K76.Link
open K71 K72 K74.State

-- A proof is indexed by both the exact input artifact and its contract.
structure Pass {A B : Type} (P : A → Prop) (Q : B → Prop) where
  transform : A → B
  preserves : ∀ x, P x → Q (transform x)

variable {P : A → Prop} {Q : B → Prop} {R : C → Prop}
def Pass.thenDo (f : Pass P Q) (g : Pass Q R) : Pass P R :=
  ⟨g.transform ∘ f.transform,fun x h => g.preserves _ (f.preserves x h)⟩

def relax {s t : Contract} (h : Refines s t) : Pass (Correct s) (Correct t) :=
  ⟨id, fun x ok => (weaken h ⟨x,⟨ok⟩⟩).2.down⟩

-- A replacement can discharge the same public guarantee even if it does
-- not refine the old implementation's private trace.
def replace {s : Contract} (v : Verified s) : Pass (Correct s) (Correct s) :=
  ⟨fun _ => v.1, fun _ _ => v.2.down⟩

def conforms (p : Provider S) (c : Contract) (exec : Allow → S → Result S Unit) :=
  ∀ a w, c.pre a w → ∃ r, c.post a w r ∧ r.state.phase = r.result ∧
    exec a (p.erase w) = forget p r

def bound (p : Provider S) (c : Contract) (x : Code) :=
  conforms p c (fun a s => K72.run p.run a s x)
def binary (p : Provider S) (c : Contract) (x : Instr) :=
  conforms p c (fun a s => execute p.run a s x)

def link {p : Provider S} (ok : Laws p) (c : Contract) :
    Pass (Correct c) (bound p c) where
  transform := erase
  preserves t valid a w pre := by
    obtain ⟨h,q⟩ := valid a w pre
    exact ⟨_,q,post a w t h,preserve ok a w t⟩

def optimize (p : Provider S) (c : Contract) : Pass (bound p c) (binary p c) where
  transform := emit
  preserves x h a w pre := by
    obtain ⟨r,q,e,v⟩ := h a w pre
    exact ⟨r,q,e,(optimized _ _ _ _).trans v⟩

def pipeline {p : Provider S} (ok : Laws p) (a : Nat) :
    Pass (Correct (exactlyOnce a)) (binary p (recovery a)) :=
  (((relax (onceRefines a)).thenDo (replace (retryOK a))).thenDo
    (link ok (recovery a))).thenDo (optimize p (recovery a))

theorem product {p : Provider S} (ok : Laws p) (a : Nat) :
    binary p (recovery a) (emit (erase (retryOK a).1)) :=
  (pipeline ok a).preserves _ (strictSingle a)

-- The proof for the weaker public contract must never serve as evidence
-- for the original stronger one, even on the final executable.
theorem noUpgrade {p : Provider S} (ok : Laws p) (k : K70.Rights.Key) :
    ¬ binary p (exactlyOnce k.address) (emit (erase (retryOK k.address).1)) := by
  intro h
  obtain ⟨r,law,_,eq⟩ := h (deny .close) ⟨k,.loan,0⟩ ⟨rfl,rfl⟩
  dsimp only at eq
  rw [optimized,preserve ok] at eq
  have len := congrArg (fun z => z.log.length) eq
  have wrong := len.trans law.2
  simp [forget,retryOK,combined,K72.bind,retry,lower,recover,request,K72.run,
    deny,pushEvent,after,input] at wrong

end Research.K76.Link

namespace Research.K76.Polar
open K6.BindingTime
-- Allocation before or after the probe. Both execute the main request once.
def sample : K5.Arg := ⟨true,false⟩
def events (t : K5.Program K5.Arg 0) :=
  (run (Alloc.handler .direct) (Alloc.encode K5.address t) K5.initial).map Prod.fst

theorem timing :
    events (bound sample 42 [9]) ≠ events (suspended sample 42 [9]) := by
  unfold events
  rw [Alloc.agrees,Alloc.agrees]
  decide

-- A pure return is substitutable, but erasing a result does not erase its request.
theorem leftUnit {J : Interface I} {V W : I → Type} {i : I} (v : V i)
    (k : ∀ j, V j → Comp J W j) : K76.bind (.ret v) k = k i v := rfl

theorem wpBind {J : Interface I} {S V W : I → Type} {i : I}
    (h : Handler J S W E Z) (x : Comp J V i) (k : ∀ j, V j → Comp J W j)
    (s : S i) (Q : List E × Z → Prop) :
    wp h (K76.bind x k) s Q ↔
      wp (V := V) (Z := Σ j, V j × S j)
        ⟨h.step,fun {j} v u => ⟨j,v,u⟩⟩ x s
        (fun z => wp h (k z.2.1 z.2.2.1) z.2.2.2 (fun y => Q (z.1 ++ y.1,y.2))) := by
  induction x generalizing Q with
  | ret => simp [wp,K76.bind]
  | ask c f ih =>
    simp only [wp,K76.bind]
    cases h.step c s with
    | none => rfl
    | some v =>
      obtain ⟨r,e,t⟩ := v
      exact ih r t (Q ∘ prepend e)
end Research.K76.Polar
