import research.K76Interaction

namespace B57
open Research.K76
variable {I : Type} {J : Interface I} {S V U : I → Type} {i : I}

-- A successful step must supply the resource at precisely the successor
-- index selected by the answer. A blocked request has not consumed it.
abbrev Step (J : Interface I) (S : I → Type) :=
  ∀ {i}, (c : J.Cmd i) → S i → Option (Σ r : J.Reply c, S (J.next c r))

structure Rest (J : Interface I) (S V : I → Type) where
  idx : I
  state : S idx
  task : Comp J V idx
  spare : Nat

def drive (h : Step J S) : Nat → {i : I} → S i → Comp J V i → Rest J S V
  | 0, i,s,p => ⟨i,s,p,0⟩
  | n+1,i,s,.ret v => ⟨i,s,.ret v,n+1⟩
  | n+1,i,s,.ask c k =>
    match h c s with
    | none => ⟨i,s,.ask c k,n+1⟩
    | some ⟨r,t⟩ => drive h n t (k r)

def resume (h : Step J S) (n : Nat) (q : Rest J S V) :=
  drive h (q.spare+n) q.state q.task

theorem split (h : Step J S) (a b : Nat) (s : S i) (p : Comp J V i) :
    resume h b (drive h a s p) = drive h (a+b) s p := by
  induction a generalizing i with
  | zero => simp [drive,resume]
  | succ a ih =>
    cases p with
    | ret => simp [drive,resume,Nat.succ_add]
    | ask c k =>
      cases e : h c s with
      | none => rw [drive,e]; simp [resume,Nat.succ_add,drive,e]
      | some z => obtain ⟨r,t⟩ := z; simpa only [Nat.succ_add,drive,e] using ih t (k r)

def after (h : Step J S) (q : Rest J S V) (f : ∀ j, V j → Comp J U j) : Rest J S U :=
  drive h q.spare q.state (bind q.task f)

theorem sequential (h : Step J S) (a : Nat) (s : S i) (p : Comp J V i)
    (f : ∀ j, V j → Comp J U j) :
    drive h a s (bind p f) = after h (drive h a s p) f := by
  induction a generalizing i with
  | zero => rfl
  | succ a ih =>
    cases p with
    | ret => rfl
    | ask c k =>
      cases e : h c s with
      | none => rw [Research.K76.bind,drive,e,drive,e]; simp [after,Research.K76.bind,drive,e]
      | some z => obtain ⟨r,t⟩ := z; simpa only [Research.K76.bind,drive,e] using ih t (k r)

theorem invariant (h : Step J S) (P : ∀ j, S j → Prop)
    (stable : ∀ j (c : J.Cmd j) (s : S j) r t,
      P j s → h c s = some ⟨r,t⟩ → P (J.next c r) t)
    (n : Nat) (s : S i) (p : Comp J V i) (ok : P i s) :
    let q := drive h n s p
    P q.idx q.state := by
  induction n generalizing i with
  | zero => exact ok
  | succ n ih =>
    cases p with
    | ret => exact ok
    | ask c k =>
      rw [drive]; cases e : h c s with
      | none => simpa [drive,e] using ok
      | some z =>
        obtain ⟨r,t⟩ := z
        simpa only [drive,e] using ih t (k r) (stable _ c s r t ok e)
end B57
