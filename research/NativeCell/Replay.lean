import Yuta.Ownership.Ownership

/-! Replay observations for one sequential, nonpersistent object address.
A count is the number of strong references, never the number of tickets.
The observer must distinguish final reclamation from a live header. -/
namespace Research.Ownership.NativeCell

inductive Event where
  | make (generation value count : Nat)
  | retain (count : Nat)
  | drop (count : Nat)
  | reclaimed

/-- A closed recording starts at an unused address and ends without a leak.
Generation is ghost state, advanced only on observed reclamation. -/
def accepts (g rc : Nat) : List Event → Bool
  | [] => rc == 0
  | .make k _ n :: es => rc == 0 && k == g && n == 1 && accepts g 1 es
  | .retain n :: es => 0 < rc && n == rc + 1 && accepts g n es
  | .drop n :: es => 0 < n && rc == n + 1 && accepts g n es
  | .reclaimed :: es => rc == 1 && accepts (g+1) 0 es

def Fits (h : Heap) (a : Rights) (p g rc : Nat) : Prop :=
  (h p).gen = g ∧
  if rc = 0 then (h p).value = none ∧ a p = none
  else a p = some g

/-- The exact projected history, including payloads and unchanged shared states.
The empty suffix identifies the final heap and rights. -/
def Projects (p : Addr) (last : Heap) (out : Rights) :
    List Event → Heap → Rights → Prop
  | [], h, a => h = last ∧ a = out
  | .make k v _ :: es, h, a =>
    (h p).gen = k ∧ ∃ s b, alloc h a p v = some (s,b) ∧ Projects p last out es s b
  | .retain _ :: es, h, a | .drop _ :: es, h, a =>
    a p = some (h p).gen ∧ Projects p last out es h a
  | .reclaimed :: es, h, a =>
    a p = some (h p).gen ∧ Projects p last out es (free h p) (put a p none)

/-- Retain and nonfinal drop stutter in the exclusive-ticket semantics.
An accepted recording yields a trace even in an arbitrary disjoint frame. -/
theorem sound {es : List Event} {h : Heap} {a f : Rights} {p g rc : Nat}
    (ok : accepts g rc es) (valid : Valid h a f) (fit : Fits h a p g rc) :
    ∃ h' a', Projects p h' a' es h a ∧ Trace h a h' a' ∧ Valid h' a' f ∧ (h' p).value = none ∧ a' p = none ∧
      (h' p).gen = g + (es.filter (fun e => match e with | .reclaimed => true | _ => false)).length := by
  induction es generalizing h a g rc with
  | nil =>
    simp [accepts] at ok
    subst rc
    exact ⟨h,a,by simp [Projects],.done,valid,fit.2.1,fit.2.2,fit.1⟩
  | cons e es ih =>
    cases e with
    | make k v n =>
      simp [accepts] at ok
      obtain ⟨⟨⟨rfl,rfl⟩,rfl⟩,tail⟩ := ok
      have step : alloc h a p v = some (put h p ⟨(h p).gen,some v⟩,put a p (some (h p).gen)) := by
        simp [alloc,show (h p).value = none from fit.2.1]
      obtain ⟨s,b,proj,tr,endOk,rest⟩ := ih tail (allocValid valid step).1
        (by simp [Fits,put,fit.1])
      exact ⟨s,b,⟨fit.1,_,_,step,proj⟩,.more (.issue step) tr,endOk,by simpa using rest⟩
    | retain n | drop n =>
      simp [accepts] at ok
      obtain ⟨⟨pos,eq⟩,tail⟩ := ok
      have old : rc ≠ 0 := by omega
      have new : n ≠ 0 := by omega
      obtain ⟨s,b,proj,tr,rest⟩ := ih tail valid (by simpa [Fits,old,new] using fit)
      have tk : a p = some (h p).gen := by simpa [fit.1,old] using fit.2
      exact ⟨s,b,⟨tk,proj⟩,tr,by simpa using rest⟩
    | reclaimed =>
      simp [accepts] at ok
      obtain ⟨rfl,tail⟩ := ok
      have tk : a p = some g := fit.2
      obtain ⟨s,b,proj,tr,endOk,vac,absent,gen⟩ := ih tail (release valid tk)
        (by simp [Fits,free,put,fit.1])
      refine ⟨s,b,⟨by rw [fit.1]; exact tk,proj⟩,.more (.dispose tk) tr,endOk,vac,absent,?_⟩
      simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using gen

example : !accepts 0 0 [.make 0 7 1] := by decide
example : !accepts 0 0 [.make 0 7 1,.reclaimed,.reclaimed] := by decide
example : !accepts 0 0 [.make 0 7 1,.retain 3,.drop 1,.reclaimed] := by decide
example : !accepts 0 0 [.make 0 7 1,.retain 2,.reclaimed] := by decide
example : !accepts 0 0 [.make 0 7 1,.reclaimed,.make 0 9 1,.reclaimed] := by decide
example : accepts 0 0 [.make 0 7 1,.reclaimed,.make 1 9 1,.reclaimed] := by decide
#print axioms sound
end Research.Ownership.NativeCell
