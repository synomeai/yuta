import research.K76Link

-- Independent reconstruction of IS-1. Shared definitions live in K76Interaction.
namespace Research.K76
variable {I : Type} {J : Interface I} {V U W : I → Type} {i : I}

theorem bindAssoc (x : Comp J V i) (f : ∀ j, V j → Comp J U j)
    (g : ∀ j, U j → Comp J W j) :
    bind (bind x f) g = bind x (fun j v => bind (f j v) g) := by
  induction x with
  | ret => rfl
  | ask c k ih =>
    simp only [bind]
    exact congrArg (Comp.ask c) (funext ih)

theorem rightUnit (x : Comp J V i) : bind x (fun _ v => .ret v) = x := by
  induction x with
  | ret => rfl
  | ask c k ih =>
    simp only [bind]
    exact congrArg (Comp.ask c) (funext ih)

namespace Alloc
open Linked K6.BindingTime K6.Buffer
theorem image {n : Nat} {u : K5.Program K5.Arg n} (img : K5.Image g b s u) (a : Packet (n+1)) :
    run (handler b) (encode K5.address u) a = img.run a := by
  rw [agrees,img.agrees]

theorem saved (img : K5.Image .available b s (bound x len vs))
    {a : Packet 1} {f} (h : Backed (K5.ctx 0) a f)
    (vacant : (a.heap (K5.address x)).value = none) (bytes : Vector UInt8 len) :
    ∃ d : Packet 2, ∃ q : Parcel d (K5.address x),
      readTwice q = (len,len) ∧
      (∃ buf : Owned d (K5.address x) len, q = ⟨len,buf⟩ ∧ buf.bytes = bytes) ∧
      run (handler b) (encode K5.address (bound x len vs)) a =
        some (.alloc b (K5.address x) len (some (d.slots 0)) ::
          (denials b (K5.address x) vs ++ [.free b (d.slots 0)]),pop d) ∧
      ((pop d).heap (K5.address x)).gen = (a.heap (K5.address x)).gen + 1 := by
  obtain ⟨d,q,_,r,data,e,_,_,gen⟩ := K6.BindingTime.saved img h vacant bytes
  exact ⟨d,q,r,data,(agrees _ _ _ _).trans ((img.agrees a).symm.trans e),gen⟩
theorem refused (img : K5.Image .available b s (bound x len vs))
    {a : Packet 1} {z} (busy : (a.heap (K5.address x)).value = some z) :
    run (handler b) (encode K5.address (bound x len vs)) a =
      some (denials b (K5.address x) (len :: vs),a) := by
  rw [agrees,← img.agrees,K6.BindingTime.refused img busy]
end Alloc

namespace Indexed
open K71 K72

-- Raw trees use Loan.signature. Valid programs expose the phase at the boundary.
inductive Cmd : Phase → Type where
  | issue (o : Op) (a : Nat) : Cmd (input o)
def signature : Interface Phase where
  Cmd := Cmd
  Reply _ := Bool
  next
    | .issue o _, r => after o r

abbrev Job := Comp signature (fun _ => Unit)
def encode {p} : Plan p → Job p
  | .ret _ => .ret ()
  | .ask o a k => .ask (Cmd.issue o a) (fun b => encode (k b))

def handler (f : Exec S) (allow : Allow) :
    Handler signature (fun _ => S) (fun _ => Unit) Event (S × Phase) where
  step := by
    intro i c w
    change Cmd i at c
    cases c with
    | issue o a =>
      exact match (if allow o a then f w a o else none) with
        | none => some ⟨false,(o,a,none),w⟩
        | some (v,u) => some ⟨true,(o,a,some v),u⟩
  finish := fun {i} _ s => (s,i)

def observe (r : Result S Phase) := (r.log,r.state,r.result)

theorem agrees (f : Exec S) (allow : Allow) (t : Plan p) (s : S) :
    K76.run (handler f allow) (encode t) s = some (observe (K72.run f allow s (lower t))) := by
  induction t generalizing s with
  | ret => rfl
  | ask o a k ih =>
    rw [encode,lower,K72.run]
    erw [K76.run]
    have e : (handler f allow).step (Cmd.issue o a) s =
        match (if allow o a then f s a o else none) with
        | none => some ⟨false,(o,a,none),s⟩
        | some (v,u) => some ⟨true,(o,a,some v),u⟩ := rfl
    erw [e]
    cases (if allow o a then f s a o else none) with
    | none => exact congrArg (Option.map (prepend (o,a,none))) (ih false s)
    | some z =>
      obtain ⟨r,u⟩ := z
      exact congrArg (Option.map (prepend (o,a,some r))) (ih true u)

-- Static phase, abstract world, provider representation. The witness is
-- the abstract run. It validates the exit even if the provider erases epochs.
theorem layers {b : Provider S} (ok : Laws b) (allow : Allow) (w : World) (t : Plan w.phase) :
    ∃ r : Result World Phase, r.state.phase = r.result ∧
      K76.run (handler spec allow) (encode t) w = some (observe r) ∧
      K76.run (handler b.run allow) (encode t) (b.erase w) =
        some (r.log,b.erase r.state,r.result) ∧
      execute b.run allow (b.erase w) (emit (erase (lower t))) = forget b r := by
  refine ⟨_,post allow w (lower t) (lowerValid t),agrees _ _ _ _,?_,?_⟩
  · rw [agrees]
    have aux (u : Program) (s : World) :
        K72.run b.run allow (b.erase s) u =
          K75.Family.projectResult b (K72.run spec allow s u) := by
      induction u generalizing s with
      | ret => rfl
      | ask o a y n iy ine =>
        cases e : allow o a
        · simp [K72.run,e,ine,K75.Family.projectResult,pushEvent]
        · cases q : spec s a o with
          | none => simp [K72.run,e,q,ok.simulate,ine,K75.Family.projectResult,pushEvent]
          | some z =>
            obtain ⟨v,d⟩ := z
            simp [K72.run,e,q,ok.simulate,iy,K75.Family.projectResult,pushEvent]
    rw [aux]; rfl
  · rw [optimized,preserve ok]

theorem verified (v : K74.State.Verified c) (a : Allow) (w : World) (h : c.pre a w) :
    ∃ t : Plan w.phase, lower t = v.1 ∧
      wp (handler spec a) (encode t) w (Loan.postAt c a w) := by
  obtain ⟨ok,law⟩ := v.2.down a w h
  obtain ⟨t,e⟩ := represent _ ok
  refine ⟨t,e,(wpExact _ _ _ _).mpr ⟨_,agrees _ _ _ _,?_⟩⟩
  rw [e]; exact law
end Indexed
end Research.K76

namespace Research.K76
-- A weakest precondition over all initial states, including handler failure.
theorem weakest {J : Interface I} {V S : I → Type} (h : Handler J S V E Z)
    (x : Comp J V i) (P : S i → Prop) (Q : List E × Z → Prop) :
    (∀ s, P s → wp h x s Q) ↔
    (∀ s, P s → ∃ z, run h x s = some z ∧ Q z) := by
  simp only [wpExact]

-- For an unspecified provider quantify over every admissible handler.
-- Require a witness as well, so an empty set of providers cannot prove anything.
def robust {J : Interface I} {V S : I → Type} (allowed : Handler J S V E Z → Prop)
    (x : Comp J V i) (s : S i) (Q : List E × Z → Prop) :=
  (∃ h, allowed h) ∧ ∀ h, allowed h → wp h x s Q

theorem robustRuns {J : Interface I} {V S : I → Type} (allowed : Handler J S V E Z → Prop)
    (x : Comp J V i) (s : S i) (Q : List E × Z → Prop) :
    robust allowed x s Q ↔ (∃ h, allowed h) ∧
      ∀ h, allowed h → ∃ z, run h x s = some z ∧ Q z := by
  simp only [robust,wpExact]
end Research.K76

namespace Research.K76.ValueReply
open K71 K72 K75.Family

-- Same command index, now the continuation can use the returned value.
def signature : Interface Phase where
  Cmd := Indexed.Cmd
  Reply _ := Option Answer
  next
    | .issue o _, r => after o r.isSome

abbrev Job := Comp signature (fun _ => Unit)
def encode {p} (t : Live p) : Job p :=
  match t with
  | .node (Label.stop q) _ => .ret ()
  | .node (Label.request o a) k => .ask (Indexed.Cmd.issue o a) fun r => encode (k r)

def handler (f : Exec S) :
    Handler signature (fun _ => S) (fun _ => Unit) Event (S × Phase) where
  step := by
    intro i c w
    change Indexed.Cmd i at c
    cases c with
    | issue o a =>
      exact match f w a o with
        | none => some ⟨none,(o,a,none),w⟩
        | some (v,u) => some ⟨some v,(o,a,some v),u⟩
  finish := fun {i} _ s => (s,i)

theorem agrees (f : Exec S) (t : Live p) (s : S) :
    K76.run (handler f) (encode t) s = some (Indexed.observe (drive f t s)) := by
  induction t generalizing s with
  | node tag k ih =>
    change Label at tag
    cases tag with
    | stop q => rfl
    | request o a =>
      change K76.run (handler f) (.ask (Indexed.Cmd.issue o a) fun r => encode (k r)) s =
        some (Indexed.observe (step f o a (fun r => drive f (k r)) s))
      erw [K76.run]
      have e : (handler f).step (Indexed.Cmd.issue o a) s =
          match f s a o with
          | none => some ⟨none,(o,a,none),s⟩
          | some (v,u) => some ⟨some v,(o,a,some v),u⟩ := rfl
      erw [e]
      unfold step
      cases f s a o with
      | none => exact congrArg (Option.map (prepend (o,a,none))) (ih none s)
      | some z =>
        obtain ⟨r,u⟩ := z
        exact congrArg (Option.map (prepend (o,a,some r))) (ih (some r) u)
end Research.K76.ValueReply
