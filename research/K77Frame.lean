import research.K77Linear
import research.IS1
import research.K76Resource

namespace Research.K77.Frame
open K71 K72 K70.Rights K76.Shares

-- full counts the aggregate inventory of the cell, including provider
-- reserve or both loan fragments. It is not a client's authorization.
def install (other : Current) (k : Key) : Current :=
  fun i => if i = k.address then k else other i
def Safe (other : Current) (frame : Part (n+1)) (w : World) :=
  K76.Shares.valid (install other w.k) (add (full w.k) frame)

theorem advanceEq (other : Current) (k : Key) :
    advance (install other k) k = install other (next k) := by
  funext i
  by_cases e : i = k.address <;> simp [advance,install,next,e]

theorem stepSafe (a : Nat) (o : Op) (h : spec w a o = some (v,u))
    (safe : Safe other frame w) : Safe other frame u := by
  have moved := K76.Shares.recover (install other w.k) w.k frame safe
  rw [advanceEq] at moved
  unfold spec at h
  split at h
  · contradiction
  split at h <;> cases h <;> first | exact safe | exact moved

-- The representation is arbitrary and may be many-to-many. A successful
-- abstract step requires a matching reply; a refusal cannot mutate this handler.
def Sim (R : World → S → Prop) (f : Exec S) :=
  ∀ w s, R w s → ∀ a o,
    match spec w a o with
    | none => f s a o = none
    | some (v,u) => ∃ d, f s a o = some (v,d) ∧ R u d

def Matches (R : World → S → Prop) (other : Current) (frame : Part (n+1))
    (x : Result World Phase) (y : Result S Phase) :=
  x.log = y.log ∧ x.result = y.result ∧ R x.state y.state ∧ Safe other frame x.state

theorem liftRun {R : World → S → Prop} {f : Exec S} (law : Sim R f)
    (a : Allow) (t : Program) (rel : R w s) (safe : Safe other frame w) :
    Matches R other frame (run spec a w t) (run f a s t) := by
  induction t generalizing w s with
  | ret => exact ⟨rfl,rfl,rel,safe⟩
  | ask o p y n iy ine =>
    have prior := ine rel safe
    cases e : a o p with
    | false => simpa [run,e,Matches,pushEvent] using prior
    | true =>
      have l := law w s rel p o
      cases q : spec w p o with
      | none =>
        rw [q] at l
        change f s p o = none at l
        simpa [run,e,q,l,Matches,pushEvent] using prior
      | some z =>
        obtain ⟨v,u⟩ := z
        rw [q] at l
        obtain ⟨d,ed,rd⟩ := l
        simpa [run,e,q,ed,Matches,pushEvent] using iy rd (stepSafe p o q safe)

-- A private operation counter allows multiple representations.
structure StorePlus where
  base : Store
  calls : Nat
def Rep (w : World) (s : StorePlus) := s.base = primary.erase w
def counted (s : StorePlus) (p : Nat) (o : Op) :=
  (direct s.base p o).map fun (v,u) => (v,StorePlus.mk u (s.calls + 1))

theorem countedOK : Sim Rep counted := by
  rintro w ⟨s,n⟩ e p o
  change s = primary.erase w at e
  subst s
  have l := firstOK.simulate w p o
  change direct (primary.erase w) p o = _ at l
  cases h : spec w p o with
  | none => simp [counted,l,h]
  | some z =>
    obtain ⟨v,u⟩ := z
    exact ⟨⟨primary.erase u,n+1⟩,by simp [counted,l,h],rfl⟩

theorem notGraph (w : World) :
    ∃ a b, Rep w a ∧ Rep w b ∧ a ≠ b :=
  ⟨⟨primary.erase w,0⟩,⟨primary.erase w,1⟩,rfl,rfl,by simp⟩

theorem product {R : World → S → Prop} {f : Exec S} (law : Sim R f)
    (a : Allow) (t : Plan w.phase) (rel : R w s) (safe : Safe other frame w) :
    let x := run spec a w (lower t)
    let y := execute f a s (emit (erase (lower t)))
    x.log = y.log ∧ x.state.phase = x.result ∧ R x.state y.state ∧ Safe other frame x.state := by
  have forget (p : Program) (z : S) :
      run f a z (erase p) = ⟨(run f a z p).log,(run f a z p).state,()⟩ := by
    induction p generalizing z with
    | ret => rfl
    | ask o b y n iy ine =>
      simp only [erase,run]
      cases (if a o b then f z b o else none) with
      | none => simp [ine,pushEvent]
      | some v => obtain ⟨v,u⟩ := v; simp [iy,pushEvent]
  obtain ⟨log,_,rep,fr⟩ := liftRun law a (lower t) rel safe
  simp only [optimized,forget]
  exact ⟨log,post _ _ _ (lowerValid t),rep,fr⟩
end Research.K77.Frame

namespace Research.K77.Frame
open K71 K72 K76.Indexed Yuta.K7
abbrev Work (n : Nat) := Linear.Job signature n

-- The control plan alone can be compiled by K72. The K7 result still
-- belongs to the source runner, so retain a witness of the selected leaf.
def control {p : Phase} : Work n p → Plan p
  | .ret _ => .ret _
  | .ask (.issue o a) k => .ask o a (fun b => control (k b))

def runner (f : Exec S) (a : Allow) :
    K76.Handler signature (fun _ => S) (fun _ => Term n) Event (Phase × Term n) where
  step := (handler f a).step
  finish := fun {i} x _ => (i,x)

theorem leaf (f : Exec S) (a : Allow) (t : Work n p) (s : S) :
    ∃ x, K76.run (runner f a) t s =
      some ((run f a s (lower (control t))).log,(run f a s (lower (control t))).result,x) := by
  induction t generalizing s with
  | ret v => exact ⟨v,rfl⟩
  | ask c k ih =>
    change Cmd _ at c
    cases c with
    | issue o b =>
      erw [control.eq_def]; rw [lower,K72.run]
      erw [K76.run]
      have e : (runner (n := n) f a).step (Cmd.issue o b) s =
          match (if a o b then f s b o else none) with
          | none => some ⟨false,(o,b,none),s⟩
          | some (v,u) => some ⟨true,(o,b,some v),u⟩ := rfl
      erw [e]
      cases (if a o b then f s b o else none) with
      | none =>
        obtain ⟨x,h⟩ := ih false s
        exact ⟨x,congrArg (Option.map (K76.prepend (o,b,none))) h⟩
      | some z =>
        obtain ⟨v,u⟩ := z
        obtain ⟨x,h⟩ := ih true u
        exact ⟨x,congrArg (Option.map (K76.prepend (o,b,some v))) h⟩

theorem checkedRun {R : World → S → Prop} {f : Exec S} (law : Sim R f)
    (a : Allow) (t : Work n w.phase) (rel : R w s) (safe : Safe other frame w)
    {P : Phase → Term n → Prop} (checked : Linear.allExits P t) :
    let x := run spec a w (lower (control t))
    let y := execute f a s (emit (erase (lower (control t))))
    ∃ v, K76.run (runner spec a) t w = some (y.log,x.state.phase,v) ∧
      P x.state.phase v ∧ R x.state y.state ∧ Safe other frame x.state := by
  obtain ⟨log,phase,rep,fr⟩ := product law a (control t) rel safe
  obtain ⟨v,e⟩ := leaf spec a t w
  have ok := Linear.selected t checked (runner spec a) (fun _ _ _ => rfl) w e
  dsimp only
  rw [phase,← log]
  exact ⟨v,e,ok,rep,fr⟩
end Research.K77.Frame
