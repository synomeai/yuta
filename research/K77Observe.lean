import research.IS1

namespace Research.K77.Observe
open K71 K72 K74.State K70.Rights
variable {O : Type}

def WP (a : Allow) (w : World) (t : Program) (obs : Result World Phase → O) (Q : O → Prop) :=
  K76.wp (K76.Loan.handler a) (K76.Loan.encode t) w (fun z => Q (obs ⟨z.1,z.2.1,z.2.2⟩))

theorem wpEq (a : Allow) (w : World) (t : Program) (obs : Result World Phase → O) (Q : O → Prop) :
    WP a w t obs Q ↔ Q (obs (run spec a w t)) := by
  simp [WP,K76.wpExact,K76.Loan.agrees,K76.Loan.observe]

def Preserves (a : Allow) (w : World) (t u : Program) (obs : Result World Phase → O) :=
  ∀ Q, WP a w t obs Q → WP a w u obs Q

theorem exactObs (a : Allow) (w : World) (t u : Program) (obs : Result World Phase → O) :
    Preserves a w t u obs ↔ obs (run spec a w t) = obs (run spec a w u) := by
  simp only [Preserves,wpEq]
  exact ⟨fun h => h (fun y => obs (run spec a w t) = y) rfl,fun e _ h => e ▸ h⟩

def finalView (x : Result World Phase) := (x.state,x.result)
theorem finalOK (a : Allow) (k : Key) (v : Nat) :
    Preserves a ⟨k,.loan,v⟩ (onceOK k.address).1 (retryOK k.address).1 finalView := by
  rw [exactObs]
  cases f : a .close k.address <;>
    simp [finalView,onceOK,retryOK,run,combined,K72.bind,retry,lower,recover,request,
      spec,f,pushEvent,after,input,output]

theorem logFails (k : Key) (v : Nat) :
    ¬ Preserves (deny .close) ⟨k,.loan,v⟩ (onceOK k.address).1 (retryOK k.address).1
      (fun x => x.log) := by
  rw [exactObs]
  exact different k v

-- Advance the policy after every request, including refusals.
def drive (a : Nat → Allow) (i : Nat) (w : World) : Program → Result World Phase
  | .ret p => ⟨[],w,p⟩
  | .ask o b y n =>
    match (if a i o b then spec w b o else none) with
    | none => pushEvent (o,b,none) (drive a (i+1) w n)
    | some (v,u) => pushEvent (o,b,some v) (drive a (i+1) u y)

theorem fixed (a : Allow) (i : Nat) (w : World) (p : Program) :
    drive (fun _ => a) i w p = run spec a w p := by
  induction p generalizing i w with
  | ret => rfl
  | ask o b y n iy ine =>
    simp only [drive,run]
    cases (if a o b then spec w b o else none) <;> simp [iy,ine]

def transient : Nat → Allow
  | 0 => deny .close
  | _+1 => allowAll

theorem policyMatters (k : Key) (v : Nat) :
    let w : World := ⟨k,.loan,v⟩
    (drive transient 0 w (onceOK k.address).1).result = .loan ∧
    (drive transient 0 w (retryOK k.address).1).result = .owned := by
  simp [onceOK,retryOK,drive,transient,deny,allowAll,combined,K72.bind,retry,lower,
    recover,request,spec,pushEvent,after,input,output]

-- Quantifying the environment separately loses the same-schedule guarantee.
def possible (w : World) (p : Program) (q : Phase) :=
  ∃ a, (drive a 0 w p).result = q

theorem possibilities (k : Key) (v : Nat) :
    let w : World := ⟨k,.loan,v⟩
    possible w (onceOK k.address).1 = possible w (retryOK k.address).1 := by
  funext q
  apply propext
  constructor
  · rintro ⟨a,h⟩
    refine ⟨fun _ => a 0,?_⟩
    rw [fixed,← h]
    have eq := congrArg Prod.snd ((exactObs ..).mp (finalOK (a 0) k v))
    change (run spec (a 0) _ _).result = (run spec (a 0) _ _).result at eq
    rw [← eq]
    simp only [run,drive,onceOK,lower,recover,request]; split <;> simp_all
  · rintro ⟨a,h⟩
    refine ⟨fun _ _ _ => a 0 .close k.address || a 1 .close k.address,?_⟩
    rw [← h]
    cases e : a 0 .close k.address <;> cases f : a 1 .close k.address <;>
      simp [onceOK,retryOK,drive,combined,K72.bind,retry,lower,recover,request,spec,
        pushEvent,after,input,output,e,f]

inductive End where
  | done (p : Phase)
  | diverge
  | stuck

def safe (Q : Phase → Prop) : End → Prop
  | .done p => Q p
  | .diverge => True
  | .stuck => False

def partialOK (b : End → Prop) (Q : Phase → Prop) := (∃ x, b x) ∧ ∀ x, b x → safe Q x
def totalOK (b : End → Prop) (Q : Phase → Prop) :=
  (∃ x, b x) ∧ ∀ x, b x → ∃ p, x = .done p ∧ Q p

-- Denotational model of unbounded retry. No recursion in K7.
def untilGranted (s : Nat → Bool) (x : End) :=
  (x = .done .owned ∧ ∃ i, s i = true) ∨ (x = .diverge ∧ ∀ i, s i = false)

theorem progress (s : Nat → Bool) :
    totalOK (untilGranted s) (· = .owned) ↔ ∃ i, s i = true := by
  constructor
  · rintro ⟨⟨x,h⟩,all⟩
    obtain ⟨p,rfl,rfl⟩ := all x h
    simpa [untilGranted] using h
  · rintro ⟨i,e⟩
    refine ⟨⟨_,Or.inl ⟨rfl,i,e⟩⟩,?_⟩
    rintro x (⟨rfl,_⟩|⟨_,never⟩)
    · exact ⟨_,rfl,rfl⟩
    · exact absurd (never i) (by simp [e])

theorem forever :
    partialOK (untilGranted (fun _ => false)) (· = .owned) ∧
    ¬ totalOK (untilGranted (fun _ => false)) (· = .owned) := by
  simp [progress,partialOK,untilGranted,safe]
end Research.K77.Observe
