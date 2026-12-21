import research.K9
import research.Transform

namespace Research.T8
open K81 K81.Ticket K84 K76 OpenBoundary
variable {V : Public → Type}

-- No relation, proof, claim, argument name, source term or audit function
-- in the instructions. Preserve the actual request and both continuations.
inductive Bin (V : Public → Type) where
  | stop (z : Result V)
  | send (code : Option Yuta.K7.Code) (rest : Bin V)
  | choose (n : Nat) (no yes : Bin V)

def emit {i} : Comp low (Out Private.boundary V) i → Bin V
  | .ret v => .stop (unpack v)
  | .ask (.take _ x) k => .send (Yuta.K7.compile 20 ctx x.term) (emit (k ()))
  | .ask (.settle n) k => .choose n (emit (k false)) (emit (k true))

def accepts (c : Option Yuta.K7.Code) (a : Nat) :=
  match c.bind (Yuta.K7.run 12 [.atom a]) with
  | some (.pair (some (.atom b)) none) => decide (b = a)
  | _ => false

def exec (a : Nat → Bool) : Bin V → Ledger → Option (List (Option Bool) × Result V × Ledger)
  | .stop v,l => some ([],v,l)
  | .send c k,l => if accepts c l.key.address then
      (exec a k (take l)).map (prepend none) else none
  | .choose n x y,l =>
    (if a n then exec a y (settle l true) else exec a x (settle l false)).map (prepend (some (a n)))

theorem erase (p : Comp low (Out Private.boundary V) i) (a : Nat → Bool)
    (l : Ledger) (h : audit p = true) :
    exec a (emit p) l = run (K9.vm V a) p l := by
  induction p generalizing l with
  | ret x => cases x; rfl
  | ask c k ih =>
    cases c with
    | take m x =>
      obtain ⟨checked,rest⟩ := Bool.and_eq_true _ _ |>.mp h
      change inspect m x = true at checked
      erw [emit,exec,run]
      have step : (K9.vm V a).step (Micro.take m x) l =
          (if addressOK x l.key.address then some ⟨(),none,take l⟩ else none) := by
        unfold K9.vm
        dsimp
        rw [checked]
        rfl
      erw [step]
      change (if addressOK x l.key.address then _ else _) = _
      cases q : addressOK x l.key.address with
      | false => rfl
      | true => exact congrArg (Option.map (prepend none)) (ih () _ rest)
    | settle m =>
      have valid := (Bool.and_eq_true _ _).mp h
      erw [emit,exec,run]
      simp only [K9.vm]
      cases q : a m with
      | false => exact congrArg (Option.map (prepend (some false))) (ih false _ valid.1)
      | true => exact congrArg (Option.map (prepend (some true))) (ih true _ valid.2)

theorem preserves (p : Comp high V i) (a : Nat → Bool) (l : Ledger)
    {f : Shares.Part (n+1)} (inv : Inv f (.boundary i) l)
    (ok : wpOf d (fun _ _ _ => True) p ()) :
    ∃ tr z final, exec a (emit (lower (translate fresh) p)) l = some (tr,z,final) ∧
      run (upper V a) p () = some (observe (tr,z)) ∧
      Inv f (.boundary z.1) final ∧ final.key.address = l.key.address := by
  simp only [erase _ a l (Ticket.link p ok)]
  exact K9.execute p a l inv ok

-- An invalid zero report emits the same instructions. Gate emission.
def forged (n : Nat) : Arg := {fresh n with report := K80.nilD}
theorem collision (n : Nat) :
    inspect n (forged n) = false ∧
    Yuta.K7.compile 20 ctx (forged n).term = Yuta.K7.compile 20 ctx (fresh n).term := by
  exact ⟨Bool.eq_false_iff.mpr (fun h => (by have z := (noFalseZero h).1; contradiction)),rfl⟩
end Research.T8

namespace Research.T8
open K81 K81.Ticket K84 K76
variable {V : Public → Type}
def checked (p : Comp low (Out Private.boundary V) i) : Option (Bin V) :=
  if audit p then some (emit p) else none

theorem checkedSound (p : Comp low (Out Private.boundary V) i)
    (h : checked p = some b) (a : Nat → Bool) (l : Ledger) :
    exec a b l = run (K9.vm V a) p l := by
  unfold checked at h
  split at h
  · rename_i ok
    cases h
    exact erase p a l ok
  · contradiction
end Research.T8

namespace Research.T8
open K81 K81.Ticket K84 K76 Transform
variable {V : Public → Type}

-- Pin the output obligation to the exact source, not just to "some audited tree".
def release (p : Comp low (Out Private.boundary V) i) :
    Pass (pure Unit (fun _ => audit p = true))
      (pure (Bin V) (fun b => ∀ a l, exec a b l = run (K9.vm V a) p l)) :=
  ⟨fun _ => emit p,fun _ h => ⟨fun _ _ => erase p _ _ h.down⟩⟩
end Research.T8
