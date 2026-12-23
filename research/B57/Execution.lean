import research.B57.Provider
namespace B57

-- One existing checked worker at the boundary. No recursive call is
-- scheduled until the matching reply has been chosen.
def issue (bin : YutaRun.Code) (fuel : Nat) (x : Nat) : Option Nat := do
  let [y] ← B56.execute bin (B56.encode [x]) fuel | none
  return y

def execute (bin : YutaRun.Code) (fuel : Nat) : Nat → World → Cursor → Option Snapshot
  | 0,w,q => some ⟨w,q,0⟩
  | n+1,w,.more (x::xs) => do
    let y ← issue bin fuel x
    match w.replies with
    | [] => return ⟨w,.more (x::xs),n+1⟩
    | r::_ => execute bin fuel n (update y r w) (advance (.more (x::xs)) r)
  | n+1,w,q => some ⟨w,q,n+1⟩

theorem issued (x : Nat) :
    ∃ m, ∀ k ≥ m, issue B56.binary k x = some (x+1) := by
  obtain ⟨m,h⟩ := B56.correct (B56.encode_ok [x])
  refine ⟨m,fun k hk => ?_⟩
  rw [issue,h k hk]
  rfl

theorem stopped (f n : Nat) (w : World) (e : Exit) :
    execute B56.binary f n w (.halt e) = some (run n w (.halt e)) := by
  cases n <;> rfl

theorem adequate (xs : List Nat) : ∃ m, ∀ k ≥ m, ∀ n w,
    execute B56.binary k n w (.more xs) = some (run n w (.more xs)) := by
  induction xs with
  | nil => exact ⟨0,fun _ _ n _ => by cases n <;> rfl⟩
  | cons x xs ih =>
    obtain ⟨m,h⟩ := issued x
    obtain ⟨l,a⟩ := ih
    refine ⟨max m l,fun k hk n w => ?_⟩
    cases n with
    | zero => rfl
    | succ n =>
      rw [execute,h k (by omega)]
      obtain ⟨c,rs,log⟩ := w
      cases rs with
      | nil => rfl
      | cons r rs =>
        cases r with
        | grant => exact a k (by omega) n (update (x+1) .grant ⟨c,.grant::rs,log⟩)
        | deny => exact stopped k n (update (x+1) .deny ⟨c,.deny::rs,log⟩) (.denied (x::xs))
        | revoked => exact stopped k n (update (x+1) .revoked ⟨c,.revoked::rs,log⟩) (.canceled (x::xs))

-- No premise on the cost of the tail. This is stronger than adequate.
theorem early (x : Nat) (xs : List Nat) (c : Nat) (rs : List Answer) (n k : Nat)
    (ok : issue B56.binary k x = some (x+1)) :
    execute B56.binary k (n+1) ⟨c,.deny::rs,[]⟩ (.more (x::xs)) =
      some ⟨⟨c,rs,[(x+1,.deny)]⟩,.halt (.denied (x::xs)),n⟩ := by
  rw [execute,ok]
  cases n <;> rfl

open Provider
theorem pipeline :
    ∃ bin, B54.compile B56.ds B56.worker = .ok bin ∧ B55.nodes bin = 62 ∧
    ∀ xs, ∃ m, ∀ k ≥ m, ∀ t c es,
      let s := initial t xs c
      let rs := answers s es
      execute bin k rs.length ⟨c,rs,[]⟩ (.more xs) = some (observe (exec s es)) := by
  refine ⟨B56.binary,B56.compiled,B56.size,fun xs => ?_⟩
  obtain ⟨m,h⟩ := adequate xs
  refine ⟨m,fun k hk t c es => ?_⟩
  dsimp only
  rw [h k hk,← Provider.refine]
  rfl

-- An inductive tree cannot answer forever along a fixed grant path.
def depth {i : Unit} : Research.K76.Comp port (fun _ => Exit) i → Nat
  | .ret _ => 0
  | .ask _ k => depth (k .grant) + 1

theorem noCycle (p : Plan) (x : Nat) (k : Answer → Plan)
    (eq : p = .ask x k) : k .grant ≠ p := by
  intro e
  have h : depth p = depth (k .grant) + 1 := by subst p; rfl
  rw [e] at h
  omega
end B57
