import K11.Guarantee

namespace Yuta.K11.Composition
open K7 Guarantee Interaction

-- A callback has a local law for all states and sufficient remaining depth.
structure Action where
  body : Code
  saved : List Value
  effect : Value → Value
  bound : Nat
  law : ∀ f, bound ≤ f → ∀ v, run f (v :: saved) body = some (effect v)

def Action.value (a : Action) := Value.closure a.body a.saved

def stamping (a : Nat) : Action :=
  ⟨.pack (some (.var 1)) (some (.var 0)),[.atom a],mark a,2,by
    intro f hf v
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hf
    rw [Nat.add_comm]
    rfl⟩

def sendVal := Value.closure (.lam (.app (.var 1) (.var 0))) []
def entry (c : Code) := Code.lam (.lam (.lam c))
def closure (c : Code) (g : List Value) := Value.closure (.lam (.lam c)) g
def ctx (g : List Value) (a b : Action) (x : Value) := x :: b.value :: a.value :: g

-- The local law is quantified over handlers, input and evaluator depth.
def Law (c : Code) (g : List Value) (cost : Nat) (F : Action → Action → Value → Value) :=
  ∀ (a b : Action) (x : Value) (f : Nat), cost + max a.bound b.bound ≤ f →
    run f (ctx g a b x) c = some (F a b x)

def both (a b : Action) (x : Value) := b.effect (a.effect x)

def via (i : Nat) (c : Code) := Code.app (.app (.var 3) (.var i)) c
def locally (i : Nat) (c : Code) := Code.app (.var i) c

private theorem applyOne (a : Action) {g : List Value} {y : Value} {i f : Nat}
    {c : Code} (read : g[i]? = some a.value)
    (arg : run (f+1) g c = some y) (enough : a.bound ≤ f+1) :
    run (f+2) g (locally i c) = some (a.effect y) := by
  unfold locally
  rw [run,run,read,arg]
  exact a.law _ enough y

private theorem applyVia (a : Action) {g : List Value} {y : Value} {i f : Nat}
    {c : Code} (read : g[i]? = some a.value) (op : g[3]? = some sendVal)
    (arg : run (f+2) g c = some y) (enough : a.bound ≤ f+1) :
    run (f+3) g (via i c) = some (a.effect y) := by
  unfold via
  rw [run,run,run,op,run,read,arg]
  change run (f+2) [y,a.value] (.app (.var 1) (.var 0)) = _
  exact applyOne a (i := 1) rfl rfl enough

def directBody := locally 1 (locally 2 (.var 0))
def pairBody := via 1 (via 2 (.var 0))

theorem rootDirect (g : List Value) : Law directBody g 4 both := by
  intro a b x f h
  obtain ⟨k,e⟩ : ∃ k, f = k+4 := ⟨f-4,by omega⟩
  subst f
  apply applyOne b rfl _ (by omega)
  exact applyOne a rfl rfl (by omega)

theorem rootSend : Law pairBody [sendVal] 4 both := by
  intro a b x f h
  obtain ⟨k,e⟩ : ∃ k, f = k+4 := ⟨f-4,by omega⟩
  subst f
  apply applyVia b rfl rfl _ (by omega)
  exact applyVia a rfl rfl rfl (by omega)

def invokePrev (arg : Code) := Code.app (.app (.app (.var 3) (.var 2)) (.var 1)) arg
def layerBody := invokePrev (invokePrev (.var 0))

theorem invokeEq (a b : Action) (c arg : Code) (g : List Value) (x y : Value) (f : Nat)
    (ok : run (f+3) (ctx (closure c g :: g) a b x) arg = some y) :
    run (f+4) (ctx (closure c g :: g) a b x) (invokePrev arg) =
    run (f+3) (ctx g a b y) c := by
  unfold invokePrev
  rw [run,ok]
  rfl

-- Reuse only the previous law. No inspection of the provider body.
theorem twice {c g k F} (p : Law c g k F) :
    Law layerBody (closure c g :: g) (k+5) (fun a b x => F a b (F a b x)) := by
  intro a b x f h
  obtain ⟨r,e⟩ : ∃ r, f = r+5 := ⟨f-5,by omega⟩
  subst f
  have inner := invokeEq a b c (.var 0) g x x r rfl
  rw [p a b x _ (by omega)] at inner
  exact (invokeEq a b c _ g x _ (r+1) inner).trans (p a b _ _ (by omega))

def effect : Nat → Action → Action → Value → Value
  | 0 => both
  | n+1 => fun a b x => effect n a b (effect n a b x)

def load (cs : List Code) := instantiate ⟨empty,cs⟩

-- The same suffix can be certified against any provider with this summary.
def Valid (cs : List Code) (n : Nat) : Prop :=
  ∃ c g, load cs = some (closure c g :: g) ∧ Law c g (4+5*n) (effect n)

theorem compose {cs n} (h : Valid cs n) : Valid (entry layerBody :: cs) (n+1) := by
  obtain ⟨c,g,e,p⟩ := h
  refine ⟨layerBody,closure c g :: g,?_,?_⟩
  · unfold load instantiate at *
    simp only [List.reverse_cons,List.foldlM_append,e]
    rfl
  · rw [Nat.mul_succ,← Nat.add_assoc]
    exact twice p

attribute [match_pattern] entry layerBody invokePrev

def certify : (cs : List Code) → Option {n : Nat // Valid cs n}
  | [Guarantee.pair,Guarantee.send] => some ⟨0,pairBody,[sendVal],rfl,rootSend⟩
  | [Guarantee.direct] => some ⟨0,directBody,[],rfl,rootDirect _⟩
  | [Guarantee.direct,Guarantee.send] => some ⟨0,directBody,[sendVal],rfl,rootDirect _⟩
  | entry Composition.layerBody :: rest => do
    let p ← certify rest
    return ⟨p.val+1,compose p.property⟩
  | _ => none

def exec (fuel : Nat) (cs : List Code) (a b : Action) (x : Value) : Option Value := do
  let f :: _ ← load cs | none
  run fuel [f,a.value,b.value,x] (.app (.app (.app (.var 0) (.var 1)) (.var 2)) (.var 3))

theorem correct {cs n} (p : Valid cs n) (a b : Action) (x : Value) (fuel : Nat)
    (budget : 5 + 5*n + max a.bound b.bound ≤ fuel) :
    exec fuel cs a b x = some (effect n a b x) := by
  obtain ⟨c,g,e,h⟩ := p
  obtain ⟨r,hr⟩ : ∃ r, fuel = r+5 := ⟨fuel-5,by omega⟩
  subst fuel
  unfold exec
  rw [e]
  exact h a b x (r+4) (by omega)

theorem exchange {xs ys n} (l : Valid xs n) (r : Valid ys n)
    (a b : Action) (x : Value) (fuel : Nat)
    (budget : 5 + 5*n + max a.bound b.bound ≤ fuel) :
    exec fuel xs a b x = exec fuel ys a b x :=
  (correct l a b x fuel budget).trans (correct r a b x fuel budget).symm

theorem decoded (n : Nat) (x : Value) (xs : List Nat) (k : Nat)
    (h : decode k x = some xs) :
    decode (k + 2^(n+1)) (effect n (stamping 1) (stamping 2) x) =
      some ((expected n).reverse ++ xs) := by
  induction n generalizing k x xs with
  | zero =>
    change ((decode k x).map (1 :: ·) |>.map (2 :: ·)) = some (2::1::xs)
    rw [h]; rfl
  | succ n ih =>
    rw [effect,Nat.pow_succ _ (n+1),Nat.mul_two,← Nat.add_assoc,ih _ _ _ (ih _ _ _ h)]
    have step : expected (n+1) = expected n ++ expected n := by
      have dup (m l : Nat) : List.replicate (m+l) [1,2] =
          List.replicate m [1,2] ++ List.replicate l [1,2] := by
        induction m with
        | zero => simp
        | succ m ih => rw [Nat.succ_add,List.replicate_succ,ih,List.replicate_succ,List.cons_append]
      unfold expected
      rw [Nat.pow_succ,Nat.mul_two,dup (2^n) (2^n),List.flatten_append]
    rw [step,List.reverse_append,List.append_assoc]

theorem observed {o : Object} {n} (p : Valid o.codes n) (depth : 7 + 5*n ≤ 256) :
    trace (2^(n+1)) o = some (expected n) := by
  have h := correct p (stamping 1) (stamping 2) (.atom 0) 256 (by
    change 5+5*n+2 ≤ 256; omega)
  have e := decoded n (.atom 0) [] 0 rfl
  simp only [Nat.zero_add,List.append_nil] at e
  have link : trace (2^(n+1)) o = do
      let v ← exec 256 o.codes (stamping 1) (stamping 2) (.atom 0)
      return (← decode (2^(n+1)) v).reverse := by
    unfold exec trace
    have eq : load o.codes = instantiate o := rfl
    rw [eq]
    cases instantiate o with
    | none => rfl
    | some g =>
      cases g with
      | nil => rfl
      | cons f _ => rfl
  rw [link,h]
  simp [e]

-- Compare the closed public entry signature separately: two different
-- erased contracts can produce identical runnable code.
def interfaceOK : {n : Nat} → K10.Z.Ctx n → Bool
  | _,.nil => false
  | _,.bind _ m ty => Id.run do
    let .ok [_,goal] := K10.Z.parse.run Interaction.base | return false
    let .ok contract := K10.Z.lower [] [] 0 goal.ty | return false
    return m == .pass .reuse && ty == K10.Z.ren Fin.elim0 contract

structure Checked (o : Object) (n : Nat) : Prop where
  signature : interfaceOK o.api.ctx = true
  semantic : Valid o.codes n
  budget : 7+5*n ≤ 256

def verify (o : Object) (n : Nat) : Except String (PLift (Checked o n)) := do
  if sig : interfaceOK o.api.ctx then
    let some p := certify o.codes | throw "no local certificate"
    if eq : p.val = n then
      if h : 7+5*n ≤ 256 then
        return ⟨sig,eq ▸ p.property,h⟩
      else throw "insufficient certified depth"
    else throw "different requested depth"
  else throw "different public signature"

theorem Checked.traceEq {o : Object} {n} (p : Checked o n) :
    trace (2^(n+1)) o = some (expected n) := observed p.semantic p.budget

end Yuta.K11.Composition
