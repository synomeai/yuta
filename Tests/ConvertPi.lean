import research.ConvertRules
import Tests.Elaborate

namespace Tests.ConvertPi
open Yuta Yuta.Expr Yuta.Pilot Yuta.Pilot.Gate Yuta.Pilot.R4 Yuta.Pilot.Checker

variable {g : Ctx} {t x : Expr} {d : Bag}

def fam := Expr.pi .unrestricted arg U U
def ident := Expr.lam arg U (.var 0)
def aliasT (t : Expr) := Expr.app ident t
def applyF := Expr.app (.var 0) N
def familyBody := Expr.pi .unrestricted lin applyF (.app (.var 1) N)
def arrow (a : Expr) := Expr.pi .unrestricted lin a (rename Nat.succ a)

theorem typeOK : Allowed g arg U (.type 1) :=
  ⟨.inr ⟨rfl,.type⟩,fun _ => .sort,by intro h; contradiction⟩
theorem famOK : Allowed g arg fam (.type 1) :=
  ⟨.inr ⟨rfl,.fn .type⟩,fun _ => .fn,by intro h; contradiction⟩
theorem runtimeOK (v : Fact g .value t) : Allowed g lin t (.type 0) :=
  ⟨.inl rfl,by intro h; contradiction,fun _ => ⟨by decide,v⟩⟩
theorem supplyVal (h : Fact g .value t) : Supply g arg t := by
  intro c w
  cases c with
  | value => exact h
  | share => contradiction

theorem identTy : Deriv g ident fam [] :=
  .lam .sort typeOK .sort (.var .here) (fun _ => rfl)
theorem aliasForm (p : Deriv g t U []) (v : Fact g .value t) :
    Deriv g (aliasT t) U [] :=
  Deriv.app identTy p (fun _ => rfl) (supplyVal v)

theorem aliasMeet (t : Expr) : Meet (aliasT t) t := ⟨_,.step .beta .refl,.refl⟩

theorem abstractForm : Deriv ((arg,fam)::g) applyF U [] :=
  Deriv.app (Deriv.var (Slot.here (g := g) (a := fam) (b := arg)))
    .nat (fun _ => rfl) (supplyVal .nat)

theorem abstractValue : Fact ((arg,fam)::g) .value applyF :=
  .atIndex (.param .here rfl)

theorem identityAt (p : Deriv g t U []) (v : Fact g .value t) :
    Deriv g (.lam lin t (.var 0)) (arrow t) [] :=
  .lam p (runtimeOK v) (p.ren (ρ := Nat.succ) (fun s => .there s)) (.var .here) (fun _ => rfl)

theorem specialized : Deriv g (raw Tests.Elaborate.specializeFamily) (arrow A) [] := by
  have body : Deriv ((arg,fam)::g) (.lam lin applyF (.var 0)) familyBody [] :=
    identityAt abstractForm abstractValue
  have outer : Deriv g (.lam arg fam (.lam lin applyF (.var 0)))
      (.pi .unrestricted arg fam familyBody) [] :=
    .lam (.pi .sort typeOK .sort) famOK
      (.pi abstractForm (runtimeOK abstractValue)
        (abstractForm.ren (ρ := Nat.succ) (fun s => .there s))) body (fun _ => rfl)
  exact Deriv.app outer identTy (fun _ => rfl) (supplyVal (.family (.param .here rfl)))

theorem aliasNat : Deriv g A U [] := aliasForm .nat .nat

theorem inputAtAlias : Deriv ctx (.var 0) A [0] :=
  .conv (.var .here) .nat aliasNat (sym (aliasMeet N))

theorem latentBody : Deriv ctx (.app (raw Tests.Elaborate.specializeFamily) (.var 0)) N [0] := by
  have call : Deriv ctx (.app (raw Tests.Elaborate.specializeFamily) (.var 0)) A [0] :=
    Deriv.app specialized inputAtAlias (by intro h; contradiction) (empty rfl)
  exact .conv call aliasNat .nat (aliasMeet N)

theorem latentNow : Valid [] (raw Tests.Elaborate.latent) (arrow N) :=
  ⟨.nil,[],.lam .nat (runtimeOK .nat) .nat latentBody (fun _ => rfl),.refl _⟩

-- Both beta steps keep the original result type and the single demand.
example : Deriv ctx (.var 0) N [0] :=
  head .beta (head (.left .beta) latentBody)

-- Unknown X : Type with a public value contract. The linear v : X
-- crosses both directions of I(I(X)) = X without revealing X.
def polyCtx : Ctx := [(lin,.var 0),(arg,U)]
theorem xForm : Deriv polyCtx (.var 1) U [] := .var (.there .here)
theorem xValue : Fact polyCtx .value (.var 1) := .param (.there .here) rfl

theorem doubleAlias (h : Deriv g t U []) (v : Fact g .value t) (q : Deriv g x t d) :
    Deriv g x (aliasT (aliasT t)) d :=
  .conv q h (aliasForm (aliasForm h v) (.expand .beta v))
    (sym (trans (aliasMeet _) (aliasMeet t)))

example : Deriv polyCtx (.var 0) (.var 1) [0] := by
  have h := doubleAlias xForm xValue (Deriv.var (Slot.here (b := lin)
    (a := .var 0) (g := [(arg,U)])))
  exact .conv h (aliasForm (aliasForm xForm xValue) (.expand .beta xValue)) xForm
    (trans (aliasMeet _) (aliasMeet _))

def fnCtx : Ctx := [(lin,aliasT (arrow N)),(lin,N)]
theorem aliasFunction : Valid fnCtx (.app (.var 0) (.var 1)) N := by
  have wf : WF fnCtx := .bind (.bind .nil .nat (runtimeOK .nat))
    (aliasForm (.pi .nat (runtimeOK .nat) .nat) (.result .nat))
    (runtimeOK (.expand .beta (.result .nat)))
  have f : Deriv fnCtx (.var 0) (arrow N) [0] :=
    .conv (.var .here) (aliasForm (.pi .nat (runtimeOK .nat) .nat) (.result .nat))
      (.pi .nat (runtimeOK .nat) .nat) (aliasMeet (arrow N))
  exact ⟨wf,[0,1],Deriv.app f (.var (.there .here)) (by intro h; contradiction)
    (empty rfl),.refl _⟩

-- A converted lambda itself can be hidden under aliases and used again.
theorem wrappedFn : Deriv ctx (.lam lin N (.var 0)) (arrow N) [] :=
  .conv (doubleAlias (.pi .nat (runtimeOK .nat) .nat) (.result .nat)
     (identityAt .nat .nat))
    (aliasForm (aliasForm (.pi .nat (runtimeOK .nat) .nat) (.result .nat))
      (.expand .beta (.result .nat))) (.pi .nat (runtimeOK .nat) .nat)
    (trans (aliasMeet _) (aliasMeet (arrow N)))

example : Deriv ctx (.var 0) N [0] :=
  preserve (Deriv.app wrappedFn (Deriv.var .here) (by intro h; contradiction) (empty rfl))

-- A neutral family cannot be identified with Nat.
theorem opaqueFamily : ¬ Meet applyF N := by
  intro h
  have eq := rigidMeet (by intro _ s; cases s with | left w => cases w)
    (by intro _ s; cases s) h
  contradiction

-- No change of calls, phase, usage, or public requirements behind aliases.
theorem noChange {dom : Expr} (diff : k ≠ j ∨ b ≠ s) :
    ¬ Meet (aliasT (.pi k b dom N)) (aliasT (.pi j s dom N)) := by
  intro h
  obtain ⟨rfl,rfl,_,_⟩ := piRigid (trans (sym (aliasMeet _)) (trans h (aliasMeet _)))
  simp at diff

example : ¬ Meet (aliasT (.pi .linear lin N N)) (aliasT (.pi .unrestricted lin N N)) :=
  noChange (.inl (by decide))
example : ¬ Meet (aliasT (.pi .linear lin N N))
    (aliasT (.pi .linear {lin with phase := .erase} N N)) := noChange (.inr (by decide))
example : ¬ Meet (aliasT (.pi .linear arg U N))
    (aliasT (.pi .linear {arg with requires.share := true} U N)) := noChange (.inr (by decide))

example : ¬ Deriv g (.lam lin A (.var 1)) t d := by
  intro h
  have bad := boundOnce h rfl
  contradiction

example : ¬ Deriv g (.lam lin (aliasT (.pi .linear lin N N))
    (.app (.var 0) (.app (.var 0) (.var 1)))) t d := by
  intro h
  have bad := boundOnce h rfl
  contradiction

-- An invalid alias reduces to Nat but has an unbound argument.
def bad := Expr.app (.lam arg U N) (.var 0)
example : Meet bad N := ⟨N,.step .beta .refl,.refl⟩
theorem malformed : ¬ Deriv [] bad t d := by
  intro h
  obtain ⟨_,v,_⟩ := R4.argument h
  obtain ⟨_,_,s,_⟩ := variableView v
  cases s

-- A linear function cannot be made shareable by wrapping its type.
theorem cannotShare {b : Binder} (free : b.usage = Usage.unrestricted) :
    ¬ Allowed g b (aliasT (.pi .linear lin N N)) (.type 0) := by
  intro ok
  have p : Deriv g (.pi .linear lin N N) U [] := .pi .nat (runtimeOK .nat) .nat
  have q := (allowedMeet (aliasMeet _) (aliasForm p (.result .nat)) p).mp ok
  cases q.copy free

end Tests.ConvertPi
