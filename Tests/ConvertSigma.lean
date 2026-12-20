import Tests.ConvertPi
import research.ConvertSimulation

namespace Tests.ConvertSigma
open Yuta Yuta.Expr Yuta.Pilot Gate R4 Tests.ConvertPi
open Conversion (Hidden zeroFields oneField twoFields wrap)
open Simulation (Steps Runs)

def ghost : Binder := ⟨.erase,.linear,{}⟩
def handle := Expr.sigma lin ghost N A
def packed := Expr.pair handle (.var 1) (.var 0)
def fields : Ctx := [(ghost,N),(lin,N)]
def rebuild := Expr.unpack packed packed
variable {g : Ctx} {u : Universe} {t : Expr}

theorem hiddenOK : Allowed g ghost t u :=
  ⟨.inl rfl,by intro h; contradiction,by intro h; contradiction⟩
theorem fieldOK : Allowed g lin N (.type 0) := runtimeOK .nat
theorem hide (a : Expr) : Hidden ((ghost,a)::g) [0] := by
  intro i hi
  simp at hi
  subst i
  exact ⟨_,_,rfl,rfl⟩

theorem formedHandle : Deriv g handle U [] :=
  .sigma .nat fieldOK aliasNat hiddenOK

-- The second component needs a conversion even though the first is live.
theorem ticket : Deriv fields (.var 0) A [0] :=
  .conv (.var .here) .nat aliasNat (sym (aliasMeet N))
theorem make : Deriv fields packed handle [1,0] :=
  Deriv.pair (d := [1]) (r := [0]) formedHandle (.var (.there .here)) (by intro h; contradiction) (empty rfl)
    ticket (by intro h; contradiction) (empty rfl)
theorem makeOut : Projected fields packed (oneField (.var 0)) :=
  .first rfl rfl (.var rfl) ticket (hide N)

-- Pass through an alias of the entire package before eliminating it.
theorem viaAlias : Deriv fields packed handle [1,0] :=
  .conv (.conv make formedHandle (aliasForm formedHandle .sigmaV) (sym (aliasMeet _)))
    (aliasForm formedHandle .sigmaV) formedHandle (aliasMeet _)

theorem rebuilt : Deriv fields rebuild handle [1,0] := by
  have body : Deriv ((ghost,A)::(lin,N)::fields) packed handle [1,0] :=
    Deriv.pair (d := [1]) (r := [0]) formedHandle (.var (.there .here)) (by intro h; contradiction) (empty rfl)
      (.var .here) (by intro h; contradiction) (empty rfl)
  exact Deriv.unpack (r := []) viaAlias formedHandle (body.perm (List.Perm.swap 0 1 []))

theorem rebuiltOut : Projected fields rebuild
    (.app (oneField (.var 0)) (wrap (oneField (.var 0)))) :=
  .unpack viaAlias makeOut (.lam rfl (.ghost rfl
    (.first rfl rfl (.var rfl) (.var .here) (hide A))))

example : Valid fields rebuild handle :=
  ⟨.bind (.bind .nil .nat fieldOK) .nat hiddenOK,_,rebuilt,List.Perm.swap 0 1 []⟩

example : Steps (.app (oneField (.var 0)) (wrap (oneField (.var 0)))) (oneField (.var 0)) :=
  endpoints (Runs.more .split .done) rebuilt rebuiltOut makeOut

-- The same package can be captured by a one-shot closure only.
def suspended := Expr.lam lin N (.pair handle (.var 0) (.var 1))
def captured : Ctx := [(ghost,A)]
theorem suspend : Deriv captured suspended (.pi .linear lin N handle) [0] :=
  .lam .nat fieldOK formedHandle
    (Deriv.pair formedHandle (.var .here) (by intro h; contradiction) (empty rfl)
      (.var (.there .here)) (by intro h; contradiction) (empty rfl))
    (by intro h; contradiction)
example : Projected captured suspended (wrap (oneField (.var 0))) :=
  .lam rfl (.first rfl rfl (.var rfl) (.var (.there .here)) (by
    intro i hi; change i ∈ [1] at hi; simp at hi; subst i; exact ⟨_,_,rfl,rfl⟩))

theorem noRepeat : ¬ Deriv captured suspended (.pi .unrestricted lin N handle) d := by
  intro h
  obtain ⟨_,_,safeCall,_,body,_⟩ := invert h ⟨_,.refl,.refl⟩
  have count := countUses h (Slot.here (a := A) (b := ghost)) rfl
  rw [safeCall rfl] at count
  contradiction

-- A live linear demand cannot be routed into the hidden component.
theorem noHideLive : ¬ Projected [(lin,N),(lin,N)] packed out := by
  intro p
  cases p with
  | first _ _ _ v hid =>
    have mem := (usage v 0).mpr ⟨rfl,_,_,rfl,rfl⟩
    obtain ⟨b,a,eq,ph⟩ := hid _ mem
    cases eq
    contradiction
  | both _ w | second w | neither w => contradiction

-- A real dependent second field. Its type is the hidden first component.
def dependent := Expr.sigma arg lin U (.var 0)
theorem depForm : Deriv g dependent (.sort (.type 1)) [] :=
  .sigma .sort typeOK (.var .here) (runtimeOK (.param .here rfl))
example : Deriv ctx (.pair dependent A (.var 0)) dependent [0] :=
  Deriv.pair depForm aliasNat (fun _ => rfl) (supplyVal (.expand .beta .nat))
    inputAtAlias (by intro h; contradiction) (empty rfl)
example : Projected ctx (.pair dependent A (.var 0)) (oneField (.var 0)) :=
  .second rfl rfl aliasNat (by intro i h; cases h) (.var rfl)

example : Projected [(ghost,N),(ghost,N)]
    (.pair (.sigma ghost ghost N N) (.var 0) (.var 1)) zeroFields :=
  .neither rfl rfl (.var .here) (hide N) (.var (.there .here))
    (by intro i hi; change i ∈ [1] at hi; simp at hi; subst i; exact ⟨_,_,rfl,rfl⟩)

example : Projected [(lin,N),(lin,N)]
    (.pair (.sigma lin lin N N) (.var 0) (.var 1)) (twoFields (.var 0) (.var 1)) :=
  .both rfl rfl (.var rfl) (.var rfl)

-- P : Prop is opaque. Its evidence is consumed once even though its
-- runtime representation is absent. No issuer is assumed to be sound here.
def idx : Binder := ⟨.erase,.unrestricted,{}⟩
def proofCtx : Ctx := [(ghost,.var 1),(lin,N),(idx,.sort .prop)]
def proofHandle := Expr.sigma lin ghost N (.var 3)
def proofPair := Expr.pair proofHandle (.var 1) (.var 0)
theorem proofForm : Deriv proofCtx proofHandle U [] :=
  .sigma (v := .prop) .nat fieldOK (.var (.there (.there (.there .here)))) hiddenOK
theorem proofValid : Valid proofCtx proofPair proofHandle := by
  have wf : WF proofCtx :=
    .bind (.bind (.bind .nil .sort ⟨.inl rfl,fun _ => .sort,by intro h; contradiction⟩)
      .nat fieldOK) (.var (.there .here)) hiddenOK
  exact ⟨wf,[1,0],Deriv.pair (d := [1]) (r := [0]) proofForm (.var (.there .here))
    (by intro h; contradiction) (empty rfl) (.var .here)
    (by intro h; contradiction) (empty rfl),List.Perm.swap 0 1 []⟩

example : Projected proofCtx proofPair (oneField (.var 0)) :=
  .first rfl rfl (.var rfl) (.var .here) (hide (.var 1))

-- Both retention extremes are well typed as well as projectable.
example : Deriv [(ghost,N),(ghost,N)] (.pair (.sigma ghost ghost N N) (.var 0) (.var 1))
    (.sigma ghost ghost N N) [0,1] :=
  Deriv.pair (d := [0]) (r := [1]) (.sigma .nat hiddenOK .nat hiddenOK)
    (.var .here) (by intro h; contradiction) (empty rfl)
    (.var (.there .here)) (by intro h; contradiction) (empty rfl)
example : Deriv [(lin,N),(lin,N)] (.pair (.sigma lin lin N N) (.var 0) (.var 1))
    (.sigma lin lin N N) [0,1] :=
  Deriv.pair (d := [0]) (r := [1]) (.sigma .nat fieldOK .nat fieldOK)
    (.var .here) (by intro h; contradiction) (empty rfl)
    (.var (.there .here)) (by intro h; contradiction) (empty rfl)

end Tests.ConvertSigma
