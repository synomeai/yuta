import Candidate.Rules

namespace Yuta.Pilot
open Expr
variable {g : Ctx} {a : Expr}

namespace Examples
def lin : Binder := ⟨.exist,.linear,{}⟩
def live : Binder := ⟨.exist,.unrestricted,{}⟩
def ghost : Binder := ⟨.erase,.linear,{}⟩
def idx : Binder := ⟨.erase,.unrestricted,{}⟩
def n := Expr.const "Nat"
def U := Expr.sort (.type 0)
def many := pi .unrestricted live n n
def ident := lam live n (.var 0)

theorem linOK : Allowed g lin n (.type 0) :=
  ⟨.inl rfl, by intro h; contradiction, fun _ => ⟨by decide, .nat⟩⟩
theorem liveOK : Allowed g live n (.type 0) :=
  ⟨.inl rfl, fun _ _ => .nat, fun _ => ⟨by decide, .nat⟩⟩
theorem manyOK : Allowed g live many (.type 0) :=
  ⟨.inl rfl, fun _ _ => .fn, fun _ => ⟨by decide, .result .nat⟩⟩
theorem manyTy : Has g many U [] := Has.pi .nat liveOK .nat
theorem identity : Has g ident many [] :=
  Has.lam .nat liveOK .nat (Has.var .here) (fun _ => rfl)

-- Closed linear identity used as a type-family argument.
def L := pi .unrestricted lin n n
def idL := lam lin n (.var 0)
def fam := pi .unrestricted idx L U
def env : Ctx := [(idx,fam)]
theorem lTy : Has g L U [] := Has.pi .nat linOK .nat
theorem lOK : Allowed g idx L (.type 0) :=
  ⟨.inl rfl, fun _ _ => .fn, by intro h; contradiction⟩
theorem envOK : Well env :=
  .bind .nil (.pi lTy lOK .sort) ⟨.inl rfl, fun _ _ => .fn, by intro h; contradiction⟩
theorem index_before : Accept env (app (lam idx L (app (.var 1) (.var 0))) idL) U := by
  have f : Has ((idx,L)::env) (.var 1) fam [] := Has.var (.there .here)
  have y : Has ((idx,L)::env) (.var 0) L [] := Has.var .here
  have body : Has ((idx,L)::env) (app (.var 1) (.var 0)) U [] :=
    Has.app f y (fun _ => rfl) (empty rfl)
  have v : Has env idL L [] := Has.lam .nat linOK .nat (Has.var .here) (fun _ => rfl)
  have fn : Has env (lam idx L (app (.var 1) (.var 0))) fam [] :=
    Has.lam lTy lOK .sort body (fun _ => rfl)
  exact ⟨envOK, [], Has.app fn v (fun _ => rfl) (empty rfl), .refl _⟩
theorem index_after : Accept env (app (.var 0) idL) U := accepted_beta index_before

-- A dependent codomain. A and the bound value both disappear at runtime.
def poly := lam idx U (lam ghost (.var 0) (.var 0))
def cod := pi .unrestricted ghost (.var 0) (.var 1)
theorem spec_before : Accept [] (app poly n) (pi .unrestricted ghost n n) := by
  have ok : Allowed [] idx U (.type 1) :=
    ⟨.inl rfl, fun _ _ => .sort, by intro h; contradiction⟩
  have z : Allowed [(idx,U)] ghost (.var 0) (.type 0) :=
    ⟨.inl rfl, by intro h; contradiction, by intro h; contradiction⟩
  have A : Has [(idx,U)] (.var 0) U [] := Has.var .here
  have B : Has [(ghost,.var 0),(idx,U)] (.var 1) U [] := Has.var (.there .here)
  have body : Has [(idx,U)] (lam ghost (.var 0) (.var 0)) cod [] :=
    Has.lam A z B (Has.var .here) (fun _ => rfl)
  have fn : Has [] poly (pi .unrestricted idx U cod) [] :=
    Has.lam .sort ok (.pi A z B) body (fun _ => rfl)
  exact ⟨.nil, [], Has.app fn .nat (fun _ => rfl) (empty rfl), .refl _⟩
theorem spec_after : Accept [] (lam ghost n (.var 0)) (pi .unrestricted ghost n n) :=
  accepted_beta spec_before

-- The hidden intermediate contract from Separate.lean.
def nested := app (lam live many (lam live many (lam live many (.var 3)))) ident
def result := pi .linear live many (pi .linear live many many)
theorem nested_before : Accept [] (app (lam lin many nested) ident) result := by
  let G : Ctx := [(lin,many)]
  let H := (live,many)::G
  let J := (live,many)::H
  have one : Has J (lam live many (.var 3)) (pi .linear live many many) [2] :=
    Has.lam manyTy manyOK manyTy (Has.var (.there (.there (.there .here)))) (by intro h; contradiction)
  have two : Has H (lam live many (lam live many (.var 3))) result [1] :=
    Has.lam manyTy manyOK (.pi manyTy manyOK manyTy) one (by intro h; contradiction)
  have ty {g : Ctx} : Has g result U [] := Has.pi manyTy manyOK (.pi manyTy manyOK manyTy)
  have make : Has G (lam live many (lam live many (lam live many (.var 3))))
      (pi .linear live many result) [0] :=
    Has.lam manyTy manyOK ty two (by intro h; contradiction)
  have inner : Has G nested result [0] := Has.app make identity (fun _ => rfl) (empty rfl)
  have ok : Allowed [] lin many (.type 0) :=
    ⟨.inl rfl, by intro h; contradiction, fun _ => ⟨by decide, .result .nat⟩⟩
  have outer : Has [] (lam lin many nested) (pi .unrestricted lin many result) [] :=
    Has.lam manyTy ok ty inner (fun _ => rfl)
  exact ⟨.nil, [], Has.app outer identity (by intro h; contradiction) (empty rfl), .refl _⟩
theorem nested_after :
    Accept [] (app (lam live many (lam live many (lam live many ident))) ident) result :=
  accepted_beta nested_before

def resource : Ctx := [(lin,n)]
theorem use_before : Accept resource (app idL (.var 0)) n := by
  have f : Has resource idL L [] := Has.lam .nat linOK .nat (Has.var .here) (fun _ => rfl)
  have v : Has resource (.var 0) n [0] := Has.var .here
  exact ⟨.bind .nil .nat linOK, [0], Has.app f v (by intro h; contradiction) (empty rfl), .refl _⟩

theorem use_after : Accept resource (.var 0) n := accepted_beta use_before

theorem cannot_drop : ¬ Complete resource [] := by
  intro p
  have bad : 0 = 1 := p.length_eq
  contradiction

theorem cannot_alias :
    ¬ Complete resource ((budget [(lin,n),(lin,n)]).flatMap (fun _ => [0])) := by
  intro p
  have bad : 2 = 1 := p.length_eq
  contradiction

theorem cannot_reuse_capture : ¬ Accept resource (lam live n (.var 1)) many := by
  rintro ⟨_,d,h,all⟩
  have z := no_capture h
  subst d
  exact cannot_drop all

-- A proof of P → P under an abstract proposition P.
theorem proofId : Accept [(idx,.sort .prop)] (lam idx (.var 0) (.var 0))
    (pi .unrestricted idx (.var 0) (.var 1)) := by
  have p : Has [(idx,.sort .prop)] (.var 0) (.sort .prop) [] := Has.var .here
  have q : Has [(idx,.var 0),(idx,.sort .prop)] (.var 1) (.sort .prop) [] :=
    Has.var (.there .here)
  have ok : Allowed [(idx,.sort .prop)] idx (.var 0) .prop :=
    ⟨.inl rfl, fun _ h => (h rfl).elim, by intro h; contradiction⟩
  exact ⟨.bind .nil .sort ⟨.inl rfl, fun _ _ => .sort, by intro h; contradiction⟩,
    [], Has.lam p ok q (Has.var .here) (fun _ => rfl), .refl _⟩


-- A family may be reusable while producing non-shareable types.
def dataArg : Binder := { idx with requires := ⟨true,false⟩ }
def both : Binder := { idx with requires := ⟨true,true⟩ }
def once := pi .linear live n n
def familyTy := pi .unrestricted idx n U
def constant (a : Expr) := lam idx n a

theorem dataOK : Allowed g dataArg U (.type 1) :=
  ⟨.inr ⟨rfl,.type⟩, fun _ _ => .sort, by intro h; contradiction⟩
theorem bothOK : Allowed g both U (.type 1) :=
  ⟨.inr ⟨rfl,.type⟩, fun _ _ => .sort, by intro h; contradiction⟩
theorem onceTy : Has g once U [] := Has.pi .nat liveOK .nat
theorem onceValue : Supply g dataArg once := by
  intro c w
  cases c with
  | value => exact .result .nat
  | share => contradiction

theorem onceNotShared : ¬ Supply g both once := by
  intro p
  cases p .share rfl

-- Accept a runtime binder for an abstract type. Swapping the two identical
-- universes must not let the newer parameter borrow an older guarantee.
theorem abstractLinear : Allowed [(dataArg,U)] lin (.var 0) (.type 0) :=
  ⟨.inl rfl, by intro h; contradiction, fun _ => ⟨by decide,.param .here rfl⟩⟩
theorem abstractFree : Allowed [(both,U)] live (.var 0) (.type 0) :=
  ⟨.inl rfl, fun _ _ => .param .here rfl, fun _ => ⟨by decide,.param .here rfl⟩⟩
theorem noBorrow : ¬ Allowed [(dataArg,U),(both,U)] live (.var 0) (.type 0) := by
  intro p
  cases p.copy rfl (by decide) with
  | param s w => cases s; contradiction

def client := lam dataArg U (lam lin (.var 0) (.var 0))
def out := pi .unrestricted lin (.var 0) (.var 1)
theorem clientTy : Has [] client (pi .unrestricted dataArg U out) [] := by
  have A : Has [(dataArg,U)] (.var 0) U [] := Has.var .here
  have B : Has [(lin,.var 0),(dataArg,U)] (.var 1) U [] := Has.var (.there .here)
  have body : Has [(dataArg,U)] (lam lin (.var 0) (.var 0)) out [] :=
    Has.lam A abstractLinear B (Has.var .here) (fun _ => rfl)
  exact Has.lam .sort dataOK (.pi A abstractLinear B) body (fun _ => rfl)

theorem specialize (v : Has [] a U []) (cap : Supply [] dataArg a) :
    Accept [] (instantiate (lam lin (.var 0) (.var 0)) a) (instantiate out a) :=
  accepted_beta ⟨.nil,[],Has.app clientTy v (fun _ => rfl) cap,.refl _⟩
theorem useOnce : Accept [] (lam lin once (.var 0)) (pi .unrestricted lin once once) :=
  specialize onceTy onceValue
theorem useNat : Accept [] (lam lin n (.var 0)) (pi .unrestricted lin n n) :=
  specialize (a := n) .nat (fun _ _ => .nat)

theorem indexOK : Allowed g idx n (.type 0) :=
  ⟨.inl rfl,fun _ _ => .nat,by intro h; contradiction⟩
theorem familyOK : Allowed g both familyTy (.type 1) :=
  ⟨.inr ⟨rfl,.fn .type⟩, fun _ _ => .fn, by intro h; contradiction⟩
theorem reusableProvider : Has [] (constant once) familyTy [] :=
  Has.lam .nat indexOK .sort onceTy (fun _ => rfl)
theorem familyValue : Supply [] dataArg (constant once) :=
  fun c w => .family (onceValue c w)
theorem familyNotShared : ¬ Supply [] both (constant once) := by
  intro p
  cases p .share rfl with
  | family body => cases body

-- Even if a consumer ignores F it must still check its contract.
theorem cannotSkip {t : Expr} {d : Bag} :
    ¬ Has [] (app (lam both familyTy n) (constant once)) t d := by
  intro q
  obtain ⟨_,_,_,sup⟩ := argument q
  exact familyNotShared sup

-- F and i are opaque. The public contract suffices to form a free binder F(i).
def inputs : Ctx := [(idx,n),(both,familyTy)]
def field := app (.var 1) (.var 0)
theorem fieldTy : Has inputs field U [] := by
  have f : Has inputs (.var 1) familyTy [] := Has.var (.there .here)
  have i : Has inputs (.var 0) n [] := Has.var .here
  exact Has.app f i (fun _ => rfl) (empty rfl)
theorem fieldAllowed : Allowed inputs live field (.type 0) :=
  ⟨.inl rfl,fun _ _ => .atIndex (.param (.there .here) rfl),
   fun _ => ⟨by decide,.atIndex (.param (.there .here) rfl)⟩⟩
theorem fieldWell : Well ((live,field)::inputs) :=
  .bind (.bind (.bind .nil (.pi .nat indexOK .sort) familyOK) .nat indexOK)
    fieldTy fieldAllowed

-- Replace the hidden family while retaining the index binder.
def natFamily := constant n
def inst := upSub (single natFamily)
theorem familySub : SubOK inputs [(idx,n)] inst (extend (replace [])) := by
  have ty : Has [] natFamily familyTy [] :=
    Has.lam .nat indexOK .sort .nat (fun _ => rfl)
  have cap : Supply [] both natFamily := fun _ _ => .family .nat
  intro i b a w
  exact SubOK.lift (b := idx) (a := n) (plug ty (fun _ => rfl) cap) w

theorem specializedField : Allowed [(idx,n)] live (app natFamily (.var 0)) (.type 0) :=
  fieldAllowed.sub familySub
theorem specializedTy : Has [(idx,n)] (app natFamily (.var 0)) U [] :=
  fieldTy.sub familySub
theorem reducedField : Fact [(idx,n)] .share n :=
  Fact.beta (specializedField.copy rfl (by decide)) specializedTy

-- Sharing a sort does not give a runtime representation.
def shareOnly : Binder := { idx with requires := ⟨false,true⟩ }
theorem propShare : Supply [] shareOnly (.sort .prop) := by
  intro c w
  cases c with
  | value => contradiction
  | share => exact .sort
theorem propNotValue : ¬ Supply [] dataArg (.sort .prop) := by
  intro p
  cases p .value rfl
end Examples
end Yuta.Pilot
