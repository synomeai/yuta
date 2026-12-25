import YutaRun.Realization
import Tests.Derive

namespace Tests.Realization
open YutaCore YutaUsage YutaRun ModuleBoundary Readiness Meaning Binding Realization
open Tests.Ready (lin)
open Tests.Derive (param poly polyTy fn pair endo use)

private def takeOk {α ε} (r : Except ε α) (ok : r.isOk = true) : α :=
  match r with
  | .ok a => a
  | .error _ => by contradiction

abbrev api (reuse : Bool) : Interface :=
  let ctx := Ctx.bind (Family.params 1) (if reuse then .pass .reuse else lin) polyTy
  let h := takeOk (YutaCheck.context 32 ctx) (by cases reuse <;> rfl)
  ⟨2,ctx,h.down.1,h.down.2⟩

abbrev shared := api true
abbrev outputs : Interface :=
  let ctx := Ctx.bind (.bind (Family.params 1) lin (endo pair)) lin (wk (endo fn))
  let h := takeOk (YutaCheck.context 32 ctx) rfl
  ⟨3,ctx,h.down.1,h.down.2⟩

-- Two instantiations of one imported value, in a single joint substitution.
def calls : Sub 3 2 := Fin.cases (use fn) (Fin.cases (use pair) (fun _ => .var 1))
def client := takeOk (ModuleBoundary.certify 32 shared outputs calls) rfl
#guard match ModuleBoundary.certify 32 (api false) outputs calls with
  | .error (.checker (.rejected .budget)) => true
  | _ => false
def funTy := Ty.fn .data .data
def pairTy := Ty.pair .data .data
def idAt (a : Ty) := Ty.fn .off (.fn a a)
def input : Contract param := fun _ _ => False
def scheme : Contract shared := fun i t =>
  i.val = 0 ∧ ∃ a : Ty, a.on = true ∧ t = idAt a

def uses : Contract shared := fun i t =>
  i.val = 0 ∧ (t = idAt funTy ∨ t = idAt pairTy)

def expected (i : Fin 3) := if i.val == 0 then funTy else pairTy
def output : Contract outputs := fun i t =>
  i.val < 2 ∧ t = .fn (expected i) (expected i)

theorem offers : Offers scheme uses := by
  rintro i t ⟨h,rfl|rfl⟩
  · exact ⟨_,⟨h,funTy,rfl,rfl⟩,fun _ m => m⟩
  · exact ⟨_,⟨h,pairTy,rfl,rfl⟩,fun _ m => m⟩

-- No provider term, plan or implementation-specific lemma is in scope here.
theorem independent : Carries client uses output := by
  apply assemble
  · intro i hi
    have h : i.val < 2 := (show ∀ j : Fin 3, (modes outputs.ctx j).live = true →
      j.val < 2 by decide) i hi
    exact ⟨_,⟨h,rfl⟩,rfl⟩
  · intro i t b
    exact (show ∀ j : Fin 3, j.val < 2 → (modes outputs.ctx j).live = true by decide) i b.1
  · rintro i t ⟨lt,rfl⟩
    have h : i = 0 ∨ i = 1 := (show ∀ j : Fin 3, j.val < 2 → j = 0 ∨ j = 1 by decide) i lt
    rcases h with rfl|rfl
    · exact ⟨.app (.slot 0) .absent,rfl,fun _ h =>
        Realization.specialize h 0 ⟨rfl,Or.inl rfl⟩⟩
    · exact ⟨.app (.slot 0) .absent,rfl,fun _ h =>
        Realization.specialize h 0 ⟨rfl,Or.inr rfl⟩⟩

def provider := takeOk (ModuleBoundary.certify 32 param shared
  (Fin.cases poly (fun _ => .var 0))) rfl

-- A second provider with a different body, implementing the same scheme.
def alt : Term 1 := .lam .many .index (.univ 0) (.lam .once lin (.var 0)
  (.app (.lam .once lin (.var 1) (.var 0)) (.var 0)))
def other := takeOk (ModuleBoundary.certify 32 param shared
  (Fin.cases alt (fun _ => .var 0))) rfl

theorem uniform {f : Component param shared} (body : Code)
    (em : emit (f.plan 0) = some (.lam false (.lam true body)))
    (law : ∀ x env, live x = true → Runs (x::Value.absent::env) body x) :
    Carries f input scheme := by
  apply assemble
  · intro i hi
    have h := (show ∀ j : Fin 2, (modes shared.ctx j).live = true → j.val = 0 by decide) i hi
    exact ⟨_,⟨h,.data,rfl,rfl⟩,rfl⟩
  · intro i t b
    have e : i = 0 := Fin.ext b.1
    rw [e]; rfl
  · rintro i t ⟨hi,a,on,rfl⟩
    have e : i = 0 := Fin.ext hi
    subst i
    refine ⟨_,em,fun g _ => ⟨_,.lam,?_⟩⟩
    refine ⟨_,_,rfl,fun z hz => ?_⟩
    change z = .absent at hz
    subst z
    refine ⟨_,.lam,body,_,?_,fun x hx => ⟨x,law x g (hx.mode.trans on),hx⟩⟩
    rw [on]

theorem original : Carries provider input scheme :=
  uniform (.slot 0) rfl (fun _ _ h => .slot rfl h)

theorem replacement : Carries other input scheme :=
  uniform (.app (.lam true (.slot 0)) (.slot 0)) rfl
    (fun _ _ h => .app .lam (.slot rfl h) h (.slot rfl h))

example : Carries (chain provider client) input output :=
  Realization.link original independent offers
example : Carries (chain other client) input output :=
  Realization.link replacement independent offers

-- Determinism pins both views of the erased call to a single result.
theorem sameResult {env : List Value} (r : Real uses env) :
    ∃ v, Runs env (.app (.slot 0) .absent) v ∧
      Models (.fn funTy funTy) v ∧ Models (.fn pairTy pairTy) v := by
  obtain ⟨v,hv,m⟩ := Realization.specialize r 0 (t := .fn funTy funTy) ⟨rfl,.inl rfl⟩
  obtain ⟨w,hw,n⟩ := Realization.specialize r 0 (t := .fn pairTy pairTy) ⟨rfl,.inr rfl⟩
  exact ⟨v,hv,m,unique hw hv ▸ n⟩

abbrev Active := {a : Ty // a.on = true}
instance : Nonempty Active := ⟨⟨.data,rfl⟩⟩
def atType (a : Active) : Contract shared := fun i t => i.val = 0 ∧ t = idAt a.val
example : scheme = allAt atType := by
  funext i t
  apply propext
  constructor
  · rintro ⟨h,a,on,rfl⟩
    exact ⟨⟨a,on⟩,h,rfl⟩
  · rintro ⟨⟨a,on⟩,h,e⟩
    exact ⟨h,a,on,e⟩

theorem initial : Real input [.absent] := by
  refine ⟨⟨rfl,?_⟩,fun _ _ h => False.elim h⟩
  intro i
  change Fin 1 at i
  cases i using Fin.cases with
  | zero => rfl
  | succ j => exact Fin.elim0 j

-- The client works for any provider carrying this contract.
theorem reuse {f : Component param shared} (h : Carries f input scheme) :
    ∃ d, Real output d ∧ ∀ {t T : Term outputs.n} {p},
      Accepted outputs.ctx t T p → Ready d [.absent] p (chain f client).plan :=
  (Realization.link h independent offers).ready initial

-- Having some provider per instance does not give one provider for both.
def result (b : Bool) : Ty := if b then pairTy else funTy

theorem separate : ∀ b, ∃ v, Models (.fn .off (result b)) v := by
  intro b
  cases b with
  | false =>
    refine ⟨.closure false (.lam true (.slot 0)) [],_,_,rfl,fun _ _ =>
      ⟨_,.lam,_,_,rfl,fun v hv => ⟨v,.slot rfl hv,hv⟩⟩⟩
  | true =>
    refine ⟨.closure false (.pair (.slot 1) (.slot 1)) [.atom .left 7],
      _,_,rfl,fun _ _ => ⟨_,.pair (.slot rfl rfl) (.slot rfl rfl),_,_,rfl,rfl,rfl⟩⟩

theorem incompatible : ¬ ∃ v, ∀ b, Models (.fn .off (result b)) v := by
  rintro ⟨v,h⟩
  have step (b : Bool) : ∃ w, Runs [v] (.app (.slot 0) .absent) w ∧ Models (result b) w := by
    have m := h b
    rw [Models] at m
    obtain ⟨c,d,eq,k⟩ := m
    obtain ⟨_,r,s⟩ := k .absent rfl
    rw [eq]
    exact ⟨_,.app (.slot rfl rfl) .absent rfl r,s⟩
  obtain ⟨x,l,m⟩ := step true
  obtain ⟨y,r,n⟩ := step false
  change Models (.pair .data .data) x at m
  change Models (.fn .data .data) y at n
  rw [Models] at m; rw [Models] at n
  obtain ⟨_,_,rfl,_⟩ := m
  obtain ⟨_,_,rfl,_⟩ := n
  cases unique l r

-- Exercise both instantiations with the same physical input slot and
-- with both provider bodies, without inlining either body into the client.
def trial (f : Component param shared) : E Bool := do
  let some code := emit (f.plan 0) | throw "provider"
  let sharedValue ← eval 32 [.absent] code
  let some cf := emit (client.plan 0) | throw "function use"
  let some cp := emit (client.plan 1) | throw "pair use"
  let env := [sharedValue,Value.absent,.atom .left 7,.atom .right 8]
  let .pair (.atom .left 7) (.atom .right 8) ←
    eval 32 env (.app cp (.pair (.slot 2) (.slot 3))) | throw "pair"
  let .atom .left 7 ← eval 32 env (.app (.app cf (.lam true (.slot 0))) (.slot 2))
    | throw "function"
  return true

#guard (trial provider).toOption == some true
#guard (trial other).toOption == some true
-- B2.2m certificates embed without repeating their local runtime checks.
example : Carries Tests.Ready.link (fixed Tests.Derive.cert.source)
    (fixed Tests.Derive.cert.target) := fromCertificate Tests.Derive.cert

-- Exercise the joined frame as well as the independent client.
example : ∃ d, Real output d ∧ ∀ {t T : Term outputs.n} {p},
    Accepted outputs.ctx t T p → Ready d [.absent] p (chain other client).plan :=
  reuse replacement

end Tests.Realization
