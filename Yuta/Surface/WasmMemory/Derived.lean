import Yuta.Surface.WasmMemory.RuleSound
namespace Surface.Wasm.Memory.Path.LinearIR
open Pool

variable {D : Layout} {rs : List (Nat × Root)} {s t : State} {ns : Bank}
    {u : View} {r v d : Nat} {k : Kind} {c : Context} {api : Interface} {tail : List Task}
    {ts : Types} {a b : Facts} {m n : Mode} {abi : Targets}

theorem answer_unique {ys zs : List Value} {l : List Task} (step : Step c s tail t l)
    (a₁ : Answer c s ys tail) (a₂ : Answer c s zs tail) : ys = zs := by
  cases step with
  | direct =>
    obtain ⟨h,e⟩ := a₁
    obtain ⟨g,q⟩ := a₂
    rw [e] at q
    cases q; rfl
  | set | indirect | choose | join | endCase => exact Eq.trans a₁ (Eq.symm a₂)

theorem chosen {α : Type} {cs : List α} {block : α} {j : Word}
    (hit : cs[j.val]? = some block) (tag : (view s).val v = j.val) :
    branch cs.length (eval s (.var v)).1 = j.val := by
  have lt := (List.getElem?_eq_some_iff.mp hit).choose
  change min ((view s).val v) (cs.length-1) = j.val
  rw [tag]; omega

theorem derived {id : Nat} {f : Body} {sig : Signature} {cert : Certificate}
    (accepted : localPlan ts id f sig = .ok cert) (planEq : c.plan = cert.plan)
    (pop : Populated ts f sig) (defs : D.defs = ts.defs) (info : c.info = ts.info)
    (pr : Calls D abi api c.invoke) :
    Typing ts c api (along ts f sig (mark D ts abi rs)) := by
  refine recorded_typing accepted planEq pop (fun h => mark_shape defs pr h) ?_
  intro a k s ns b t l ys assigned safe back step auditOk ans observed
  have needs := (mark_shape defs pr assigned).operands
  obtain ⟨zs,answer,placed,_⟩ := transfer_bank pr.toCallEffects safe.1 back needs step auditOk
  have same := answer_unique step ans answer
  subst zs
  refine ⟨placed.unique,?_⟩
  obtain ⟨_,m,code,real⟩ := assigned
  cases code with
  | @atom _ z _ _ _ _ align rule ok next =>
    have same : z = b := by
      cases rule <;> simp only [mk,audit] at auditOk <;> exact Except.ok.inj (ok.symm.trans auditOk)
    subst z
    obtain ⟨rfl,h⟩ := rule.sound info pr defs observed align ok real safe back step ans
    exact ⟨_,next,h⟩
  | join _ fresh ok next =>
    obtain ⟨_,h⟩ := join_step real.1 fresh step
    simp only [audit,ok] at auditOk
    cases auditOk
    cases step
    exact ⟨_,next,h,by simp⟩
  | copy _ fresh ne protect ok next =>
    simp only [audit,ok] at auditOk
    cases auditOk
    cases step
    refine ⟨_,next,relocate real.1 rfl rfl ?_ (put_ne ne _ _) (put_ne ne _ _),?_⟩
    · intro q k h; exact ⟨put_ne (fresh q k h) _ _,put_ne (fresh q k h) _ _⟩
    · intro q eq; cases eq
      simpa [Field,Ref,view,update,assign,Path.bind,put_ne protect] using real.2 _ rfl
  | split _ arms =>
    cases step with
    | choose picked =>
      exact ⟨_,arms _ _ _ _ picked auditOk,switch_local real.1 _ _ _,by simp⟩
  | cases _ arms =>
    cases step with
    | endCase picked =>
      exact ⟨_,arms _ _ _ picked auditOk,switch_local real.1 _ _ _,by simp⟩
  | choose _ hit ok decl next =>
    have eq := chosen hit real.1
    cases step with
    | choose picked =>
      simp only [audit,eq,ok] at auditOk
      cases auditOk
      rw [eq,hit] at picked
      cases picked
      rw [info,eq]
      exact ⟨_,next,arm_step real ts.info,decl⟩
  | branch _ hit ok decl next =>
    have eq := chosen hit real.1
    cases step with
    | endCase picked =>
      simp only [audit,eq,ok] at auditOk
      cases auditOk
      rw [eq,hit] at picked
      cases picked
      rw [info,eq]
      exact ⟨_,next,arm_step real ts.info,decl⟩
  | give | again | call => cases step

theorem safe_body {id : Nat} {f : Body} {sig : Signature} {cert : Certificate} {fault : Fault}
    (accepted : localPlan ts id f sig = .ok cert)
    (planEq : c.plan = cert.plan) (info : c.info = ts.info)
    (pop : Populated ts f sig)
    (defs : D.defs = ts.defs) (pr : Calls D abi api c.invoke)
    (entry : Good s.heap) (clean : s.tickets = [])
    (back : Backed s.heap ns) (reg : c.plan.sizes ⊆ s.heap.sizes)
    (bindRow : Facts.bindRow {} (List.range f.params) sig.args = .ok a)
    (code : Code D ts abi rs a (.localAt r k) (tasks (f.code,f.last)))
    (input : Local D (view s) ns rs r k) : ¬ Fails c f s (.violation fault) := by
  refine no_violation accepted planEq info pop (derived (rs := rs) accepted planEq pop defs info pr)
    pr.toCallEffects entry clean back reg ?_
  intro b e
  rw [bindRow] at e
  cases e
  exact ⟨.start bindRow,back.unique,_,code,input,by simp⟩

end Surface.Wasm.Memory.Path.LinearIR
