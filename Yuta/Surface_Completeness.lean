import Yuta.Surface_Witness

/-! Exact success criteria for the checked world. The input relation uses
the actual parser and single-argument elaborator. The output relation uses
the source normal form, payload projection and surface decoder. Neither
relation invokes the evaluator whose success is being proved. -/
namespace Surface
open Yuta.Term Yuta.Metatheory Yuta.Observation
open AutoRegion.Joint.Closure.IssuedRun

/-- Dependent arguments are checked left to right. Each accepted argument
instantiates the next domain, and elaboration can extend the world. -/
inductive World.Arguments {α : Type} (scope : List String) (read : α → Err Syn) :
    List α → World → Expr → Expr → World → Expr → Expr → Prop where
  | nil : Arguments scope read [] w t a w t a
  | cons {src xs w t ty k b a body syn x next out call result}
      (domain : compute ty = .ok (.pi k b a body))
      (parsed : read src = .ok syn)
      (checked : ({w with shorts := {}} : World).step
        (do full (← check {mods := scope} syn a)) = .ok (x,next))
      (rest : Arguments scope read xs next (.app t x) (subst [x] body) out call result) :
      Arguments scope read (src::xs) w t ty out call result

private theorem World.Arguments.loop_iff {α : Type} {scope : List String} {read : α → Err Syn}
    {xs : List α} {w out : World} {t ty call result : Expr} :
    (forIn xs (w,ty,t) fun src (world,ty,call) => do
      let .pi _ _ a body ← compute ty | throw "arity"
      let (x,next) ← {world with shorts := {}}.step
        (do full (← check {mods := scope} (← read src) a))
      return .yield (next,subst [x] body,.app call x) : Err _) = .ok (out,result,call) ↔
      Arguments scope read xs w t ty out call result := by
  constructor
  · induction xs generalizing w t ty with
    | nil =>
      intro h
      change Except.ok (ε := String) (w,ty,t) = .ok (out,result,call) at h
      cases h
      exact .nil
    | cons src xs ih =>
      rw [List.forIn_cons,bindOK]
      rintro ⟨step,hit,tail⟩
      obtain ⟨pi,domain,hit⟩ := bindOK.mp hit
      cases pi <;> try contradiction
      obtain ⟨⟨x,next⟩,checked,hit⟩ := bindOK.mp hit
      cases hit
      cases parsed : read src with
      | error msg => rw [parsed] at checked; contradiction
      | ok syn =>
        rw [parsed] at checked
        exact .cons domain parsed checked (ih tail)
  intro args
  induction args with
  | nil => rfl
  | cons domain parsed checked _ ih =>
    rw [List.forIn_cons]
    refine bindOK.mpr ⟨.yield _,?_,ih⟩
    simp only [parsed]
    refine bindOK.mpr ⟨_,domain,?_⟩
    refine bindOK.mpr ⟨_,checked,?_⟩
    rfl

/-- The source entry must name a checked function, and argument checking
must leave no unresolved input. No invocation of prepareRun is assumed. -/
def World.Inputs {α : Type} (w : World) (key : String) (inputs : List α) (read : α → Err Syn)
    (out : World) (scope : List String) (call ty : Expr) : Prop :=
  ∃ e f, w.core.fns.lookup key = some e ∧ e.state = .done f ∧
    f.law = false ∧ inputs.length = f.names.length ∧ scope = e.scope ∧
    Arguments scope read inputs w.core (.global f.key) f.ty out call ty ∧
    out.telling "the input" call = none

theorem World.prepareRun_iff {α : Type} (w : World) (key : String) (inputs : List α)
    (read : α → Err Syn) (out : World) (scope : List String) (call ty : Expr) :
    w.prepareRun key inputs read = .ok (out,scope,call,ty) ↔
      w.Inputs key inputs read out scope call ty := by
  unfold prepareRun
  constructor
  · intro hit
    dsimp only at hit
    split at hit <;> try contradiction
    rename_i e found
    split at hit <;> try contradiction
    rename_i f done
    split at hit <;> try contradiction
    rename_i fn
    split at hit <;> try contradiction
    rename_i arity
    obtain ⟨⟨world,a,t⟩,loop,hit⟩ := bindOK.mp hit
    dsimp only at hit
    split at hit <;> try contradiction
    rename_i clear
    cases hit
    exact ⟨e,f,found,done,by simpa using fn,by simpa using arity,rfl,
      Arguments.loop_iff.mp loop,by
        cases h : out.telling "the input" call with
        | none => rfl
        | some why => exact (clear why h).elim⟩
  · rintro ⟨e,f,found,done,fn,arity,rfl,args,clear⟩
    simp only [found,done,fn,Bool.false_eq_true,↓reduceIte,arity,beq_self_eq_true]
    refine bindOK.mpr ⟨_,Arguments.loop_iff.mpr args,?_⟩
    simp [clear]
    rfl

/-- The source normal form determines every successful observation of
the returned heap. No bound on the execution of the closed call is needed. -/
theorem Kernel.Call.observe_iff {d : Kernel} {t r} (c : d.Call t)
    (whole : Yuta.Admission.Whole d.module.items)
    (path : Star (d.module.scope.at_ (d.entry t)) r) (normal : Compute.settled r = true)
    (l : Nat) (b : View) :
    observeOwned c whole l = .ok b ↔ payload d.families l r = .ok b := by
  obtain ⟨v,z,out,_,_,_,holds,⟨_,eq⟩,rep,_⟩ := AutoRegion.Joint.Closure.IssuedRun.closed c whole
  change (runClosed c whole).value = (z,out.map AutoRegion.Joint.Closure.pack) at eq
  unfold observeOwned
  simp only [eq,heapView_eq _ _ rep]
  exact Machine.shows l holds path normal

/-- A declaratively checked call with visible data. Open scopes additionally
need the normalizer to reach the answer within its actual bound. -/
def Kernel.Displayable (d : Kernel) (t ty : Expr) (b : View) : Prop :=
  (fixedAt 0 t && fixedAt 0 ty) = true ∧
  Yuta.Admission.CheckedTerm d.fams d.module.scope (d.entry t) (d.entry ty) ∧
  ∃ r, Star (d.module.scope.at_ (d.entry t)) r ∧ Compute.settled r = true ∧
    payload d.families limit r = .ok b ∧
    (d.isClosed = false → compute (d.module.scope.at_ (d.entry t)) = .ok r)

theorem Kernel.runView_iff (d : Kernel) (t ty : Expr) (refused : Unit → String) (b : View) :
    d.runView t ty refused = .ok b ↔ d.Displayable t ty b := by
  constructor
  · intro hit
    obtain ⟨ok,r,path,normal,shown,_⟩ := d.runView_safe hit
    obtain ⟨fixed,checked⟩ := (d.accepts_iff t ty).mp ok
    refine ⟨fixed,checked,r,path,normal,shown,?_⟩
    intro h
    unfold runView runViewUsing at hit
    rw [dite_eq_right (by simp [h]),(d.checkedScope_iff t ty).mpr ⟨ok,rfl⟩] at hit
    obtain ⟨w,done,_⟩ := bindOK.mp hit
    obtain ⟨p,s⟩ := Compute.correct done
    exact done.trans (congrArg Except.ok (Compute.unique (p.join.symm.trans path.join) s normal))
  · rintro ⟨fixed,checked,r,path,normal,shown,bound⟩
    have ok := (d.accepts_iff t ty).mpr ⟨fixed,checked⟩
    unfold runView runViewUsing
    split
    · obtain ⟨c,e⟩ := Option.isSome_iff_exists.mp ((d.compileCall_iff t ty).mpr ok)
      rw [e]
      exact (c.observe_iff _ path normal _ _).mpr shown
    · rename_i h
      rw [(d.checkedScope_iff t ty).mpr ⟨ok,rfl⟩]
      exact bindOK.mpr ⟨r,bound (by simpa using h),by simp [shown,Except.mapError]⟩

/-- For a closed scope the normal-form specification is already complete.
There is no additional premise about evaluation fuel or the heap. -/
theorem Kernel.runView_closed_iff (d : Kernel) (closed : d.isClosed)
    (t ty : Expr) (refused : Unit → String) (b : View) :
    d.runView t ty refused = .ok b ↔ d.NormalView t ty b := by
  refine ⟨fun h => d.runView_safe h, ?_⟩
  rintro ⟨ok,r,path,normal,shown,_⟩
  obtain ⟨fixed,checked⟩ := (d.accepts_iff t ty).mp ok
  exact (d.runView_iff ..).mpr ⟨fixed,checked,r,path,normal,shown,by simp [closed]⟩

/-- A function may be accepted and evaluated, but has no first-order view. -/
theorem Kernel.noFunctionView (d : Kernel) {t ty refused b k mode a body}
    (path : Star (d.module.scope.at_ (d.entry t)) (.lam k mode a body))
    (normal : Compute.settled (.lam k mode a body) = true) :
    d.runView t ty refused ≠ .ok b := by
  intro hit
  obtain ⟨_,r,p,s,shown,_⟩ := d.runView_safe hit
  have eq := Compute.unique (p.join.symm.trans path.join) s normal
  subst r
  generalize limit = n at shown
  cases n <;> simp [payload] at shown

/-- Description of a printable result independent of runView and runClosed. -/
def World.Displays {α : Type} (w : World) (key : String) (inputs : List α)
    (read : α → Err Syn) (text : String) : Prop :=
  ∃ world scope call ty view result,
    w.Inputs key inputs read world scope call ty ∧
    world.env.kernel.Displayable call ty view ∧
    world.readView ty view = some result ∧
    {world with readers := some scope, shapes := []}.print [] result = text

theorem World.runWith_iff {α : Type} (w : World) (key : String) (inputs : List α)
    (read : α → Err Syn) (text : String) :
    w.runWith key inputs read = .ok text ↔ w.Displays key inputs read text := by
  constructor
  · intro hit
    obtain ⟨world,scope,call,ty,view,result,h,⟨refused,seen⟩,_,decoded,printed⟩ :=
      w.runWith_safe hit
    exact ⟨world,scope,call,ty,view,result,(w.prepareRun_iff ..).mp h,
      (world.env.kernel.runView_iff _ _ refused _).mp seen,decoded,printed⟩
  · rintro ⟨world,scope,call,ty,view,result,h,ok,decoded,rfl⟩
    unfold runWith runUsing
    refine bindOK.mpr ⟨_,(w.prepareRun_iff ..).mpr h,?_⟩
    refine bindOK.mpr ⟨view,(world.env.kernel.runView_iff _ _ _ _).mpr ok,?_⟩
    simp [decoded]; rfl

/-- Success without prescribing the printed text. The final premise checks
that the visible data can be decoded at the surface result type. -/
theorem World.runWith_succeeds_iff {α : Type} (w : World) (key : String) (inputs : List α)
    (read : α → Err Syn) :
    (∃ text, w.runWith key inputs read = .ok text) ↔
    ∃ world scope call ty view, w.Inputs key inputs read world scope call ty ∧
      world.env.kernel.Displayable call ty view ∧ (world.readView ty view).isSome = true := by
  constructor
  · rintro ⟨text,hit⟩
    obtain ⟨world,scope,call,ty,view,result,h,ok,decoded,_⟩ :=
      (w.runWith_iff ..).mp hit
    exact ⟨world,scope,call,ty,view,h,ok,Option.isSome_iff_exists.mpr ⟨result,decoded⟩⟩
  · rintro ⟨world,scope,call,ty,view,h,ok,decodes⟩
    obtain ⟨result,decoded⟩ := Option.isSome_iff_exists.mp decodes
    exact ⟨_,(w.runWith_iff ..).mpr ⟨world,scope,call,ty,view,result,h,ok,decoded,rfl⟩⟩

theorem World.run_iff (w : World) (key : String) (inputs : List String) (text : String) :
    w.run key inputs = .ok text ↔ w.Displays key inputs parseTerm text :=
  w.runWith_iff ..

theorem CheckedWorld.runParsed_iff {prepare : Builder} {all : List Spec}
    (c : CheckedWorld prepare all) (key : String) (inputs : List Syn) (text : String) :
    c.runParsed key inputs = .ok text ↔ c.world.Displays key inputs .ok text :=
  c.world.runWith_iff ..

theorem CheckedWorld.run_iff {prepare : Builder} {all : List Spec}
    (c : CheckedWorld prepare all) (key : String) (inputs : List String) (text : String) :
    c.run key inputs = .ok text ↔ c.world.Displays key inputs parseTerm text :=
  c.world.run_iff ..

#print axioms Kernel.runView_iff
#print axioms World.runWith_succeeds_iff
#print axioms World.run_iff
#print axioms CheckedWorld.runParsed_iff
end Surface
