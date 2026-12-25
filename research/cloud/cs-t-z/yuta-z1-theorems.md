# Z1　代表定理の型と Lean 公理依存

対象は選定した宣言のみ。型に現れる数学的前提と、証明項が参照する Lean の公理は別に読む。

## CS01　ConstructionSpec.underClient

research/ConstructionSpec.lean

~~~lean
ConstructionSpec.underClient {W B V X : Type} {I R O P : ModuleBoundary.Interface}
  (read : ModuleBoundary.Component I R → ConstructionSpec.Rel W B) (g : ModuleBoundary.Component O P)
  (v : ModuleBoundary.Component I O → V) (u : ModuleBoundary.Component I P → X)
  (shape :
    ∀ (a b : ModuleBoundary.Component I O), v a = v b → u (ModuleBoundary.chain a g) = u (ModuleBoundary.chain b g))
  {a b : ModuleBoundary.Component I O} (h : ConstructionSpec.Exchange (ConstructionSpec.observe read) v a b) :
  ConstructionSpec.Exchange (ConstructionSpec.observe read) u (ModuleBoundary.chain a g) (ModuleBoundary.chain b g)
~~~

公理依存　Classical.choice, Quot.sound, propext

## CS01　ConstructionSpec.synthIff

research/ConstructionSpec.lean

~~~lean
ConstructionSpec.synthIff {C W B : Type} (d : ConstructionSpec.Sem C W B) (s : ConstructionSpec.Spec C W B)
  [DecidablePred (ConstructionSpec.Meets d s)] (pool : List C) (c : C) :
  (∃ v, v ∈ ConstructionSpec.synth d s pool ∧ v.val = c) ↔ c ∈ pool ∧ ConstructionSpec.Meets d s c
~~~

公理依存　Quot.sound, propext

## CS09　Requirement.exactCompletion

research/Requirement.lean

~~~lean
Requirement.exactCompletion {I J O : ModuleBoundary.Interface} (P : ModuleBoundary.Component I O → Prop)
  (g : ModuleBoundary.Component J O) : (∃ f, Requirement.residual P g f) ↔ ∃ c, P c ∧ ∃ f, ModuleBoundary.chain f g = c
~~~

公理依存　Classical.choice, Quot.sound, propext

## CS09　Requirement.typedButImpossible

research/Requirement.lean

~~~lean
Requirement.typedButImpossible :
  YutaCore.TypedSub Requirement.two✝ Requirement.one✝ Requirement.dup✝ ∧
    ¬∃ p,
        (∀ (i : Fin 2), YutaCore.Uses Requirement.one✝ true (Requirement.dup✝ i) (p i)) ∧
          YutaCore.Safe Requirement.two✝ Requirement.one✝ (YutaCore.Plan.columns p)
~~~

公理依存　Classical.choice, Quot.sound, propext

## CS09　Requirement.independent

research/Requirement.lean

~~~lean
Requirement.independent {X Y : Type} (R : X → Y → Prop) :
  (∃ P Q, ∀ (x : X) (y : Y), R x y ↔ P x ∧ Q y) ↔ ∀ (x : X) (y : Y) (u : X) (v : Y), R x y → R u v → R x v
~~~

公理依存　なし

## CS17　Intervention.Swap.localToGlobal

research/Intervention.lean

~~~lean
Intervention.Swap.localToGlobal {X Y : Type} (R : X → Y → Prop) (L : X → X → Prop) (D : Y → Y → Prop)
  (rev : ∀ (x u : X), L x u → L u x)
  (conn : ∀ (x : X) (y : Y) (u : X) (v : Y), R x y → R u v → Intervention.Swap.Walk R L D x y u v) :
  Intervention.Swap.Square R L D ↔ ∃ P Q, ∀ (x : X) (y : Y), R x y ↔ P x ∧ Q y
~~~

公理依存　propext

## CS17　Intervention.Machine.noOrigin

research/Intervention.lean

~~~lean
Intervention.Machine.noOrigin {S A O : Type} (m : Intervention.Machine.Model S A O) (s : S) :
  ¬Intervention.Machine.faithful (Intervention.Machine.hidden m) fun z => z.snd = true
~~~

公理依存　Quot.sound

## CS25　Boundary.least

research/Boundary.lean

~~~lean
Boundary.least {A B O X : Type} (D : List A → List B → O) (s : List A → X) (h : Boundary.sufficient D s) (x z : List A)
  (e : s x = s z) : Boundary.view D x = Boundary.view D z
~~~

公理依存　Quot.sound, propext

## CS25　Boundary.autonomousCut

research/Boundary.lean

~~~lean
Boundary.autonomousCut {A G O : Type} (F : List A → G → O) (can : List A → A → Bool) (k : A → Bool) :
  Boundary.autonomous F can k ↔ ∀ (a b : A), Boundary.bound F can a b → k a = k b
~~~

公理依存　Classical.choice, Quot.sound, propext

## CS33　Protocol.least

research/Protocol.lean

~~~lean
Protocol.least {X Y Q M O : Type} (ask : Y → Q) (send : Q → X → M) (f : X → Y → O) (ok : Protocol.Exact ask send f)
  (q : Q) (x z : X) (e : send q x = send q z) : Protocol.row ask f q x = Protocol.row ask f q z
~~~

公理依存　Quot.sound

## CS33　Protocol.evolving

research/Protocol.lean

~~~lean
Protocol.evolving {A B O S : Type} [Inhabited O] (f : List A → List B → O) (save : List A → S) :
  Boundary.sufficient f save ↔
    (∃ step, ∀ (x : List A) (a : A), step (save x) a = save (x ++ [a])) ∧
      ∃ d, ∀ (x : List A) (y : List B), d y (save x) = f x y
~~~

公理依存　Classical.choice, Quot.sound, propext

## CS41　SemanticType.replace

research/SemanticType.lean

~~~lean
SemanticType.replace {X C : Type} (passes : X → C → Prop) (x y : X) :
  SemanticType.refines passes x y ↔
    ∀ (goal : C → Prop), SemanticType.admits passes goal x → SemanticType.admits passes goal y
~~~

公理依存　なし

## CS41　SemanticType.maximal

research/SemanticType.lean

~~~lean
SemanticType.maximal {X C : Type} (passes : X → C → Prop) (P : X → Prop) (G : C → Prop) :
  (SemanticType.safe passes P G ∧
      ∀ (U : X → Prop) (V : C → Prop),
        SemanticType.safe passes U V →
          (∀ (x : X), P x → U x) → (∀ (c : C), G c → V c) → (∀ (x : X), U x → P x) ∧ ∀ (c : C), V c → G c) ↔
    (∀ (x : X), P x ↔ SemanticType.admits passes G x) ∧ ∀ (c : C), G c ↔ SemanticType.common passes P c
~~~

公理依存　なし

## CS41　Recheck.global

research/SemanticType.lean

~~~lean
Recheck.global {I V O : Type} (f : (I → V) → O) [DecidableEq I] (ids : List I) (all : ∀ (i : I), i ∈ ids)
  (keep : I → Prop) :
  (∀ (x y : I → V), (∀ (i : I), keep i → x i = y i) → f x = f y) ↔ ∀ (i : I), Recheck.essential f i → keep i
~~~

公理依存　Classical.choice, Quot.sound, propext

## CS41　Incremental.exactLink

research/Incremental.lean

~~~lean
Incremental.exactLink {n : Nat} (es : List Incremental.Entry) (fuel : Nat) (x : YutaLink.Client n)
  (env : YutaLink.Registry n) (c : YutaLink.Choice n) (a : YutaLink.Allocation) :
  Incremental.incremental es fuel x env c a = YutaLink.link fuel x env c a
~~~

公理依存　Classical.choice, Quot.sound, propext

## CS41　Incremental.sameRequest

research/Incremental.lean

~~~lean
Incremental.sameRequest {n : Nat} (fuel : Nat) (g : YutaCore.Ctx n) (old new : YutaLink.Table n) (i : Fin n)
  {a b : YutaLink.Allocation} (x : YutaLink.Audited g old a) (y : YutaLink.Audited g new b)
  (body : (old i).source = (new i).source)
  (dep :
    ∀ (j : Fin n),
      (YutaLink.mentions (old i).source j || YutaLink.mentions (YutaCore.lookup g i) j) = true →
        YutaLink.images old j = YutaLink.images new j) :
  Incremental.request fuel g old i = Incremental.request fuel g new i
~~~

公理依存　Classical.choice, propext

## T　Origins.largestDomain

research/Origins.lean

~~~lean
Origins.largestDomain {X Y Z : Type} (app : X → Y → Z → Prop) (A : Y → Prop) (B : Y → Z → Prop) (p : X → Prop) :
  Origins.Le p (Origins.pi app A B) ↔
    Origins.Le p (Origins.total app A) ∧ Origins.Le (Origins.image (Origins.route app A) p) fun t => B t.fst t.snd
~~~

公理依存　propext

## T　Origins.uniform

research/Origins.lean

~~~lean
Origins.uniform {I V A : Type} (view : I → V) (ok : I → A → Prop) :
  Origins.implement view ok ↔ ∀ (v : V), ∃ a, ∀ (i : I), view i = v → ok i a
~~~

公理依存　Classical.choice

## T　OriginGrades.exactFits

research/OriginGrades.lean

~~~lean
OriginGrades.exactFits (x y : YutaCore.D) :
  OriginGrades.brief x = OriginGrades.brief y ↔ ∀ (b : YutaCore.Mode), YutaCore.Fits b x ↔ YutaCore.Fits b y
~~~

公理依存　Classical.choice, Quot.sound, propext

## T　OriginGrades.classify

research/OriginGrades.lean

~~~lean
OriginGrades.classify (i j : Fin 6) :
  (OriginGrades.brief (OriginGrades.grade i) = OriginGrades.brief (OriginGrades.grade j) ↔
      ∀ (b : Fin 5),
        YutaCore.Fits (OriginGrades.mode b) (OriginGrades.grade i) ↔
          YutaCore.Fits (OriginGrades.mode b) (OriginGrades.grade j)) ∧
    (OriginGrades.brief (OriginGrades.grade i) = OriginGrades.brief (OriginGrades.grade j) ↔ i = j ∨ ↑i ≥ 4 ∧ ↑j ≥ 4)
~~~

公理依存　Classical.choice, Quot.sound, propext

## U　UsageTrace.exact

research/UsageTrace.lean

~~~lean
UsageTrace.exact {n m : Nat} (s : UsageTrace.Wiring n m) (w : UsageTrace.Word n) :
  UsageTrace.record (UsageTrace.plug s w) = YutaCore.act (UsageTrace.matrix s) (UsageTrace.record w)
~~~

公理依存　Classical.choice, Quot.sound, propext

## U　UsageTrace.erasePlug

research/UsageTrace.lean

~~~lean
UsageTrace.erasePlug {n m : Nat} (s : UsageTrace.Wiring n m) (w : UsageTrace.Word n) :
  UsageTrace.visible (UsageTrace.plug s w) = List.flatMap (UsageTrace.visible ∘ s) (UsageTrace.visible w)
~~~

公理依存　Classical.choice, Quot.sound, propext

## U　UsageTrace.linear

research/UsageTrace.lean

~~~lean
UsageTrace.linear {n : Nat} (w : UsageTrace.Word n) (i : Fin n) :
  (YutaCore.Fits (YutaCore.Mode.pass YutaCore.PassMode.linear) (UsageTrace.record w i) ↔
      UsageTrace.logical w i = 1 ∧ UsageTrace.actual w i = 1) ∧
    (YutaCore.Fits (YutaCore.Mode.pass YutaCore.PassMode.erased) (UsageTrace.record w i) ↔
      UsageTrace.logical w i = 1 ∧ UsageTrace.actual w i = 0)
~~~

公理依存　Classical.choice, Quot.sound, propext

## U　UsageTrace.optimal

research/UsageFlow.lean

~~~lean
UsageTrace.optimal {n : Nat} (x : B20.Flow n) (z : ResourceAI.Box n) :
  ResourceAI.refines (some (ResourceBridge.summary x)) z ↔
    ResourceAI.refines (ResourceAI.alpha (UsageTrace.observations x)) z
~~~

公理依存　Classical.choice, Quot.sound, propext

## U　UsageTrace.budgets

research/UsageFlow.lean

~~~lean
UsageTrace.budgets {n : Nat} (g : YutaCore.Ctx n) (x : B20.Flow n) :
  B20.FitsAll g x ↔ ∀ (w : UsageTrace.Word n), UsageTrace.History x w → YutaCore.Budget g (UsageTrace.record w)
~~~

公理依存　Classical.choice, Quot.sound, propext

## U　UsageTrace.joint

research/UsageJoint.lean

~~~lean
UsageTrace.joint {n m : Nat} {S T : Type} {g : YutaCore.Ctx n} {h : YutaCore.Ctx m} {t A : YutaCore.Term n}
  {p : YutaCore.Plan n} {σ : YutaCore.Sub n m} {r : YutaCore.Plan.Images n m} {f : UsageTrace.Wiring n m}
  {w : UsageTrace.Word n} (a : YutaCore.Accepted g t A p) (subOK : YutaCore.Admissible g h σ r p)
  (cols : UsageTrace.Models f r) (history : UsageTrace.History (B20.project p) w) {src : UsageTrace.Rules n S}
  {dst : UsageTrace.Rules m T} {rel : S → T → Prop} (steps : UsageTrace.Sim src dst rel f) {x z : S} {y : T}
  (start : rel x y) (ok : UsageTrace.execute src w x = some z) {env target : List YutaRun.Value} {code : YutaRun.Code}
  (compiled : YutaRun.emit p = some code) (ready : YutaRun.Binding.Ready env target p r) :
  YutaCore.Accepted h (YutaCore.sub σ t) (YutaCore.sub σ A) (YutaCore.Plan.replace r p) ∧
    YutaCore.Budget h (UsageTrace.record (UsageTrace.plug f w)) ∧
      (∀ (i : Fin m), (YutaCore.modes h i).live = false → UsageTrace.actual (UsageTrace.plug f w) i = 0) ∧
        (∃ u, UsageTrace.execute dst (UsageTrace.plug f w) y = some u ∧ rel z u) ∧
          ∃ c,
            YutaRun.emit (YutaCore.Plan.replace r p) = some c ∧
              (∀ (i : Fin m), c.reads ↑i = true ↔ 0 < UsageTrace.actual (UsageTrace.plug f w) i) ∧
                (∀ (v : YutaRun.Value),
                    YutaRun.Meaning.Runs env code v → ∃ u, YutaRun.Meaning.Runs target c u ∧ YutaRun.Binding.Same v u) ∧
                  ∀ (u : YutaRun.Value),
                    YutaRun.Meaning.Runs target c u → ∃ v, YutaRun.Meaning.Runs env code v ∧ YutaRun.Binding.Same u v
~~~

公理依存　Classical.choice, Quot.sound, propext

## U　UsageTrace.moduleJoint

research/UsageJoint.lean

~~~lean
UsageTrace.moduleJoint {I J : ModuleBoundary.Interface} {S T : Type} (c : ModuleBoundary.Component I J)
  {p : YutaCore.Plan J.n} {t A : YutaCore.Term J.n} (a : YutaCore.Accepted J.ctx t A p)
  {input : YutaRun.Readiness.Profile I} {output : YutaRun.Readiness.Profile J}
  (pr : YutaRun.Readiness.Projects c input output) {g : List YutaRun.Value} (env : YutaRun.Readiness.Realizes input g)
  {code : YutaRun.Code} (emitOK : YutaRun.emit p = some code) {w : UsageTrace.Word J.n}
  (hist : UsageTrace.History (B20.project p) w) {f : UsageTrace.Wiring J.n I.n} (models : UsageTrace.Models f c.plan)
  {src : UsageTrace.Rules J.n S} {dst : UsageTrace.Rules I.n T} {rel : S → T → Prop}
  (steps : UsageTrace.Sim src dst rel f) {x z : S} {y : T} (start : rel x y)
  (run : UsageTrace.execute src w x = some z) :
  YutaCore.Accepted I.ctx (YutaCore.sub c.term t) (YutaCore.sub c.term A) (YutaCore.Plan.replace c.plan p) ∧
    UsageTrace.History (B20.project (YutaCore.Plan.replace c.plan p)) (UsageTrace.plug f w) ∧
      YutaCore.Budget I.ctx (UsageTrace.record (UsageTrace.plug f w)) ∧
        (∀ (i : Fin I.n), (YutaCore.modes I.ctx i).live = false → UsageTrace.actual (UsageTrace.plug f w) i = 0) ∧
          (∃ u, UsageTrace.execute dst (UsageTrace.plug f w) y = some u ∧ rel z u) ∧
            ∃ d b,
              YutaRun.Readiness.Realizes output d ∧
                YutaRun.emit (YutaCore.Plan.replace c.plan p) = some b ∧
                  (∀ (i : Fin I.n), b.reads ↑i = true ↔ 0 < UsageTrace.actual (UsageTrace.plug f w) i) ∧
                    (∀ (v : YutaRun.Value),
                        YutaRun.Meaning.Runs d code v → ∃ u, YutaRun.Meaning.Runs g b u ∧ YutaRun.Binding.Same v u) ∧
                      ∀ (u : YutaRun.Value),
                        YutaRun.Meaning.Runs g b u → ∃ v, YutaRun.Meaning.Runs d code v ∧ YutaRun.Binding.Same u v
~~~

公理依存　Classical.choice, Quot.sound, propext

## U　UsageTrace.VM.evalBound

research/UsageVM.lean

~~~lean
UsageTrace.VM.evalBound {n : Nat} {p : YutaCore.Plan n} {c : YutaRun.Code} {g : List YutaRun.Value} {v : YutaRun.Value}
  {fuel : Nat} (a : YutaRun.emit p = some c) (b : UsageTrace.VM.Builds c) (e : YutaRun.eval fuel g c = Except.ok v) :
  ∃ log, UsageTrace.VM.Loads g c v log ∧ ∀ (i : Fin n), min (List.count (↑i) log) 2 ≤ YutaCore.rank ((p.demand i).get 1)
~~~

公理依存　Classical.choice, Quot.sound, propext

## V　Obligation.conserved

research/Obligation.lean

~~~lean
Obligation.conserved {n : Nat} {w a d r : UsageTrace.Word n} (p : Obligation.Path w a d r) :
  Obligation.Balance (w ++ a) d r
~~~

公理依存　propext

## V　Obligation.noDouble

research/Obligation.lean

~~~lean
Obligation.noDouble {n : Nat} {w a d r : UsageTrace.Word n} (p : Obligation.Path w a d r)
  (fresh : ∀ (i : Fin n), UsageTrace.logical (w ++ a) i ≤ 1) (i : Fin n) :
  UsageTrace.logical d i + UsageTrace.logical r i ≤ 1
~~~

公理依存　Classical.choice, Quot.sound, propext

## V　Obligation.settled

research/Obligation.lean

~~~lean
Obligation.settled {n : Nat} {start fresh paid pending : UsageTrace.Word n}
  (h : Obligation.Path start fresh paid pending) :
  pending = [] ↔ ∀ (i : Fin n), UsageTrace.logical (start ++ fresh) i = UsageTrace.logical paid i
~~~

公理依存　Classical.choice, Quot.sound, propext

## V　Obligation.noSubtract

research/Obligation.lean

~~~lean
Obligation.noSubtract :
  ¬∃ f, ∀ (x y : UsageTrace.Word 1), f (UsageTrace.record (x ++ y) 0) (UsageTrace.record x 0) = UsageTrace.record y 0
~~~

公理依存　Classical.choice, Quot.sound, propext

## V　Obligation.policies

research/Obligation.lean

~~~lean
Obligation.policies (k : Nat) :
  (Obligation.Allowed false false k ↔ k = 1) ∧
    (Obligation.Allowed true false k ↔ k ≤ 1) ∧
      (Obligation.Allowed false true k ↔ 1 ≤ k) ∧ Obligation.Allowed true true k
~~~

公理依存　Classical.choice, Quot.sound, propext

## V　Obligation.matrixLaw

research/Obligation.lean

~~~lean
Obligation.matrixLaw {n m : Nat} {w u v : UsageTrace.Word n} (s : UsageTrace.Wiring n m)
  (h : Obligation.Balance w u v) :
  YutaCore.act (UsageTrace.matrix s) (UsageTrace.record w) =
    Obligation.joint (UsageTrace.plug s u) (UsageTrace.plug s v)
~~~

公理依存　Classical.choice, Quot.sound, propext

## V　Obligation.transfer

research/ObligationVM.lean

~~~lean
Obligation.transfer {n : Nat} {f o : Obligation.Cargo n} {g : List YutaRun.Value} {v : YutaRun.Value} {c : YutaRun.Code}
  (h : Obligation.Audit f g c v o) : List.Perm (Obligation.bag f) (Obligation.bag o)
~~~

公理依存　Classical.choice, propext

## V　Obligation.realized

research/ObligationVM.lean

~~~lean
Obligation.realized {n m : Nat} {f o : Obligation.Cargo m} {g : List YutaRun.Value} {c : YutaRun.Code}
  {v : YutaRun.Value} {p : YutaCore.Plan n} {s : UsageTrace.Wiring n m} {r : YutaCore.Plan.Images n m}
  {w : UsageTrace.Word n} {paid : UsageTrace.Word m} (a : UsageTrace.History (B20.project p) w)
  (b : UsageTrace.Models s r) (allocated : Obligation.Balance (UsageTrace.plug s w) paid (Obligation.bag f))
  (_emit : YutaRun.emit (YutaCore.Plan.replace r p) = some c) (h : Obligation.Audit f g c v o) :
  (YutaCore.Plan.replace r p).demand = Obligation.joint paid (Obligation.bag o) ∧
    ∃ k, ∀ (j : Nat), j ≥ k → YutaRun.eval j g c = Except.ok v
~~~

公理依存　Classical.choice, Quot.sound, propext

## W　Future.fundamental

research/Future.lean

~~~lean
Future.fundamental {n : Nat} {s : YutaRun.Readiness.Scope} {g : List YutaRun.Value} {f : Obligation.Cargo n}
  {c : YutaRun.Code} {t : YutaRun.Readiness.Ty} (chk : YutaRun.Readiness.Checks s c t) (safe : Future.gate c = true)
  (env : Future.Frame s g f (Future.hits c)) : ∃ v o, Obligation.Audit f g c v o ∧ Future.Good t v o
~~~

公理依存　Classical.choice, Quot.sound, propext

## W　Future.checked

research/FuturePlan.lean

~~~lean
Future.checked {n m : Nat} {Γ : YutaCore.Ctx n} {t A : YutaCore.Term n} {p : YutaCore.Plan n}
  {s : YutaRun.Readiness.Scope} {c : YutaRun.Code} {a : YutaRun.Readiness.Ty} {g : List YutaRun.Value}
  {f : Obligation.Cargo m} (accept : YutaCore.Accepted Γ t A p) (subset : Future.simple p)
  (emitOK : YutaRun.emit p = some c) (shape : YutaRun.Readiness.Checks s c a) (len : g.length = n)
  (env : Future.Inventory s g f (Future.charged Γ)) :
  ∃ v o,
    Obligation.Audit f g c v o ∧
      Future.Good a v o ∧
        List.Perm (Obligation.bag f) (Obligation.bag o) ∧ ∃ k, ∀ (j : Nat), j ≥ k → YutaRun.eval j g c = Except.ok v
~~~

公理依存　Classical.choice, Quot.sound, propext

## W　Future.Tests.lostPermission

research/FutureCases.lean

~~~lean
Future.Tests.lostPermission :
  ¬Future.Good Future.Tests.copyShape (YutaRun.Value.closure true Future.Tests.dup [YutaRun.Value.absent])
      (Obligation.Cargo.zero.pair Obligation.Cargo.zero).fn
~~~

公理依存　Classical.choice, propext

## W　Future.Tests.ghostRun

research/FutureCases.lean

~~~lean
Future.Tests.ghostRun :
  ∃ y o,
    Obligation.Audit Future.Tests.input [Future.Tests.x, YutaRun.Value.absent] Future.Tests.erasedCode y o ∧
      Future.Good (YutaRun.Readiness.Ty.off.pair YutaRun.Readiness.Ty.data) y o ∧
        List.Perm (Obligation.bag Future.Tests.input) (Obligation.bag o) ∧
          ∃ k,
            ∀ (j : Nat),
              j ≥ k → YutaRun.eval j [Future.Tests.x, YutaRun.Value.absent] Future.Tests.erasedCode = Except.ok y
~~~

公理依存　Classical.choice, Quot.sound, propext

## X　Permission.copies

research/Permission.lean

~~~lean
Permission.copies {m : Nat} (k : Nat) (z : Obligation.Cargo m) : Permission.Copies k z ↔ k = 1 ∨ Obligation.bag z = []
~~~

公理依存　Quot.sound, propext

## X　Permission.arbitrary

research/Permission.lean

~~~lean
Permission.arbitrary {n : Nat} (Γ : YutaCore.Ctx n) (p : YutaCore.Plan (n + 1))
  (ok : ∀ (i : Fin n), Permission.within (YutaCore.modes Γ i) (p.demand i.succ)) :
  YutaCore.Capture Γ YutaCore.Calls.many p ↔
    ∀ (i : Fin n) (extra : Nat), Permission.within (YutaCore.modes Γ i) (Permission.again (p.demand i.succ) extra)
~~~

公理依存　Classical.choice, Quot.sound, propext

## X　Permission.probes

research/Permission.lean

~~~lean
Permission.probes (a b : YutaCore.Mode) :
  (∀ (d : YutaCore.D), YutaCore.Fits a d ↔ YutaCore.Fits b d) ↔ Permission.signature a = Permission.signature b
~~~

公理依存　Classical.choice, Quot.sound, propext

## X　Permission.runtimeExact

research/Permission.lean

~~~lean
Permission.runtimeExact (a b : YutaCore.Mode) :
  Permission.project a = Permission.project b ↔ Permission.observable a = Permission.observable b
~~~

公理依存　Classical.choice, propext

## X　Permission.losesLogical

research/Permission.lean

~~~lean
Permission.losesLogical :
  ¬∃ test, ∀ (b : YutaCore.Mode) (d : YutaCore.D), test (Permission.project b) d ↔ YutaCore.Fits b d
~~~

公理依存　Classical.choice, Quot.sound, propext

## X　Permission.allTags

research/Permission.lean

~~~lean
Permission.allTags (d : YutaCore.Family.Decl) :
  Permission.sharedFamily d = true ↔
    ∀ (c : YutaCore.Family.Constructor d.parameters d.indices),
      c ∈ d.constructors → ∀ (i : Fin c.arity), YutaCore.unrestricted (YutaCore.modes c.fields.ctx i) = true
~~~

公理依存　Classical.choice, Quot.sound, propext

## X　Permission.fundamental

research/PermissionVM.lean

~~~lean
Permission.fundamental {n : Nat} {s : Permission.Scope} {g : List YutaRun.Value} {f : Obligation.Cargo n}
  {c : YutaRun.Code} {t : Permission.View} (chk : Permission.Checks s c t)
  (env : Permission.Frame s g f (Future.hits c)) : ∃ v o, Obligation.Audit f g c v o ∧ Permission.Good t v o
~~~

公理依存　Classical.choice, Quot.sound, propext

## X　Permission.forget

research/PermissionVM.lean

~~~lean
Permission.forget {s : Permission.Scope} {c : YutaRun.Code} {t : Permission.View} (h : Permission.Checks s c t) :
  YutaRun.Readiness.Checks (Permission.View.erase ∘ s) c t.erase
~~~

公理依存　Classical.choice, Quot.sound, propext

## X　Permission.corrected

research/PermissionCases.lean

~~~lean
Permission.corrected :
  Permission.Good Permission.copyView (YutaRun.Value.closure true Future.Tests.dup [YutaRun.Value.absent])
    (Obligation.Cargo.zero.pair Obligation.Cargo.zero).fn
~~~

公理依存　Classical.choice, Quot.sound, propext

## X　Permission.admitted

research/PermissionCases.lean

~~~lean
Permission.admitted (k : YutaCore.Calls) (b : YutaCore.Mode) (h : b = Future.lin ∨ b = Future.Tests.reuse) :
  YutaCore.Accepted Future.Tests.gamma (Permission.idTerm k b) (Permission.idType k b)
    (YutaCore.Plan.lam b (YutaCore.Plan.var 0))
~~~

公理依存　Classical.choice, Quot.sound, propext

## X　Permission.preparedRun

research/PermissionCases.lean

~~~lean
Permission.preparedRun {m : Nat} {t : YutaCore.Family.Table} {hd : YutaCore.Case.Header t} {M : YutaCore.Case.Motive hd}
  {e : YutaCore.Case.Elim hd M} {I : ModuleBoundary.Interface} (p : YutaRun.Case.Program e)
  (a : ModuleBoundary.Case.Call I e) {k : Nat} {g : List YutaRun.Value} {x : YutaRun.Case.Packet hd}
  (ready : YutaRun.Case.prepare k g a = Except.ok x) {s : Permission.Scope} {b : Permission.View}
  (h : Permission.Checks s (p.code a.slot) b) (r : Nat → Obligation.Cargo m)
  (ok : ∀ (i : Nat), i < x.frame.length → Permission.Good (s i) (YutaRun.Meaning.read x.frame i) (r i))
  (use : ∀ (i : Nat), i < x.frame.length → Permission.Local (s i) (Future.hits (p.code a.slot) i))
  (out : ∀ (i : Nat), i ≥ x.frame.length → Future.hits (p.code a.slot) i = 0) :
  ∃ v w,
    Permission.Good b v w ∧
      List.Perm (Obligation.bag (Permission.bundle x.frame r)) (Obligation.bag w) ∧
        ∃ fuel, ∀ (j : Nat), j ≥ fuel → YutaRun.Case.run j p g a = Except.ok v
~~~

公理依存　Classical.choice, Quot.sound, propext

## X　Permission.route

research/PermissionCases.lean

~~~lean
Permission.route {I J : ModuleBoundary.Interface} (f : ModuleBoundary.Component I J) (i : Fin I.n)
  (lin : YutaCore.modes I.ctx i = YutaCore.Mode.pass YutaCore.PassMode.linear) (codes : Fin J.n → YutaRun.Code)
  (compiled :
    ∀ (j : Fin J.n),
      (YutaCore.modes J.ctx j).live = true → YutaRun.emit (f.plan j) = some (codes j) ∧ Future.simple (f.plan j)) :
  ∃ j,
    YutaCore.modes J.ctx j = YutaCore.Mode.pass YutaCore.PassMode.linear ∧
      Future.hits (codes j) ↑i = 1 ∧
        ∀ (k : Fin J.n), k ≠ j → (YutaCore.modes J.ctx k).live = true → Future.hits (codes k) ↑i = 0
~~~

公理依存　Classical.choice, Quot.sound, propext

## Core　YutaCheck.sound

YutaCheck/Check.lean

~~~lean
YutaCheck.sound {n fuel : Nat} {g : YutaCore.Ctx n} {t a : YutaCore.Term n} {p : YutaCore.Plan n}
  (h : YutaCheck.check fuel g t a = Except.ok p) : YutaCore.Accepted g t a p
~~~

公理依存　Classical.choice, Quot.sound, propext

## B22　YutaRun.Guarantees.ready_iff

YutaRun/Guarantees.lean

~~~lean
YutaRun.Guarantees.ready_iff {g : List YutaRun.Value} {n m : Nat} (p : YutaCore.Plan n) (s : YutaCore.Plan.Images n m)
  (code : Fin n → YutaRun.Code) (em : ∀ (i : Fin n), p.reads i = true → YutaRun.emit (s i) = some (code i))
  (ok :
    ∀ (i : Fin n), p.reads i = true → YutaRun.Guarantees.Protects g (code i) fun x => YutaRun.Meaning.live x = true) :
  (∃ d, YutaRun.Binding.Ready d g p s) ↔ ∀ (i : Fin n), p.reads i = true → YutaRun.Guarantees.Halts g (code i)
~~~

公理依存　Classical.choice, Quot.sound, propext

## B22　YutaRun.Guarantees.checked_ready_iff

YutaRun/Guarantees.lean

~~~lean
YutaRun.Guarantees.checked_ready_iff {g : List YutaRun.Value} {n m : Nat} (p : YutaCore.Plan n)
  (s : YutaCore.Plan.Images n m) (code : Fin n → YutaRun.Code) (scope : Fin n → YutaRun.Readiness.Scope)
  (ty : Fin n → YutaRun.Readiness.Ty) (em : ∀ (i : Fin n), p.reads i = true → YutaRun.emit (s i) = some (code i))
  (localOk :
    ∀ (i : Fin n),
      p.reads i = true →
        YutaRun.Readiness.Checks (scope i) (code i) (ty i) ∧ YutaRun.Guarantees.Fits (scope i) g ∧ (ty i).on = true) :
  (∃ d, YutaRun.Binding.Ready d g p s) ↔ ∀ (i : Fin n), p.reads i = true → YutaRun.Guarantees.Halts g (code i)
~~~

公理依存　Classical.choice, Quot.sound, propext

## B22　YutaRun.Realization.fromCertificate

YutaRun/Realization.lean

~~~lean
YutaRun.Realization.fromCertificate {I J : ModuleBoundary.Interface} {f : ModuleBoundary.Component I J}
  (cert : YutaRun.Derive.Certificate f) :
  YutaRun.Realization.Carries f (YutaRun.Realization.fixed cert.source) (YutaRun.Realization.fixed cert.target)
~~~

公理依存　Classical.choice, Quot.sound, propext

## B22　YutaRun.Residual.conversion

YutaRun/Residual.lean

~~~lean
YutaRun.Residual.conversion {n m : Nat} {a b : YutaCore.Term n} (eq : YutaCore.Join a b) (σ : YutaCore.Sub n m)
  {l r : Nat} {x : YutaCheck.NF (YutaCore.sub σ a)} {y : YutaCheck.NF (YutaCore.sub σ b)}
  (hx : YutaCheck.norm l (YutaCore.sub σ a) = Except.ok x) (hy : YutaCheck.norm r (YutaCore.sub σ b) = Except.ok y) :
  YutaRun.Residual.resolve l (YutaRun.Residual.bind σ (YutaRun.Residual.build a)) =
    YutaRun.Residual.resolve r (YutaRun.Residual.bind σ (YutaRun.Residual.build b))
~~~

公理依存　Classical.choice, Quot.sound, propext

## B22　FrameReview.liveDestination

research/FrameReview.lean

~~~lean
FrameReview.liveDestination {I J : ModuleBoundary.Interface} (f : ModuleBoundary.Component I J) (i : Fin I.n)
  (lin : YutaCore.modes I.ctx i = YutaCore.Mode.pass YutaCore.PassMode.linear) :
  ∃ j,
    YutaCore.modes J.ctx j = YutaCore.Mode.pass YutaCore.PassMode.linear ∧
      ((f.plan j).demand i).get 1 = 1 ∧
        ∀ (k : Fin J.n), k ≠ j → (YutaCore.modes J.ctx k).live = true → ((f.plan k).demand i).get 1 = 0
~~~

公理依存　Classical.choice, Quot.sound, propext

## B23　YutaRun.Binary.construct

YutaRun/Binary.lean

~~~lean
YutaRun.Binary.construct {g : List YutaRun.Value} {f x : YutaRun.Code} {v : YutaRun.Value} {side : Bool}
  (hf : YutaRun.Meaning.Runs g f (YutaRun.Binary.intro side)) (hx : YutaRun.Meaning.Runs g x v)
  (hv : YutaRun.Meaning.live v = true) :
  YutaRun.Meaning.Runs g (YutaRun.Binary.injectCode f x) (YutaRun.Binary.packet side v)
~~~

公理依存　Classical.choice, propext

## B23　YutaRun.Binary.select

YutaRun/Binary.lean

~~~lean
YutaRun.Binary.select {g : List YutaRun.Value} {f l r x : YutaRun.Code} {v y : YutaRun.Value} {side : Bool}
  {u w : YutaRun.Value} (hf : YutaRun.Meaning.Runs g f YutaRun.Binary.eliminate) (hl : YutaRun.Meaning.Runs g l u)
  (hr : YutaRun.Meaning.Runs g r w) (lu : YutaRun.Meaning.live u = true) (lw : YutaRun.Meaning.live w = true)
  (hx : YutaRun.Meaning.Runs g x (YutaRun.Binary.packet side v)) (lv : YutaRun.Meaning.live v = true)
  {body : YutaRun.Code} {cap : List YutaRun.Value}
  (chosen : (if side = true then w else u) = YutaRun.Value.closure true body cap)
  (result : YutaRun.Meaning.Runs (v :: cap) body y) : YutaRun.Meaning.Runs g (YutaRun.Binary.casesCode f l r x) y
~~~

公理依存　Classical.choice, propext

## Z1　Z1.direct

research/Z1.lean

~~~lean
Z1.direct : YutaCore.Accepted Z1.ctx (Z1.term 0 1) Z1.output (Z1.plan 0 1)
~~~

公理依存　Classical.choice, Quot.sound, propext

## Z1　Z1.flipped

research/Z1.lean

~~~lean
Z1.flipped : YutaCore.Accepted Z1.ctx (Z1.term 1 0) Z1.output (Z1.plan 1 0)
~~~

公理依存　Classical.choice, Quot.sound, propext

## Z1　Z1.demandEq

research/Z1.lean

~~~lean
Z1.demandEq : (Z1.plan 0 1).demand = (Z1.plan 1 0).demand
~~~

公理依存　Classical.choice, Quot.sound, propext

## Z1　Z1.views

research/Z1.lean

~~~lean
Z1.views : Z1.sameView (Z1.code 0 1) ∧ Z1.sameView (Z1.code 1 0)
~~~

公理依存　Classical.choice, propext

## Z1　Z1.audits

research/Z1.lean

~~~lean
Z1.audits :
  Obligation.Audit Z1.rights Z1.env (Z1.code 0 1) (Z1.x.pair Z1.y) (Z1.a.pair Z1.b) ∧
    Obligation.Audit Z1.rights Z1.env (Z1.code 1 0) (Z1.y.pair Z1.x) (Z1.b.pair Z1.a)
~~~

公理依存　Classical.choice, propext

## Z1　Z1.conserved

research/Z1.lean

~~~lean
Z1.conserved :
  List.Perm (Obligation.bag Z1.rights) (Obligation.bag (Z1.a.pair Z1.b)) ∧
    List.Perm (Obligation.bag Z1.rights) (Obligation.bag (Z1.b.pair Z1.a))
~~~

公理依存　Classical.choice, propext

## Z1　Z1.contrast

research/Z1.lean

~~~lean
Z1.contrast : Z1.KeepsOrder (Z1.plan 0 1) ∧ ¬Z1.KeepsOrder (Z1.plan 1 0)
~~~

公理依存　Classical.choice, Quot.sound, propext

## Z1　Z1.cannotRecover

research/Z1.lean

~~~lean
Z1.cannotRecover :
  ¬∃ classify,
      ∀ (p : YutaCore.Plan (1 + 1 + 1)) (t : YutaCore.Term (1 + 1 + 1)),
        YutaCore.Accepted Z1.ctx t Z1.output p → (classify p.demand ↔ Z1.KeepsOrder p)
~~~

公理依存　Classical.choice, Quot.sound, propext

## Z1　Z1.sixNeeded

research/Z1.lean

~~~lean
Z1.sixNeeded (u v : YutaCore.D) :
  (∀ (b : YutaCore.Mode), YutaCore.Fits b u ↔ YutaCore.Fits b v) ∧ (Z1.atMostOnce u ↔ Z1.atMostOnce v) ↔ u = v
~~~

公理依存　Classical.choice, Quot.sound, propext

## Z1　Z1.encoding

research/Z1.lean

~~~lean
Z1.encoding {A : Type} (encode : YutaCore.D → A) (fit : YutaCore.Mode → A → Prop) (one : A → Prop)
  (f : ∀ (b : YutaCore.Mode) (d : YutaCore.D), fit b (encode d) ↔ YutaCore.Fits b d)
  (r : ∀ (d : YutaCore.D), one (encode d) ↔ Z1.atMostOnce d) : Function.Injective encode
~~~

公理依存　Classical.choice, Quot.sound, propext

## Z1　Z1.actualPlans

research/Z1.lean

~~~lean
Z1.actualPlans :
  OriginCases.attempt OriginCases.L OriginCases.E OriginCases.U = Except.ok OriginCases.mixed ∧
    OriginCases.attempt OriginCases.L OriginCases.L OriginCases.U = Except.ok OriginCases.twice ∧
      YutaRun.emit OriginCases.mixed = some Z1.first ∧
        YutaRun.emit OriginCases.twice = some Z1.both ∧
          ∀ (b : YutaCore.Mode),
            YutaCore.Fits b (OriginCases.mixed.demand 0) ↔ YutaCore.Fits b (OriginCases.twice.demand 0)
~~~

公理依存　Classical.choice, Quot.sound, propext

## Z1　Z1.loadContrast

research/Z1.lean

~~~lean
Z1.loadContrast : UsageTrace.VM.Limit [Z1.x] Z1.first 0 1 ∧ ¬UsageTrace.VM.Limit [Z1.x] Z1.both 0 1
~~~

公理依存　Classical.choice, Quot.sound, propext

## B23　BinaryReview.packetChecked

docs/b23a.md

~~~lean
BinaryReview.packetChecked (a b r : Permission.View) (side : Bool) (s : Permission.Scope) (ha : a.on = true)
  (hb : b.on = true) :
  Permission.Checks (Permission.cons (if side = true then b else a) s)
    (YutaRun.Code.lam true (YutaRun.Code.lam true (YutaRun.Binary.selectBody side))) (BinaryReview.packetView a b r)
~~~

公理依存　Classical.choice, propext

## B23　BinaryReview.dispatchChecked

docs/b23a.md

~~~lean
BinaryReview.dispatchChecked (a b r : Permission.View) (s : Permission.Scope) :
  Permission.Checks
    (Permission.cons (BinaryReview.packetView a b r)
      (Permission.cons (BinaryReview.handler b r) (Permission.cons (BinaryReview.handler a r) s)))
    YutaRun.Binary.dispatch r
~~~

公理依存　Classical.choice, propext

## B23　BinaryReview.conserve

docs/b23a.md

~~~lean
BinaryReview.conserve {m : Nat} {s : Permission.Scope} {c : YutaRun.Code} {t : Permission.View} {g : List YutaRun.Value}
  {f : Obligation.Cargo m} (h : Permission.Checks s c t) (env : Permission.Frame s g f (Future.hits c)) :
  ∃ v w,
    Permission.Good t v w ∧
      List.Perm (Obligation.bag f) (Obligation.bag w) ∧ ∃ k, ∀ (j : Nat), j ≥ k → YutaRun.eval j g c = Except.ok v
~~~

公理依存　Classical.choice, Quot.sound, propext

