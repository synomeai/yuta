import Emission
import Yuta.Kernel.OneContext.Walk

/-! Interpret a target algebra in the kernel's source walk. Reuse checked
expressions under new binders by composing renamings. -/
open UK2 UK3 Param
open OneContext.WalkWith (Target)

-- Independent consumers share one derivation, including binder movement.
def OneContext.WalkWith.Target.product {C E : Sig → Ctx → Expr → Type}
    (L : Target C) (R : Target E) : Target (fun s g t => C s g t × E s g t) where
  variableCode i := (L.variableCode i,R.variableCode i)
  weaken a x := (L.weaken a x.1,R.weaken a x.2)
  erasedHead t h := (L.erasedHead t h,R.erasedHead t h)
  lambda ok x := (L.lambda ok x.1,R.lambda ok x.2)
  application ok h f x := (L.application ok h f.1 x.1,R.application ok h f.2 x.2)
  pair h x y := (L.pair h x.1 y.1,R.pair h x.2 y.2)
  decompose ok j x y := (L.decompose ok j x.1 y.1,R.decompose ok j x.2 y.2)
  node k i _ _ _ key tag xs := (L.node k i key tag (xs.map fun _ x => x.1),R.node k i key tag (xs.map fun _ x => x.2))
  dispatch k p m _ _ _ key bs x :=
    (L.dispatch k p m key (bs.map fun _ b => b.1) x.1,R.dispatch k p m key (bs.map fun _ b => b.2) x.2)

namespace Fused
open OneContext
open Yuta.Memory (TreeAt ArgsOf MethodsOf Program Aligned)
open YutaUsage (Mode)
open M1.Total (Each)
abbrev Renaming := Nat → Nat
def sub (r : Renaming) : UK3.Sub := fun i => .var (r i)
def next (r : Renaming) : Renaming
  | 0 => 0
  | i+1 => r i + 1

theorem under (r : Renaming) : up (sub r) = sub (next r) := by
  funext i
  cases i with
  | zero => rfl
  | succ i => simp only [up,sub,next,← runShift,runVar]

variable {C : Sig → Ctx → Expr → Type}
variable {alg : Algebra} {src : Target C} {D : Fams} {S : Scope} {s : Sig} {g h : Ctx} {t : Expr}

-- The proof quantifies over all target contexts. This lets one fragment
-- serve every occurrence of a local definition, including in closures.
structure Code (alg : Algebra) (s : Sig) (g : Ctx) (t : Expr) where
  gen : Renaming → alg.Term
  correct : ∀ {r h z}, Maps s (sub r) g h → TreeAt (flat s) h (run (sub r) t) z → alg.eval z = gen r

-- The executable part of both interpreters. The projection is applied
-- inside the existing fold, so there is no intermediate list of generators.
namespace Algebra
variable (A : Algebra) {G : Expr → Type}
abbrev Generator := Renaming → A.Term

@[specialize] def inputs (get : ∀ {t}, G t → A.Generator) (r : Renaming) :
    List Mode → {xs : List Expr} → Each G xs → A.Args
  | [],_,_ | _::_,_,.nil => A.nil
  | m::ms,_,.cons x xs =>
    let rest := inputs get r ms xs
    if m.live then A.cons (get x r) rest else rest

@[specialize] def methods (get : ∀ {t}, G t → A.Generator) (k : String) (r : Renaming) :
    List (Row × Nat) → Routes → {xs : List Expr} → Each G xs → A.Arms
  | (row,_)::rs,b::bs,_,.cons c cs =>
    A.branch (Generate.modes k row) b (get c r) (methods get k r rs bs cs)
  | _,_,_,_ => A.empty

@[inline] def construct (get : ∀ {t}, G t → A.Generator) (k : String) (i : Nat)
    (row : Row) {xs} (cs : Each G xs) : A.Generator :=
  let ms := Generate.modes k row
  fun r => A.node k i ms (A.inputs get r ms cs)
@[inline] def casesOf (get : ∀ {t}, G t → A.Generator) (k : String) (p : Routes)
    (rows : List Row) {bs} (cs : Each G bs) (v : A.Generator) : A.Generator :=
  fun r => A.dispatch k (v r) (A.methods get k r rows.zipIdx p cs)

-- Ordinary output and release templates use these same rules. Keep the
-- typed indices until the caller has chosen its elimination operations.
@[inline] def generators : Target (fun _ _ _ => A.Generator) where
  variableCode i r := A.var (r i)
  weaken _ x r := x (fun i => r (i+1))
  erasedHead _ _ _ := A.imm
  lambda := fun {_ _ k b a e} _ x r =>
    A.fn k b (fun _ => (run (sub r) a,run (sub (next r)) e)) (x (next r))
  application := fun {_ _ _ x _ b _ _} _ _ f v r =>
    A.call (f r) (A.inputs (G := fun _ => A.Generator) (fun z => z) r [b] (xs := [x]) (.cons v .nil))
  pair := fun {_ _ _ x y b c _ _} _ u v r =>
    A.pair b c (A.inputs (G := fun _ => A.Generator) (fun z => z) r [b,c]
      (xs := [x,y]) (.cons u (.cons v .nil)))
  decompose := fun {_ _ _ b c _ _ _ _} _ _ u v r => A.split b c (u r) (v (next (next r)))
  node := fun k i _ _ row _ _ xs => A.construct (G := fun _ => A.Generator) (fun z => z) k i row xs
  dispatch := fun k p _ _ _ f _ bs => A.casesOf (G := fun _ => A.Generator) (fun z => z) k p f.shape.rows bs
end Algebra

def variableCode (i : Nat) : Code alg s g (.var i) :=
  ⟨alg.generators.variableCode (s := s) (g := g) i,by
    intro r h z _ er
    rw [runVar,sub] at er
    cases er; rfl⟩

def Code.weaken (a : Binder) (x : Code alg s g t) : Code alg s (a::g) (lift 1 t) :=
  ⟨alg.generators.weaken (s := s) (g := g) (t := t) a x.gen,by
    intro r h z m er
    have eq (u : Expr) : run (sub r) (lift 1 u) = run (sub fun i => r (i+1)) u := by
      rw [← runShift,runRun]
      simp only [Function.comp_def,runVar,sub]; rfl
    rw [eq] at er
    apply x.correct _ er
    intro i b get
    have j := m (i+1) b (by simpa using get)
    rw [← eq, lift_add]
    exact j⟩

theorem push {r} (ok : Tidy s) (m : Maps s (sub r) g h) (a : Binder) :
    Maps s (sub (next r)) (a::g) (onBinder (sub r) a::h) := by
  rw [← under]; exact mapsNext ok m a

theorem alignMaps {r : UK3.Sub} {u} (ok : Tidy s)
    (m : Maps s r g h) (al : Aligned h u) : Maps s r g u :=
  fun i b e => al.move ok (m i b e)

def lambda {k b a e} (ok : Tidy s) (x : Code alg s (⟨b,a⟩::g) e) :
    Code alg s g (.lam k b a e) :=
  ⟨alg.generators.lambda (g := g) (k := k) (b := b) (a := a) (e := e) ok x.gen,by
    intro r h z m er
    rw [runLam,under] at er
    cases er with
    | lam q => rw [flatAct] at q; rw [Algebra.eval,x.correct (push ok m _) q]; rfl⟩

abbrev Codes (alg : Algebra) (s : Sig) (g : Ctx) := Each (Code alg s g)

theorem fields_ok {r} (m : Maps s (sub r) g h) {ms xs zs} (cs : Codes alg s g xs)
    (er : ArgsOf (flat s) h ms (xs.map (run (sub r))) zs) : alg.args zs = alg.inputs Code.gen r ms cs := by
  induction cs generalizing ms zs with
  | nil => cases er; rfl
  | cons x xs ih =>
    cases er with
    | skip off tail => simp only [Algebra.inputs,off,Bool.false_eq_true,↓reduceIte]; exact ih tail
    | keep on a tail => simp only [Algebra.args,Algebra.inputs,on,↓reduceIte,x.correct m a,ih tail]

-- The same head witnesses that drive Paid.piR and Paid.pairR
-- determine erasure and the operands available for independent execution.
def application {f x k b a e} (ok : Tidy s) (pj : Types s g f (.pi k b a e))
    (fn : Code alg s g f) (arg : Code alg s g x) :
    Code alg s g (.app f x) :=
  ⟨alg.generators.application (x := x) ok pj fn.gen arg.gen,by
    intro r h z m er
    rw [runApp] at er
    cases er with
    | app j' v p q =>
      rw [flatAct] at j'
      have both := (typeUnique (substitution ok pj m) j').trans v
      rw [runPi] at both
      obtain ⟨_,be,_⟩ := both.pi
      cases be
      rw [Algebra.eval,fn.correct m p]
      rw [fields_ok m (.cons arg .nil) q]
      rfl⟩

def pair {a x y b c A B} (orig : Join a (.sigma b c A B))
    (u : Code alg s g x) (v : Code alg s g y) :
    Code alg s g (.pack a x y) :=
  ⟨alg.generators.pair (s := s) (g := g) (x := x) (y := y) orig u.gen v.gen,by
    intro r h z m er
    rw [runPack] at er
    cases er with
    | pack j q =>
      rw [flatAct] at j
      have both := (orig.runBoth (sub r)).symm.trans j
      rw [runSigma] at both
      obtain ⟨e1,e2,_⟩ := both.sigma
      cases e1
      cases e2
      rw [Algebra.eval,fields_ok m (.cons u (.cons v .nil)) q]
      rfl⟩

def decompose {x b c a e motive body} (ok : Tidy s)
    (j : Types s g x (.sigma b c a e)) (u : Code alg s g x)
    (v : Code alg s (⟨c,e⟩::⟨b,a⟩::g) body) : Code alg s g (.split x motive body) :=
  ⟨alg.generators.decompose (motive := motive) (body := body) ok j u.gen v.gen,by
    intro r h z m er
    rw [runSplit,under,under] at er
    cases er with
    | split j' meet p q =>
      rw [flatAct] at j'
      have both := (typeUnique (substitution ok j m) j').trans meet
      rw [runSigma,under] at both
      obtain ⟨rfl,rfl,l,r0⟩ := both.sigma
      have al : Aligned h h := fun _ _ k => ⟨_,k,.refl _⟩
      rw [Algebra.eval,u.correct m p,v.correct (alignMaps ok (push ok (push ok m _) _) ((al.push l).push r0)) q]; rfl⟩

def node (k : String) (i : Nat) {xs f row} (found : s.find k = some f)
    (picked : f.shape.rows[i]? = some row) (cs : Codes alg s g xs) : Code alg s g (.intro k i xs) :=
  ⟨alg.construct Code.gen k i row cs,by
    intro r h z m er
    rw [runIntro] at er
    cases er with
    | intro key tag a =>
      change s.find k = _ at key
      cases found.symm.trans key
      cases picked.symm.trans tag
      rw [Algebra.eval,fields_ok m cs a]; rfl⟩

theorem branches_ok {r} (m : Maps s (sub r) g h) {k rs p xs zs} (cs : Codes alg s g xs)
    (er : MethodsOf (flat s) h k (List.zip rs (List.zip p (xs.map (run (sub r))))) zs) :
    alg.arms zs = alg.methods Code.gen k r rs p cs := by
  induction cs generalizing rs p zs with
  | nil => cases rs <;> cases p <;> cases er <;> rfl
  | cons c cs ih =>
    cases rs with
    | nil => cases er; rfl
    | cons row rs =>
      cases p with
      | nil => cases er; rfl
      | cons b bs =>
        cases row
        cases er with
        | cons a tail => rw [Algebra.arms,c.correct m a,ih tail]; rfl

def dispatch (k : String) (p : Routes) (motive : Expr) {bs x f} (found : s.find k = some f)
    (cs : Codes alg s g bs) (v : Code alg s g x) : Code alg s g (.elim k p motive bs x) :=
  ⟨alg.casesOf Code.gen k p f.shape.rows cs v.gen,by
    intro r h z m er
    rw [runElim] at er
    cases er with
    | elim key _ _ a b =>
      change s.find k = _ at key
      cases found.symm.trans key
      rw [Algebra.eval,v.correct m a,branches_ok m cs b]; rfl⟩

def erasedHead (t : Expr) (head : WalkWith.erased t) : Code alg s g t :=
  ⟨alg.generators.erasedHead (s := s) (g := g) t head,by
    intro r h z _ er
    cases t <;> try contradiction
    all_goals simp only [runUniv,runPi,runSigma,runFam] at er; cases er; rfl⟩

-- Only the runtime interpretation discards type heads and non-live fields.
def runtime (alg : Algebra) : Target (Code alg) where
  variableCode := variableCode
  weaken := Code.weaken
  erasedHead := erasedHead
  lambda := lambda
  application := application
  pair := pair
  decompose := decompose
  node := Fused.node
  dispatch := dispatch

-- Fusing the projection with each variable-length rule avoids a second
-- traversal. Mapping the projections explicitly is only a specification.
namespace Algebra
variable (A : Algebra) {G : Expr → Type} (get : ∀ {t}, G t → A.Generator)

theorem inputs_map {xs} (cs : Each G xs) (r : Renaming) (ms : List Mode) :
    A.inputs get r ms cs =
      A.inputs (G := fun _ => A.Generator) (fun z => z) r ms (cs.map fun _ c => get c) := by
  induction cs generalizing ms with
  | nil => cases ms <;> rfl
  | cons x xs ih =>
    cases ms with
    | nil => rfl
    | cons m ms => simp only [inputs,Each.map,ih]

theorem methods_map {xs} (cs : Each G xs) (k : String) (r : Renaming)
    (rs : List (Row × Nat)) (p : Routes) :
    A.methods get k r rs p cs =
      A.methods (G := fun _ => A.Generator) (fun z => z) k r rs p (cs.map fun _ c => get c) := by
  induction cs generalizing rs p with
  | nil => cases rs <;> cases p <;> rfl
  | cons x xs ih =>
    cases rs <;> cases p <;> first | rfl | simp only [methods,Each.map,ih]
end Algebra

theorem node_gen {k i xs f row} (key : s.find k = some f) (tag : f.shape.rows[i]? = some row)
    (cs : Codes alg s g xs) :
    ((runtime alg).node k i key tag cs).gen =
      alg.generators.node (g := g) k i key tag (cs.map fun _ c => c.gen) := by
  funext r
  exact congrArg (alg.node k i (Generate.modes k row))
    (alg.inputs_map Code.gen cs r (Generate.modes k row))

theorem dispatch_gen {k p m bs x f} (key : s.find k = some f)
    (cs : Codes alg s g bs) (v : Code alg s g x) :
    ((runtime alg).dispatch k p m key cs v).gen =
      alg.generators.dispatch (g := g) (x := x) k p m key (cs.map fun _ c => c.gen) v.gen := by
  funext r
  exact congrArg (alg.dispatch k (v.gen r))
    (alg.methods_map Code.gen cs k r f.shape.rows.zipIdx p)

-- Prepare one code environment per module. A valid definition can always
-- be visited, even if its own use is erased by its enclosing declaration.
structure Context (src : Target C) (D : Fams) (S : Scope) where
  known : Known D S
  env : WalkWith.Bindings C D.sig S

def extend (tab : Tabled D) (ctx : Context src D S) (b : Mode)
    (x : Expr) (fine : OneContext.Fine D S x) : Context src D (S.put b (S.at_ x)) :=
  match WalkWith.walkBoth tab.table.2.ready ctx.known x with
  | .no bad => (bad fine).elim
  | .yes info =>
    ⟨info.eq ▸ ctx.known.put (m := b) info.typed info.formed,WalkWith.Bindings.put ctx.env b (info.resume (.emit src ctx.env))⟩

theorem uncons {i : OneContext.Item} {is} (built : Built D (i::is)) :
    Built D is ∧ ItemOK D (scope is) i := by
  cases built with | cons h j => exact ⟨h,j⟩

def prepare (tab : Tabled D) : (is : List OneContext.Item) → Built D is → Whole is → Context src D (scope is)
  | [],_,_ => ⟨.empty,fun i => src.variableCode i⟩
  | i::is,built,whole =>
    let ctx := prepare tab is (uncons built).1 (fun j a => whole j (List.mem_cons_of_mem _ a))
    match e : i.body with
    | none => False.elim (by have := whole i (List.mem_cons_self ..); simp [e] at this)
    | some x => by
      rw [scope,Scope.add,e]
      exact extend tab ctx i.mode x (by
        obtain ⟨j,_,u,a,_⟩ := (uncons built).2.body x e
        exact ⟨⟨_,j⟩,_,u,a⟩)

-- Usage is indexed by the names as written, before expansion. The type
-- is inferred, not copied from the expected type.
structure Emitted (alg : Algebra) where
  inferred : Expr
  usage : Sparse
  payload : alg.Result
  out : Expr
  strong : SN out

def Emitted.compute (o : Emitted alg) (n : Nat) := UK2.computeAt n o.out
def Emitted.normalize (o : Emitted alg) (_ : Unit) := M1.Total.nf o.out o.strong
def Emitted.order (o : Emitted alg) (_ : Unit) := M1.Direct.body (.eval [] o.out)

theorem nf_eq_of_eq {x y : Expr} (e : x = y) (sx : SN x) (sy : SN y) :
    M1.Total.nf x sx = M1.Total.nf y sy := by subst y; rfl

def Request (D : Fams) (S : Scope) (t a : Expr) :=
  TypeOf D.sig S.ctx (S.at_ a) ∧ (∃ u, Admit D S false a u) ∧ ∃ u, TermOK D S t a u

structure Certified (alg : Algebra) (D : Fams) (S : Scope) (t a : Expr) (o : Emitted alg) : Prop where
  typeOK : TypeOf D.sig S.ctx (S.at_ a)
  shown : ∃ u, Admit D S false a u
  checked : TermOK D S t a o.usage.den
  inferred : Types D.sig S.ctx (S.at_ t) o.inferred
  agrees : Join o.inferred (S.at_ a)
  source : o.out = S.at_ t
  code : ∀ {z}, TreeAt (flat D.sig) S.ctx (S.at_ t) z → alg.finish (alg.eval z) = o.payload

namespace Certified
variable {a : Expr} {o : Emitted alg} (c : Certified alg D S t a o)
include c

theorem bounds (n : Nat) : o.compute n = UK2.computeAt n (S.at_ t) :=
  congrArg (UK2.computeAt n) c.source

theorem normal (sn : SN (S.at_ t)) : o.normalize () = M1.Total.nf (S.at_ t) sn :=
  nf_eq_of_eq c.source _ _

theorem schedule : o.order () = M1.Direct.body (.eval [] (S.at_ t)) :=
  by rw [Emitted.order,c.source]
end Certified

-- Keep the fragment available to proofs even if finish discards its reads.
theorem Code.atId (c : Code alg s g t) {z} (er : TreeAt (flat s) g t z) :
    alg.eval z = c.gen id := by
  have m : Maps s (sub id) g g := by
    intro i b e
    change Types s g (.var i) (run Expr.var _)
    rw [idRun,id_eq]; exact .var e
  exact c.correct m (by change TreeAt _ _ (run Expr.var _) _; rwa [idRun,id_eq])

theorem emit_ok (c : Code alg s g t) {z} (er : TreeAt (flat s) g t z) :
    alg.finish (alg.eval z) = alg.finish (c.gen id) :=
  congrArg alg.finish (c.atId er)

-- The generic checker returns the existing proofs with a chosen interpretation.
structure SourceResult (src : Target C) (D : Fams) (S : Scope) (t a : Expr) where
  inferred : Expr
  usage : Sparse
  term : C D.sig S.ctx (S.at_ t)
  out : Expr
  eq : out = S.at_ t
  typeOK : TypeOf D.sig S.ctx (S.at_ a)
  shown : ∃ u, Admit D S false a u
  checked : TermOK D S t a usage.den
  typed : Types D.sig S.ctx (S.at_ t) inferred
  agrees : Join inferred (S.at_ a)
  strong : SN (S.at_ t)

inductive Decision (src : Target C) (D : Fams) (S : Scope) (t a : Expr) where
  | no (bad : ¬ Request D S t a)
  | yes (result : SourceResult src D S t a)

-- Refine the executable witness of Admit. Its denotation includes the
-- actual payload. Compute it only on the budget-accepted branch.
@[inline] def purchase {α : Type} (g : Good D S t) (make : Unit → α) :
    Via (fun z : Sparse × α => (z.1.den,z.2))
      (fun z => Admit D S true t z.1 ∧ Budget S.frame z.1 ∧ z.2 = make ()) :=
  ⟨(g.use true).run.bind fun u =>
    if @decide _ (budgetR S.frame u.den) then some (u,make ()) else none, by
    rintro ⟨u,x⟩
    simp only [← (g.use true).iff_run]
    cases (g.use true).run with
    | none => simp
    | some cost =>
      cases budgetR S.frame cost.den with
      | isTrue yes => simp [yes]; grind
      | isFalse no => simp; grind⟩

def realize (v : WalkWith.Visit D S t) (env : WalkWith.Bindings C D.sig S) :=
  purchase v.good fun _ => v.resume (.emit src env)

theorem realize_some (v : WalkWith.Visit D S t) (env : WalkWith.Bindings C D.sig S)
    (u : Sparse) (x : C D.sig S.ctx (S.at_ t)) :
    (realize (src := src) v env).run = some (u,x) ↔
      (v.resume (.use true)).run = some u ∧ Budget S.frame u.den ∧ x = v.resume (.emit src env) := by
  dsimp only [realize,purchase,WalkWith.Visit.good]
  cases (v.resume (.use true)).run with
  | none => simp
  | some cost =>
    cases budgetR S.frame cost.den with
    | isTrue yes => simp; grind
    | isFalse no => simp; grind

-- Erasing the emitted result leaves exactly the same sparse bill for
-- every backend and environment. Neither success nor cost depends on them.
theorem realize_usage (v : WalkWith.Visit D S t) (env : WalkWith.Bindings C D.sig S) :
    (realize (src := src) v env).run.map Prod.fst =
      (v.good.use true).run.filter (fun u => @decide _ (budgetR S.frame u.den)) := by
  dsimp only [realize,purchase,WalkWith.Visit.good]
  cases (v.resume (.use true)).run with
  | none => rfl
  | some u => simp only [Option.bind_some,Option.filter]; split <;> simp_all

-- The body and the expected type are checked by the same rules for any
-- witness of this exact usage, budget and payload specification.
abbrev Purchase (D : Fams) (S : Scope) (t : Expr) (α : Type) :=
  (g : Good D S t) → (make : Unit → α) →
    Via (fun z : Sparse × α => (z.1.den,z.2))
      (fun z => Admit D S true t z.1 ∧ Budget S.frame z.1 ∧ z.2 = make ())

-- Delay checking the body until the expected type passes. Both projections
-- use the same conversion, usage and budget decisions.
@[inline] def checkWith {emit : Bool} (tab : Tabled D) (n : Known D S) (t a : Expr)
    (body : Unit → WalkWith.Checked emit D S t)
    (output : WalkWith.View emit D S t → C D.sig S.ctx (S.at_ t))
    (buy : Purchase D S t (C D.sig S.ctx (S.at_ t)) := purchase) : Decision src D S t a :=
  let ok := tab.table.2.ready
  match (sharedWalk ok n a).sorted ok n.formed with
  | .no bad => .no fun h => bad ⟨h.1,⟨_,h.1.choose_spec⟩,_,h.2.1⟩
  | .yes A _ l j =>
    match Via.existsR (A.use false) with
    | .isFalse bad => .no fun h => bad h.2.1
    | .isTrue sh =>
      match body () with
      | .no bad => .no fun h => by
        obtain ⟨_,u⟩ := h.2.2
        exact bad ⟨⟨_,u.typed⟩,_,_,u.admit⟩
      | .yes info =>
        match against ok n.formed (a := A.out) ⟨l,j⟩ info.good.ans with
        | .isFalse bad => .no fun h => bad (info.good.eq ▸ A.eq ▸ h.2.2.choose_spec.typed)
        | .isTrue typed =>
          let bill := buy info.good fun _ => output info
          match hit : bill.run with
          | none => .no fun h => by
            obtain ⟨u,k⟩ := h.2.2
            have paid := (bill.iff_run (u,output info)).mpr ⟨k.admit,k.budget,rfl⟩
            rw [hit] at paid; cases paid
          | some (cost,term) =>
            have paid := (bill.iff_run (cost.den,term)).mp (by rw [hit]; rfl)
            have typedOut : Types D.sig S.ctx (S.at_ t) info.good.ty := info.good.eq ▸ info.good.typed
            have sn := ok.strong n.formed typedOut
            have jt : Types D.sig S.ctx (S.at_ t) (S.at_ a) := info.good.eq ▸ A.eq ▸ typed
            .yes ⟨info.good.ty,cost,term,info.good.out,info.good.eq,⟨l,A.eq ▸ j⟩,sh,⟨jt,paid.1,paid.2.1⟩,
              typedOut,typeUnique typedOut jt,sn⟩

def check (tab : Tabled D) (n : Known D S) (env : WalkWith.Bindings C D.sig S) (t a : Expr) : Decision src D S t a :=
  checkWith tab n t a (fun _ => WalkWith.walkBoth tab.table.2.ready n t)
    (fun v => v.resume (.emit src env))

def SourceResult.emit {D S t b} (r : SourceResult (runtime alg) D S t b) :=
  alg.finish ((r.term : Code alg D.sig S.ctx (S.at_ t)).gen id)

theorem SourceResult.strongOut {a} (r : SourceResult src D S t a) : SN r.out := by
  rw [r.eq]; exact r.strong

def bundle {a : Expr} (r : SourceResult (runtime alg) D S t a) : Emitted alg :=
  ⟨r.inferred,r.usage,r.emit,r.out,r.strongOut⟩

theorem bundle_ok {a : Expr} (r : SourceResult (runtime alg) D S t a) :
    Certified alg D S t a (bundle r) :=
  ⟨r.typeOK,r.shown,r.checked,r.typed,r.agrees,r.eq,fun er => emit_ok (alg := alg) r.term er⟩

variable {d : Surface.Kernel} {x a : Expr} {o : Output}

abbrev ValidFor (alg : Algebra) (d : Surface.Kernel) (x a : Expr) (o : Emitted alg) :=
  Certified alg d.fams (scope d.module.items) (d.entry x) (d.entry a) o

theorem accepts_iff (d : Surface.Kernel) (x a : Expr) :
    d.accepts x a = true ↔ (fixedAt 0 x && fixedAt 0 a) = true ∧
      Request d.fams (scope d.module.items) (d.entry x) (d.entry a) := by
  unfold Surface.Kernel.accepts
  rw [Bool.and_eq_true,← d.module.eq]
  split
  · rename_i yes _
    exact and_congr_right fun _ => iff_of_true rfl yes
  · rename_i no _
    exact and_congr_right fun _ => iff_of_false (by decide) no

abbrev EntryResult (src : Target C) (d : Surface.Kernel) (x a : Expr) :=
  SourceResult src d.fams (scope d.module.items) (d.entry x) (d.entry a)

structure SourceCache (src : Target C) (d : Surface.Kernel) where
  whole : Whole d.module.items
  env : WalkWith.Bindings C d.fams.sig (scope d.module.items)

def prepareSource (src : Target C) (d : Surface.Kernel) (w : Whole d.module.items) :
    SourceCache src d :=
  ⟨w,(prepare (src := src) d.log.tabled d.module.items d.module.built w).env⟩

def sourceWith (d : Surface.Kernel) (cache : SourceCache src d) (x a : Expr) :
    Option (EntryResult src d x a) :=
  if fixedAt 0 x && fixedAt 0 a then
    match check (src := src) d.log.tabled (d.module.eq ▸ d.module.known) cache.env (d.entry x) (d.entry a) with
    | .no _ => none
    | .yes result => some result
  else none

def compileSource (src : Target C) (d : Surface.Kernel) (x a : Expr) :
    Option (EntryResult src d x a) :=
  if h : d.module.items.all (·.body.isSome) then
    sourceWith d (prepareSource src d (List.all_eq_true.mp h)) x a
  else none

theorem sourceWith_ok (cache : SourceCache src d) (x a : Expr) :
    (sourceWith d cache x a).isSome = true ↔ d.accepts x a = true := by
  unfold sourceWith
  rw [accepts_iff]
  split
  · rename_i fixed
    cases check (src := src) d.log.tabled (d.module.eq ▸ d.module.known) cache.env (d.entry x) (d.entry a) with
    | no bad => simp [bad]
    | yes r => exact iff_of_true rfl ⟨fixed,r.typeOK,r.shown,_,r.checked⟩
  · rename_i bad; simp [bad]

theorem source_ok (src : Target C) (d : Surface.Kernel) (x a : Expr) :
    (compileSource src d x a).isSome = true ↔ Whole d.module.items ∧ d.accepts x a = true := by
  unfold compileSource
  split
  · rename_i h
    exact (sourceWith_ok _ _ _).trans (and_iff_right (List.all_eq_true.mp h)).symm
  · rename_i h
    exact ⟨nofun,fun p => (h (List.all_eq_true.mpr p.1)).elim⟩

-- Both projections come from one particular successful visit, even for
-- open terms, arbitrary substitutions and a product of consumers.
theorem check_realized {tab : Tabled D} {n : Known D S} {env : WalkWith.Bindings C D.sig S}
    {r : SourceResult src D S t a} (h : check (src := src) tab n env t a = .yes r) :
    ∃ g, WalkWith.walkBoth tab.table.2.ready n t = .yes g ∧
      g.out = r.out ∧ g.ty = r.inferred ∧ (g.resume (.use true)).run = some r.usage ∧
      r.term = g.resume (.emit src env) := by
  unfold check checkWith at h
  dsimp only at h
  iterate 3 (split at h <;> try contradiction)
  rename_i g eq
  iterate 2 (split at h <;> try contradiction)
  rename_i cost term hit
  cases h
  have p := (realize_some (src := src) g env cost term).mp hit
  exact ⟨g,eq,rfl,rfl,p.1,p.2.2⟩

theorem check_original {tab : Tabled D} {n : Known D S} {env : WalkWith.Bindings C D.sig S}
    {r : SourceResult src D S t a} (h : check (src := src) tab n env t a = .yes r) :
    ∃ g, walk tab.table.2.ready n t = .yes g ∧ g.out = r.out ∧ g.ty = r.inferred ∧
      (g.use true).run = some r.usage := by
  obtain ⟨g,eq,out,ty,bill,_⟩ := check_realized h
  exact ⟨g.good,by rw [← WalkWith.forgetWalk,eq]; rfl,out,ty,bill⟩

theorem source_original {cache : SourceCache src d} {r : EntryResult src d t a}
    (h : sourceWith d cache t a = some r) :
    let n : Known d.fams (scope d.module.items) := d.module.eq ▸ d.module.known
    ∃ g, walk d.log.tabled.table.2.ready n (d.entry t) = .yes g ∧ g.out = r.out ∧
      g.ty = r.inferred ∧ (g.use true).run = some r.usage := by
  unfold sourceWith at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  rename_i eq
  cases h
  exact check_original eq
-- Even caches with unrelated target types agree on the exact sparse bill
-- and the inferred syntax, including cases where type conversion could identify different expressions.
theorem sameCheck {E : Sig → Ctx → Expr → Type} {dst : Target E}
    (l : SourceCache src d) (r : SourceCache dst d) (t a : Expr) :
    (sourceWith d l t a).map (fun x => (x.out,x.inferred,x.usage)) =
    (sourceWith d r t a).map (fun x => (x.out,x.inferred,x.usage)) := by
  have ok := (sourceWith_ok l t a).trans (sourceWith_ok r t a).symm
  cases hl : sourceWith d l t a <;> cases hr : sourceWith d r t a <;> rw [hl,hr] at ok
  · rfl
  · exact (Bool.false_ne_true (ok.mpr rfl)).elim
  · exact (Bool.false_ne_true (ok.mp rfl)).elim
  · obtain ⟨g,hg,x,y,z⟩ := source_original hl
    obtain ⟨f,hf,u,v,w⟩ := source_original hr
    rw [hg] at hf
    cases hf
    rw [Option.map_some,Option.map_some,← x,← y,← u,← v,Option.some.inj (z.symm.trans w)]
#print axioms node_gen
#print axioms dispatch_gen
#print axioms WalkWith.Visit.reconstruct
#print axioms realize_usage
#print axioms realize_some
#print axioms check_realized
#print axioms check_original
#print axioms sameCheck

-- Standalone runtime projection. The erased tree is a specification only.
def compileRuntime (alg : Algebra) (d : Surface.Kernel) (x a : Expr) : Option alg.Result :=
  (compileSource (runtime alg) d x a).map (fun r => SourceResult.emit (alg := alg) r)

theorem runtime_eq (alg : Algebra) (d : Surface.Kernel) (x a : Expr) :
    compileRuntime alg d x a =
      (Generate.generate d x a).map (fun z => alg.finish (alg.eval z)) := by
  unfold compileRuntime
  have ok := (source_ok (runtime alg) d x a).trans (Generate.accepted d x a).symm
  cases src : compileSource (runtime alg) d x a <;>
    cases gen : Generate.generate d x a <;> rw [src,gen] at ok
  · rfl
  · exact (Bool.false_ne_true (ok.mpr rfl)).elim
  · exact (Bool.false_ne_true (ok.mp rfl)).elim
  · rename_i out z
    obtain ⟨whole,_,_,_,p⟩ := Generate.generates.mp gen
    exact congrArg some (emit_ok (alg := alg) out.term (z := z)
      (by rw [wholeCtx whole]; exact p.tree)).symm

#print axioms runtime_eq

abbrev ModuleCache (alg : Algebra) := SourceCache (runtime alg)
abbrev prepareFor (alg : Algebra) := prepareSource (runtime alg)

def emitWith (d : Surface.Kernel) (cache : ModuleCache alg d) (x a : Expr) : Option (Emitted alg) :=
  (sourceWith d cache x a).map bundle

def compileFor (alg : Algebra) (d : Surface.Kernel) (x a : Expr) : Option (Emitted alg) :=
  (compileSource (runtime alg) d x a).map bundle

theorem runtime_projection (alg : Algebra) (d : Surface.Kernel) (x a : Expr) :
    (compileFor alg d x a).map Emitted.payload = compileRuntime alg d x a := by
  rw [compileFor,compileRuntime,Option.map_map]; rfl

#print axioms runtime_projection

theorem with_spec (cache : ModuleCache alg d) (x a : Expr) :
    match emitWith d cache x a with
    | none => d.accepts x a ≠ true
    | some out => d.accepts x a = true ∧ ValidFor alg d x a out := by
  have ok := sourceWith_ok cache x a
  unfold emitWith
  cases e : sourceWith d cache x a <;> rw [e] at ok
  · exact fun h => Bool.false_ne_true (ok.mpr h)
  · exact ⟨ok.mp rfl,bundle_ok _⟩

theorem specFor (alg : Algebra) (d : Surface.Kernel) (x a : Expr) :
    match compileFor alg d x a with
    | none => ¬ (Whole d.module.items ∧ d.accepts x a = true)
    | some out => Whole d.module.items ∧ d.accepts x a = true ∧ ValidFor alg d x a out := by
  have ok := source_ok (runtime alg) d x a
  unfold compileFor
  cases e : compileSource (runtime alg) d x a <;> rw [e] at ok
  · exact fun h => Bool.false_ne_true (ok.mpr h)
  · exact ⟨(ok.mp rfl).1,(ok.mp rfl).2,bundle_ok _⟩

theorem certifiedFor {o : Emitted alg} (hit : compileFor alg d x a = some o) :
    Whole d.module.items ∧ d.accepts x a = true ∧ ValidFor alg d x a o := by
  have h := specFor alg d x a
  rw [hit] at h
  exact h

-- Project an already checked entry. The source bill is indexed by names,
-- while the existential bill belongs to the expanded, closed term.
theorem ValidFor.paid {out : Emitted alg} (c : ValidFor alg d x a out)
    (whole : Whole d.module.items) :
    ∃ u z, Spends (flat d.fams.sig) [] (Generate.Entry d x) u ∧
      Yuta.Memory.Paid (flat d.fams.sig) [] (Generate.Entry d x) z u ∧
      alg.finish (alg.eval z) = out.payload := by
  obtain ⟨_,_,u,sp,_⟩ := d.module.built.safe d.log.tabled.table.2 c.checked .refl
  rw [wholeCtx whole] at sp
  obtain ⟨z,p⟩ := Yuta.Memory.erasePaid (by simp [flat,d.log.tabled.table.2.closed]) sp
  exact ⟨u,z,sp,p,c.code (by rw [wholeCtx whole]; exact p.tree)⟩

theorem acceptedFor (alg : Algebra) (d : Surface.Kernel) (x a : Expr) :
    (compileFor alg d x a).isSome = true ↔ Whole d.module.items ∧ d.accepts x a = true := by
  rw [compileFor,Option.isSome_map]
  exact source_ok _ _ _ _

theorem sourceUsage (c : EntryResult src d x a) {u}
    (other : Admit d.fams (scope d.module.items) true (d.entry x) u) :
    c.usage.den = u := by
  have n : Known d.fams (scope d.module.items) := d.module.eq ▸ d.module.known
  cases sharedWalk d.log.tabled.table.2.ready n (d.entry x) with
  | no bad => exact (bad ⟨⟨_,c.typed⟩,_,_,other⟩).elim
  | yes g =>
    have bill := (g.use true).iff_run
    exact Option.some.inj (((bill _).mpr c.checked.admit).symm.trans ((bill _).mpr other))

-- No backend is allowed to change acceptance or the source usage bill.
theorem targetUsage {o : Emitted alg} (hit : compileFor alg d x a = some o) {u}
    (other : Admit d.fams (scope d.module.items) true (d.entry x) u) :
    o.usage.den = u := by
  obtain ⟨r,_,rfl⟩ := Option.map_eq_some_iff.mp hit
  exact sourceUsage r other

-- Keep the ordinary direct compiler API.
abbrev Output := Emitted Algebra.machine
abbrev Emitted.program (o : Output) : Program := o.payload
abbrev Output.program := Emitted.program
abbrev Cache := ModuleCache Algebra.machine
abbrev Valid := ValidFor Algebra.machine
abbrev init := prepareFor Algebra.machine
abbrev compileWith (d : Surface.Kernel) (c : Cache d) (x a : Expr) : Option Output := emitWith d c x a
abbrev compile (d : Surface.Kernel) (x a : Expr) : Option Output := compileFor Algebra.machine d x a

theorem certified (hit : compile d x a = some o) :
    Whole d.module.items ∧ d.accepts x a = true ∧ Valid d x a o :=
  certifiedFor hit

theorem paidProgram (hit : compile d x a = some o) :
    ∃ u z, Spends (flat d.fams.sig) [] (Generate.Entry d x) u ∧
      Yuta.Memory.Paid (flat d.fams.sig) [] (Generate.Entry d x) z u ∧
      z.lower.program = o.program := by
  obtain ⟨whole,_,c⟩ := certified hit
  obtain ⟨u,z,sp,p,eq⟩ := ValidFor.paid c whole
  rw [Algebra.lower] at eq
  exact ⟨u,z,sp,p,eq⟩

-- Compare to the kernel's original walk inside a theorem only.
-- Every admitted bill agrees pointwise, regardless of sparse encoding.
theorem usage_unique (hit : compile d x a = some o) {u}
    (other : Admit d.fams (scope d.module.items) true (d.entry x) u) :
    o.usage.den = u :=
  targetUsage hit other

#print axioms ValidFor.paid
#print axioms paidProgram
#print axioms usage_unique
#print axioms certified
end Fused
