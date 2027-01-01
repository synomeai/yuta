import Yuta.Ownership_JointClosure

/-! Exact support for constructing functions. Equality means equality of
the emitted Fn on all frames, including its Layer, not just final results. -/
namespace AutoRegion.MinimalSlots
open Yuta.Term Yuta.Metatheory Yuta.Admission Surface.Machine Emission.Closure AutoRegion.Joint.Closure
variable {K : Type}

abbrev Input := List Bool × Ren
def key (i : Nat) (x : Input) : Option Nat :=
  if x.1[i]? == some true then some (x.2.to i) else none
def direct : Option Nat → Fn
  | none => ops.empty
  | some j => ops.var j
variable (d : Yuta.Typing.Sig) (s : Scope)
def gen (i : Nat) (x : Input) : Fn :=
  (Direct.slot d s i).build x.1 x.2 (k := .closure) ops

theorem buildKey (i : Nat) (x : Input) : gen d s i x = direct (key i x) := by
  unfold gen key Direct.slot
  dsimp only
  split <;> rfl

def probe (n : Nat) := List.ofFn (fun i : Fin n => some i.val)
theorem observe (k : Option Nat) (n : Nat) (h : k.getD 0 < n) :
    (direct k).apply (probe n) = .ret k := by
  cases k with
  | none => rfl
  | some i =>
    change i < n at h
    change Layer.ret (F := Fn) ((probe n)[i]?.getD none) = _
    simp [probe,h]

theorem inject (x y : Option Nat) : direct x = direct y ↔ x = y := by
  refine ⟨fun e => ?_, congrArg direct⟩
  let n := x.getD 0 + y.getD 0 + 1
  have h := congrArg (fun f : Fn => f.apply (probe n)) e
  rw [observe _ n (by unfold n; omega),observe _ n (by unfold n; omega)] at h
  exact Layer.ret.inj h

theorem least (i : Nat) (x y : Input) :
    gen d s i x = gen d s i y ↔ key i x = key i y := by
  rw [buildKey,buildKey,inject]

theorem different :
    let a := gen d s 0 ([true],.same)
    let b := gen d s 0 ([false],.same)
    let c := gen d s 0 ([true],.fresh)
    a ≠ b ∧ a ≠ c := by
  dsimp only
  simp only [ne_eq,least]
  decide

variable {d : Yuta.Typing.Sig} {s : Scope} {t : Expr}
def code (o : Direct.Output d s t) (x : Input) := (o.code x.1).rename x.2

theorem allTargets (o : Direct.Output d s t) (x y : Input) :
    (∀ (k : Emission.Target) (a : Emission.Ops k.Out),
      o.build x.1 x.2 (k := k) a = o.build y.1 y.2 (k := k) a) ↔
    code o x = code o y := by
  unfold code
  constructor
  · intro h
    have e := h .instructions Emission.instructions
    rw [o.correct,o.correct,Emission.model_instructions,Emission.model_instructions] at e
    exact e
  · intro h k a
    rw [o.correct,o.correct,h]

def gaps [DecidableEq K] (keep : Input → K) (out : Input → List (Option Nat)) (xs : List Input) :=
  (xs.flatMap fun x => xs.map fun y => (x,y)).filter fun p =>
    decide (keep p.1 = keep p.2 ∧ out p.1 ≠ out p.2)

theorem gaps_iff [DecidableEq K] (keep : Input → K) (out : Input → List (Option Nat))
    (xs : List Input) (x y : Input) :
    (x,y) ∈ gaps keep out xs ↔ x ∈ xs ∧ y ∈ xs ∧ keep x = keep y ∧ out x ≠ out y := by
  simp [gaps,List.mem_flatMap,List.mem_map,Ne,and_assoc]
  <;> grind


abbrev Layout := Nat → Option Nat
def liftL (f : Layout) : Layout
  | 0 => some 0
  | i+1 => (f i).map Nat.succ

def dropLocal (xs : List Nat) := xs.filterMap fun
  | 0 => none
  | i+1 => some i

def support : Code → List Nat
  | .absent => []
  | .slot i => [i]
  | .fn b => dropLocal (support b)
  | .call f x | .pair _ _ f x => support f ++ support x
  | .split x b => support x ++ dropLocal (dropLocal (support b))
  | .node _ _ xs => (xs.map support).flatten
  | .elim _ bs x => (bs.map support).flatten ++ support x

def Agree {α : Type} (xs : List Nat) (f g : Nat → α) := ∀ i ∈ xs, f i = g i

@[simp] theorem append {α : Type} (f g : Nat → α) (xs ys : List Nat) :
    Agree (xs ++ ys) f g ↔ Agree xs f g ∧ Agree ys f g := by
  simp only [Agree,List.forall_mem_append]

variable (f g : Layout)
@[simp] theorem drop (xs : List Nat) :
    Agree (dropLocal xs) f g ↔ Agree xs (liftL f) (liftL g) := by
  induction xs with
  | nil => simp [Agree,dropLocal]
  | cons i xs ih =>
    have cons (i : Nat) (l : List Nat) (u v : Layout) :
        Agree (i::l) u v ↔ u i = v i ∧ Agree l u v := List.forall_mem_cons
    cases i with
    | zero => rw [cons]; exact ih.trans (and_iff_right rfl).symm
    | succ i =>
      change Agree (i :: dropLocal xs) f g ↔ _
      rw [cons,cons,ih]
      simp only [liftL]
      cases f i <;> cases g i <;> simp

def putCode : Option Nat → Code
  | none => .absent
  | some i => .slot i

def placeCode (f : Layout) : Code → Code
  | .absent => .absent
  | .slot i => putCode (f i)
  | .fn b => .fn (placeCode (liftL f) b)
  | .call u v => .call (placeCode f u) (placeCode f v)
  | .pair l r u v => .pair l r (placeCode f u) (placeCode f v)
  | .split x b => .split (placeCode f x) (placeCode (liftL (liftL f)) b)
  | .node k i xs => .node k i (xs.map (placeCode f))
  | .elim p bs x => .elim p (bs.map (placeCode f)) (placeCode f x)

def build (f : Layout) : Code → Fn
  | .absent => ops.empty
  | .slot i => direct (f i)
  | .fn b => ops.fn (build (liftL f) b)
  | .call u v => ops.call (build f u) (build f v)
  | .pair l r u v => ops.pair l r (build f u) (build f v)
  | .split x b => ops.split (build f x) (build (liftL (liftL f)) b)
  | .node k i xs => ops.node k i (xs.map (build f))
  | .elim p bs x => ops.elim p (bs.map (build f)) (build f x)

theorem build_eq (c : Code) : build f c = build g c ↔ Agree (support c) f g := by
  induction c using Code.rec (motive_2 := fun xs => ∀ f g,
    xs.map (build f) = xs.map (build g) ↔ Agree (xs.map support).flatten f g) generalizing f g
  case absent => simp [build,support,Agree]
  case slot => simp [build,support,inject,Agree]
  case nil => simp [Agree]
  case cons ih rest u v => simp only [List.map_cons,List.flatten_cons,List.cons.injEq,append,ih,rest]
  all_goals
    simp only [build,support,drop,append]
    constructor
    · intro h
      have e := congrArg (fun a : Fn => a.apply []) h
      simp only [ops,Fn.apply,Layer.close.injEq,Layer.node.injEq,Layer.pair.injEq,
        Layer.call.injEq,Layer.split.injEq,Layer.elim.injEq] at e
      grind
    · intro h; grind

/-- A target that implements beta by ordinary application can interpret
an instruction derivation without recovering the source redexes. -/
theorem modelCall {α : Type} (o : Emission.Ops α)
    (beta : ∀ b x, o.beta b x = o.call (o.fn b) x) (f x : Code) :
    Emission.model o (.call f x) = o.call (Emission.model o f) (Emission.model o x) := by
  cases f <;> simp only [Emission.model,beta]

theorem model (c : Code) : Emission.model ops (placeCode f c) = build f c := by
  induction c using Code.rec (motive_2 := fun cs => ∀ f,
    (cs.map (placeCode f)).map (Emission.model ops) = cs.map (build f)) generalizing f
  case slot i =>
    rw [placeCode,build]
    cases f i <;> simp only [putCode,Emission.model,direct]
  case call => rw [placeCode,modelCall ops (fun _ _ => rfl),build]; simp_all only
  all_goals simp_all only [placeCode,Emission.model,build,List.map_cons,List.map_nil]

def Mask (big small : List Bool) (ρ : Layout) :=
  ∀ i : Nat, (if big[i]? == some true then ρ i else none) =
    (if small[i]? == some true then some i else none)

theorem Mask.bind {l m : List Bool} {ρ} (h : Mask l m ρ) (b : Bool) :
    Mask (b::l) (b::m) (liftL ρ) := by
  intro i
  cases i with
  | zero => rfl
  | succ i =>
    have e := congrArg (Option.map Nat.succ) (h i)
    simpa only [List.getElem?_cons_succ,apply_ite,Option.map_some,Option.map_none,liftL] using e

private theorem erase_ite (p : Prop) [Decidable p] (c : Code) :
    placeCode f (if p then c else .absent) = if p then placeCode f c else .absent := by
  split <;> simp [placeCode]

theorem restrict {l c} (h : Emits d s l t c) :
    ∀ {m ρ}, Mask l m ρ → Emits d s m t (placeCode ρ c) := by
  induction h using Generates.rec
    (motive_2 := fun s l k fs xs cs _ => ∀ {m ρ}, Mask l m ρ →
      EmitFields d s m k fs xs (cs.map (placeCode ρ))) <;>
    (first | intro m ρ h | rename_i m ρ h)
  case slot i =>
    dsimp only [Emission.instructions]
    rw [erase_ite,placeCode]
    have eq := congrArg putCode (h i)
    rw [apply_ite putCode,apply_ite putCode] at eq
    change (if _ then putCode (ρ i) else Code.absent) = (if _ then Code.slot i else Code.absent) at eq
    rw [eq]
    exact .slot
  case univ => simp only [Emission.instructions,placeCode]; exact .univ
  case pi => simp only [Emission.instructions,placeCode]; exact .pi
  case sigma => simp only [Emission.instructions,placeCode]; exact .sigma
  case fam => simp only [Emission.instructions,placeCode]; exact .fam
  case lam ih => simp only [Emission.instructions,placeCode]; exact .lam (ih (h.bind _))
  case redex b x =>
    simp only [Emission.instructions,placeCode,erase_ite]
    exact .redex (b (h.bind _)) (x h)
  case app no j _ _ a b => simp only [Emission.instructions,placeCode,erase_ite]; exact .app no j (a h) (b h)
  case pack j _ _ x y =>
    simp only [Emission.instructions,placeCode,erase_ite]
    exact .pack j (x h) (y h)
  case unpack j _ _ x b => simp only [Emission.instructions,placeCode]; exact .unpack j (x h) (b ((h.bind true).bind true))
  case node found tag _ xs => simp only [Emission.instructions,placeCode]; exact .node found tag (xs h)
  case elim len _ _ bs x =>
    simp only [Emission.instructions,placeCode]
    refine .elim (by rw [List.length_map,len]) ?_ (x h)
    intro i b c hb hc
    rw [List.getElem?_map] at hc
    obtain ⟨_,e,rfl⟩ := Option.map_eq_some_iff.mp hc
    exact bs i _ _ hb e h
  case nil => exact .nil
  case empty => exact .empty
  case cons x xs =>
    simp only [List.map_cons,Emission.instructions,erase_ite]
    exact .cons (x h) (xs h)


def move (r : Ren) (f : Layout) : Layout := fun i => (f i).map r.to
theorem move_up (r : Ren) : move r.up (liftL f) = liftL (move r f) := by
  funext i
  cases i with
  | zero => rfl
  | succ i => simp [move,liftL,Ren.up,Function.comp_def]

theorem moved (c : Code) (r : Ren) :
    (placeCode f c).rename r = placeCode (move r f) c := by
  induction c using Code.rec (motive_2 := fun xs => ∀ f r,
    (xs.map (placeCode f)).map (Code.rename r) = xs.map (placeCode (move r f))) generalizing f r
  case slot i => simp only [placeCode,move]; cases f i <;> simp [putCode,Code.rename]
  all_goals simp_all only [Code.rename,placeCode,List.map_nil,List.map_cons,move_up]

def layout (x : Input) : Layout := fun i => key i x
def template (o : Direct.Output d s t) (n : Nat) := o.code (List.replicate n true)
def emitFn (o : Direct.Output d s t) (x : Input) : Fn :=
  o.build x.1 x.2 (k := .closure) ops

theorem specialize (o : Direct.Output d s t) {n} (x : Input) (h : x.1.length ≤ n) :
    code o x = placeCode (layout x) (template o n) := by
  let ρ := layout (x.1,Ren.same)
  have mask : Mask (List.replicate n true) x.1 ρ := by
    intro i
    by_cases hi : i < n
    · simp [hi,ρ,layout,key,Ren.same]
    · simp [hi,List.getElem?_eq_none (show x.1.length ≤ i by omega)]
  have e := (o.emits x.1).unique (restrict (o.emits _) mask)
  have u : move x.2 ρ = layout x := by
    funext i
    simp only [move,ρ,layout,key,Ren.same]
    split <;> rfl
  unfold code
  rw [e,moved,u]
  rfl

theorem emitted (o : Direct.Output d s t) {n} (x : Input) (h : x.1.length ≤ n) :
    emitFn o x = build (layout x) (template o n) := by
  unfold emitFn
  rw [o.correct,← model]
  exact congrArg (Emission.model ops) (specialize o x h)

def needed (o : Direct.Output d s t) (n : Nat) :=
  (support (template o n)).eraseDups

def extract (o : Direct.Output d s t) (n : Nat) (x : Input) :=
  (needed o n).map (layout x)

theorem minimal (o : Direct.Output d s t) {n} (x y : Input)
    (hx : x.1.length ≤ n) (hy : y.1.length ≤ n) :
    emitFn o x = emitFn o y ↔ extract o n x = extract o n y := by
  rw [emitted o x hx,emitted o y hy,build_eq]
  simp [extract,needed,Agree]


/-- Only the fixed template and the compact vector cross this boundary. -/
def rebuild (c : Code) (v : List (Option Nat)) : Fn :=
  let names := (support c).eraseDups
  build (fun i => v[names.idxOf i]?.getD none) c

theorem rebuild_exact (o : Direct.Output d s t) {n} (x : Input) (hx : x.1.length ≤ n) :
    rebuild (template o n) (extract o n x) = emitFn o x := by
  rw [emitted o x hx]
  apply (build_eq _ _ _).mpr
  intro i hi
  have h : i ∈ needed o n := List.mem_eraseDups.mpr hi
  have lt := List.idxOf_lt_length_iff.mpr h
  change ((needed o n).map (layout x))[(needed o n).idxOf i]?.getD none = _
  rw [List.getElem?_map,List.getElem?_eq_getElem lt,List.getElem_idxOf lt]
  rfl

theorem exactTargets (o : Direct.Output d s t) {n} (x y : Input)
    (hx : x.1.length ≤ n) (hy : y.1.length ≤ n) :
    (∀ (k : Emission.Target) (a : Emission.Ops k.Out),
      o.build x.1 x.2 (k := k) a = o.build y.1 y.2 (k := k) a) ↔
    extract o n x = extract o n y := by
  refine ⟨fun h => (minimal o x y hx hy).mp (h .closure ops),fun e => ?_⟩
  rw [allTargets,specialize o x hx,specialize o y hy]
  have a : Agree (support (template o n)) (layout x) (layout y) := by
    simpa [Agree,extract,needed] using e
  generalize template o n = c at *
  generalize layout x = u at *
  generalize layout y = v at *
  clear e
  induction c using Code.rec (motive_2 := fun cs => ∀ u v,
      Agree (cs.map support).flatten u v → cs.map (placeCode u) = cs.map (placeCode v))
      generalizing u v <;>
    try simp only [support,placeCode,drop,append,List.map_cons,List.flatten_cons] at *
  case slot i => rw [a i (by simp)]
  all_goals first | rfl | grind

theorem detect [DecidableEq K] (keep : Input → K) (o : Direct.Output d s t)
    (n : Nat) (xs : List Input) (width : ∀ x ∈ xs, x.1.length ≤ n) (x y : Input) :
    (x,y) ∈ gaps keep (extract o n) xs ↔
    x ∈ xs ∧ y ∈ xs ∧ keep x = keep y ∧ emitFn o x ≠ emitFn o y := by
  rw [gaps_iff]
  exact and_congr_right fun hx => and_congr_right fun hy => and_congr_right fun _ =>
    not_congr (minimal o x y (width x hx) (width y hy)).symm


/-- A separate interpretation of the source rules. Repetitions are removed
only after collecting uses; this counts address parameters, not linear uses. -/
def demands : Emission.Ops (List Nat) where
  empty := []
  var i := [i]
  fn := dropLocal
  beta b x := dropLocal b ++ x
  call f x := f ++ x
  pair _ _ x y := x ++ y
  split x b := x ++ dropLocal (dropLocal b)
  node _ _ fields := fields.flatten
  elim _ arms x := arms.flatten ++ x

theorem modelRules {α : Type} (o : Emission.Ops α)
    (beta : ∀ b x, o.beta b x = o.call (o.fn b) x) {l c} (h : Emits d s l t c) :
    Generates o d s l t (Emission.model o c) := by
  induction h using Generates.rec
    (motive_2 := fun s l k fs xs cs _ =>
      GeneratesFields o d s l k fs xs (cs.map (Emission.model o))) with
  | slot | univ | pi | sigma | fam =>
    simp only [Emission.instructions,apply_ite (Emission.model o),Emission.model]
    constructor
  | lam _ b => simp only [Emission.instructions,Emission.model]; exact .lam b
  | redex _ _ b x =>
    simp only [Emission.instructions,Emission.model,apply_ite (Emission.model o)]
    exact .redex b x
  | app no j _ _ u v =>
    simp only [Emission.instructions,modelCall o beta,apply_ite (Emission.model o),Emission.model]
    exact .app no j u v
  | pack j _ _ x y =>
    simp only [Emission.instructions,Emission.model,apply_ite (Emission.model o)]
    exact .pack j x y
  | unpack j _ _ x e => simp only [Emission.instructions,Emission.model]; exact .unpack j x e
  | node found tag _ xs => simp only [Emission.instructions,Emission.model]; exact .node found tag xs
  | elim len _ _ bs x =>
    simp only [Emission.instructions,Emission.model]
    refine .elim (by rw [List.length_map,len]) ?_ x
    intro i b c hb hc
    rw [List.getElem?_map] at hc
    obtain ⟨_,e,rfl⟩ := Option.map_eq_some_iff.mp hc
    exact bs i _ _ hb e
  | nil => exact .nil
  | empty => exact .empty
  | cons _ _ x xs =>
    simp only [Emission.instructions,List.map_cons,apply_ite (Emission.model o),Emission.model]
    exact .cons x xs

theorem support_model (c : Code) : Emission.model demands c = support c := by
  induction c using Code.rec (motive_2 := fun cs => cs.map (Emission.model demands) = cs.map support)
  case' call => rw [modelCall demands (fun _ _ => rfl)]
  all_goals simp_all only [Emission.model,demands,
    support,List.map_cons,List.map_nil]

theorem derive {l c} (h : Emits d s l t c) :
    Generates demands d s l t (support c) := by
  rw [← support_model]
  exact modelRules demands (fun _ _ => rfl) h

theorem fromRules (o : Direct.Output d s t) (n : Nat) {is : List Nat}
    (h : Generates demands d s (List.replicate n true) t is) :
    is.eraseDups = needed o n := by
  exact congrArg List.eraseDups (h.unique (derive (o.emits _)))


theorem bounded (o : Direct.Output d s t) (n i : Nat) (hi : i ∈ needed o n) : i < n := by
  let l := List.replicate n true
  let ρ : Layout := fun j => if j < n then some j else none
  have m : Mask l l ρ := by
    intro j; by_cases h : j < n <;> simp [l,ρ,h]
  have r : Mask l l some := fun _ => rfl
  have e := (restrict (o.emits l) m).unique (restrict (o.emits l) r)
  have h := (build_eq ρ some (o.code l)).mp
    (by rw [← model,← model,e]) i (List.mem_eraseDups.mp hi)
  by_cases bad : i < n
  · exact bad
  · simp [ρ,bad] at h

def off (n : Nat) : Input := (List.replicate n false,.same)
def onlyAt (n i : Nat) : Input :=
  (List.ofFn fun j : Fin n => j.val == i,.same)

theorem necessary (o : Direct.Output d s t) (n i : Nat) :
    i ∈ needed o n ↔ emitFn o (off n) ≠ emitFn o (onlyAt n i) := by
  rw [ne_eq,minimal o _ _ (n := n) (by simp [off]) (by simp [onlyAt])]
  simp only [extract,List.map_inj_left]
  constructor
  · intro hi e
    have h := e i hi
    have lt := bounded o n i hi
    simp [layout,key,off,onlyAt,lt] at h
  · intro bad
    by_cases h : i ∈ needed o n
    · exact h
    apply False.elim
    apply bad
    intro j hj
    have ne : j ≠ i := by intro e; exact h (e ▸ hj)
    simp [layout,key,off,onlyAt,bounded o n j hj,ne]

namespace Tests
private def samples : List Input := [([true],.same),([false],.same),([true],.fresh)]
private def slotKey (x : Input) := [key 0 x]
#guard (gaps (fun _ => ()) slotKey samples).length == 6
#guard (gaps (fun x => x.1) slotKey samples).length == 2
#guard (gaps (key 0) slotKey samples).isEmpty

private def branch (c : Code) :=
  Code.elim [[],[true]] [.absent,.fn (.fn c)] (.node "N" 0 [])

#guard support (.fn (.pair true true (.slot 0) (.slot 3))) == [2]
#guard support (.call (.slot 3) (.slot 0)) == [3,0]
#guard support (.split (.slot 1) (.pair true true (.slot 1) (.slot 4))) == [1,2]
#guard support (.node "R" 0 [.slot 0,.absent,.slot 1]) == [0,1]
#guard support (branch (.slot 2)) == [0]
#guard support (branch (.slot 1)) == []


/-- The recursive arm is stored even though the scrutinee selects zero.
Full closure equality is strictly finer than equality of final answers. -/
theorem dormant :
    let c := branch (.slot 2)
    build (fun _ => none) c ≠ build some c ∧
    ∀ n g, Logical.eval n g (build (fun _ => none) c) = Logical.eval n g (build some c) := by
  dsimp only
  constructor
  · rw [ne_eq,build_eq]
    intro h
    have := h 0 (by simp [support,branch,dropLocal])
    contradiction
  · intro n g
    cases n with
    | zero => rw [Logical.eval,Logical.eval]
    | succ n =>
      cases n with
      | zero => rw [Logical.eval,Logical.eval]; simp only [branch,build,ops,Fn.apply,Logical.eval]; rfl
      | succ n =>
        rw [Logical.eval,Logical.eval]
        simp only [branch,build,ops,Fn.apply,List.map_cons,List.map_nil]
        rfl

private def sig := (default : Surface.Kernel).fams.sig
private def v (i : Nat) := Direct.slot sig {} i

private def ignored := Direct.redex (k := .once) (b := .index) (a := .univ 0)
  (x := .var 0) (s := {})
  (Direct.slot sig _ 2) (.pure (v 0))
#guard needed ignored 2 == [1]


private def recursiveTrial : Option Bool := do
  let many := YutaUsage.Grant.reuse
  let d ← (default : Surface.Kernel).push
    (.data "N" true false ⟨[],[⟨[],[]⟩,⟨[.child many []],[]⟩]⟩ none)
  let ty := Expr.fam "N" []
  let z := Expr.intro "N" 0 []
  let step := Expr.lam .once many ty (.lam .once many ty (.var 0))
  let t := Expr.elim "N" [[],[true]] (.lam .many .index ty ty)
    [z,step] (.intro "N" 1 [.intro "N" 1 [z]])
  let q ← (Direct.issue d.log.tabled.table.2.ready .empty (d.entry t)).toOption
  let c := template q.output 0
  let f := rebuild c []
  match f.apply [] with
  | .elim [[],[true]] [_,_] _ => return (support c).isEmpty
  | _ => return false

#guard recursiveTrial == some true

private def masked : Direct.Output sig {}
    (.pack (.sigma .index (.linear) (.univ 0) (.univ 0)) (.var 0) (.var 1)) :=
  Direct.pack (b := .index) (c := .linear) (A := .univ 0) (B := .univ 0)
    (by simp [Scope.at_,Yuta.Admission.place]; exact .refl _) (v 0) (v 1)
#guard needed masked 2 == [1]
private def call (m : YutaUsage.Grant) :=
  let s : Scope := {ctx := [⟨.index,.pi .once m (.univ 0) (.univ 0)⟩]}
  Direct.app (s := s) (f := .var 0) (k := .once) (b := m) (A := .univ 0) (B := .univ 0)
    rfl (by simpa [s,Scope.at_,place,lift,mapVars] using Yuta.Typing.Derivation.var (conversion := true) (d := sig) (g := s.ctx) (i := 0) (b := ⟨.index,.pi .once m (.univ 0) (.univ 0)⟩) rfl)
    (Direct.slot sig s 0) (.pure (Direct.slot sig s 1))
#guard needed (call (.linear)) 2 == [0,1]
#guard needed (call .index) 2 == [0]
#guard (gaps (fun _ => ()) (extract (v 0) 1) samples).length == 6
end Tests

theorem closedEntry {D : Fams} (q : Issued D {} t) :
    rebuild (template q.output 0) [] = emit q := by
  have empty : needed q.output 0 = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro i h
    exact Nat.not_lt_zero i (bounded _ _ _ h)
  have e := rebuild_exact q.output (n := 0) ([],Ren.same) (Nat.le_refl 0)
  unfold extract at e
  rw [empty,List.map_nil] at e
  exact e


/-- In a checked context the liveness vector is fixed. No hypothetical
all-live frame is needed for the actual compiler input. -/
def liveSlots {D : Fams} {S : Scope} (q : Issued D S t) : List Nat :=
  (support (q.output.code (S.names.map (·.live)))).eraseDups

def atRen {D : Fams} {S : Scope} (q : Issued D S t) (r : Ren) :=
  emitFn q.output (S.names.map (·.live),r)

theorem fixedBuild (o : Direct.Output d s t) (l : List Bool) (r : Ren) :
    emitFn o (l,r) = build (fun i => some (r.to i)) (o.code l) := by
  have idMask : Mask l l some := fun _ => rfl
  have e := (o.emits l).unique (restrict (o.emits l) idMask)
  unfold emitFn
  rw [o.correct,← model]
  apply congrArg (Emission.model ops)
  exact (congrArg (Code.rename r) e).trans (moved some _ _)

variable {D : Fams} {S : Scope}

theorem fixed (q : Issued D S t) (r u : Ren) :
    atRen q r = atRen q u ↔ ∀ i ∈ liveSlots q, r.to i = u.to i := by
  unfold atRen
  rw [fixedBuild,fixedBuild,build_eq]
  simp [Agree,liveSlots]

private def swap (i j x : Nat) :=
  if x = i then j else if x = j then i else x

private theorem twice (i j x : Nat) : swap i j (swap i j x) = x := by
  unfold swap; grind

def exchange (i j : Nat) : Ren where
  to := swap i j
  back x := some (swap i j x)
  hit x := congrArg some (twice i j x)
  only x y h := by rw [← Option.some.inj h,twice]

/-- Removing one coordinate from the live key identifies two distinct
functions, even with liveness fixed. The fresh destination is unrestricted. -/
theorem independent (q : Issued D S t) {i} (h : i ∈ liveSlots q) :
    ∃ r : Ren, (∀ j ∈ liveSlots q, j ≠ i → r.to j = j) ∧ atRen q r ≠ atRen q .same := by
  let n := (liveSlots q).foldr Nat.max 0 + 1
  have bound (j : Nat) (l : List Nat) (hj : j ∈ l) : j ≤ l.foldr Nat.max 0 := by
    induction l with
    | nil => contradiction
    | cons a l ih =>
      simp only [List.mem_cons] at hj
      simp only [List.foldr]
      rcases hj with rfl|hj
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (ih hj) (Nat.le_max_right _ _)
  have ne (j) (hj : j ∈ liveSlots q) : j ≠ n := Nat.ne_of_lt (Nat.lt_succ_of_le (bound _ _ hj))
  refine ⟨exchange i n,fun j hj diff => ?_,?_⟩
  · simp [exchange,swap,diff,ne j hj]
  · intro e
    have bad := (fixed q _ _).mp e i h
    exact ne i h (by simpa [exchange,swap,Ren.same] using bad.symm)

#print axioms minimal
#print axioms exactTargets
#print axioms necessary
#print axioms detect
#print axioms fromRules
#print axioms rebuild_exact
#print axioms Tests.dormant
#print axioms fixed
#print axioms independent
end AutoRegion.MinimalSlots
