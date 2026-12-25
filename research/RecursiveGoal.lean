import YutaLang.Symbolic
import YutaLang.Execute
import YutaRun.Handoff

/-! B3.2d pilot. The one goal is read(write(x)) = x. Only a typed reader
is given. No change to the released grammar or the trusted kernel. -/
namespace RecursiveGoal
open YutaLang YutaLang.Rows
open YutaRun.Direct YutaRun.Direct.Elim

-- An induction hypothesis is indexed by the actual child. Calling the
-- function and using its guarantee produce the *same* dependent pair.
def build {X Y : Type} {lt : X → X → Prop} (wf : WellFounded lt)
    (R : X → Y → Prop)
    (step : (x : X) → ((y : X) → lt y x → {z // R y z}) → {z // R x z}) :
    (x : X) → {z // R x z} :=
  wf.fix step

-- Real VM theorem. This is the local premise a future elaborator must
-- discharge for each generated branch, not an axiom about reader names.
theorem vmRoundTrip {d e : Decl} {ds es : List Decl}
    {t : Task d ds} {u : Task e es} (write : Table t) (read : Table u)
    {P Q : YutaRun.Value → Prop}
    (step : LocalLaw write P (fun x y => Built e Q y ∧ Eventually (fun k => run read k y) x))
    {x} (h : Built d P x) :
    Eventually (fun k => (run write k x).bind (run read k)) x := by
  obtain ⟨y,⟨_,m,hm⟩,n,hn⟩ := realizes step h
  refine ⟨m+n,fun k hk => ?_⟩
  have e : run write k x = .ok y := hn k (by omega)
  change (run write k x).bind (run read k) = _
  rw [e]
  exact hm k (by omega)

-- Cyclic local implications alone prove nothing without a decrease.
theorem circular : (∀ x : Nat, (x = 0 → x = 0)) ∧ ¬ (∀ x : Nat, x = 0) :=
  ⟨fun _ h => h, fun h => Nat.noConfusion (h 1)⟩

-- A smaller argument alone is insufficient: the accumulator changes.
def revInto {A : Type} : List A → List A → List A
  | [],acc => acc
  | x::xs,acc => revInto xs (x::acc)

theorem stronger {A : Type} (xs acc : List A) :
    revInto xs acc = xs.reverse ++ acc := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih => simp [revInto,ih,List.append_assoc]

-- A candidate can satisfy the empty-accumulator property on every input
-- and still be wrong on the very recursive call needed by the parent.
theorem weakNotEnough :
    ∃ f : List Nat → List Nat → List Nat,
      (∀ xs, f xs [] = xs.reverse) ∧ f [] [1] ≠ [1] :=
  ⟨fun xs _ => xs.reverse,fun _ => rfl,by decide⟩

-- A mathematical model of the local replay check. Children are indexed
-- by position, including payload atoms. A layer can reorder positions.
inductive Rose (S A : Type) where
  | atom (a : A)
  | node (s : S) (n : Nat) (child : Fin n → Rose S A)

structure Layer (S T : Type) where
  tag : S → T
  slot : S → (n : Nat) → Fin n → Fin n

def transport {S T A : Type} (f : Layer S T) : Rose S A → Rose T A
  | .atom x => .atom x
  | .node s n children =>
    .node (f.tag s) n (fun i => transport f (children (f.slot s n i)))

theorem allDepths {S T A : Type} (w : Layer S T) (r : Layer T S)
    (tagLaw : ∀ s, r.tag (w.tag s) = s)
    (fieldLaw : ∀ s n i, w.slot s n (r.slot (w.tag s) n i) = i)
    (x : Rose S A) : transport r (transport w x) = x := by
  induction x with
  | atom => rfl
  | node s n children ih =>
    simp only [transport,tagLaw,fieldLaw,ih]

-- Semantic existence of a sufficient invariant for a unary fold. The
-- backwards direction actually uses induction. The graph invariant in
-- the forward direction is an existence proof, not a discovery algorithm.
def iter {A : Type} (base : A) (step : Nat → A → A) : Nat → A
  | 0 => base
  | n+1 => step n (iter base step n)

theorem invariantIff {A : Type} (base : A) (step : Nat → A → A) (R : Nat → A → Prop) :
    (∀ n, R n (iter base step n)) ↔
    ∃ I : Nat → A → Prop, I 0 base ∧
      (∀ n y, I n y → I (n+1) (step n y)) ∧ (∀ n y, I n y → R n y) := by
  constructor
  · intro correct
    refine ⟨fun n y => y = iter base step n,rfl,?_,?_⟩
    · rintro n _ rfl; rfl
    · rintro n _ rfl; exact correct n
  · rintro ⟨I,init,next,weaken⟩ n
    apply weaken
    induction n with
    | zero => exact init
    | succ n ih => exact next n _ ih

-- All reachable results are true. The public postcondition also permits
-- false at zero, so a generic child satisfying it need not extend.
def publicGoal (n : Nat) (b : Bool) : Prop := n = 0 ∨ b = true

theorem correctButNotClosed :
    (∀ n, publicGoal n (iter true (fun _ b => b) n)) ∧
    ¬ (∀ n b, publicGoal n b → publicGoal (n+1) b) := by
  constructor
  · refine (invariantIff true (fun _ b => b) publicGoal).mpr ?_
    exact ⟨fun _ b => b = true,rfl,fun _ _ h => h,fun _ _ h => .inr h⟩
  · intro closed
    have bad := closed 0 false (.inl rfl)
    simp [publicGoal] at bad

-- Backwards strengthening. Keep exactly the results that satisfy R
-- after every finite number of further applications of this step.
def safeFor {A : Type} (step : Nat → A → A) (R : Nat → A → Prop) :
    Nat → Nat → A → Prop
  | 0,n,y => R n y
  | k+1,n,y => R n y ∧ safeFor step R k (n+1) (step n y)

def stable {A : Type} (step : Nat → A → A) (R : Nat → A → Prop) (n : Nat) (y : A) :=
  ∀ k, safeFor step R k n y

theorem largest {A : Type} (step : Nat → A → A) (R : Nat → A → Prop) :
    (∀ n y, stable step R n y → R n y ∧ stable step R (n+1) (step n y)) ∧
    (∀ I : Nat → A → Prop, (∀ n y, I n y → R n y ∧ I (n+1) (step n y)) →
      ∀ n y, I n y → stable step R n y) := by
  constructor
  · exact fun _ _ h => ⟨h 0,fun k => (h (k+1)).2⟩
  · intro I law n y h k
    induction k generalizing n y with
    | zero => exact (law n y h).1
    | succ k ih => exact ⟨(law n y h).1,ih _ _ (law n y h).2⟩

theorem recovered (n : Nat) (b : Bool) :
    safeFor (fun _ x => x) publicGoal 1 n b ↔ b = true := by
  simp [safeFor,publicGoal]
  exact Or.inr

-- No fixed unrolling budget is sufficient over all public goals.
theorem horizon (k : Nat) :
    safeFor (fun _ x => x) (fun n (_ : Unit) => n ≤ k) k 0 () ∧
    ¬ stable (fun _ x => x) (fun n (_ : Unit) => n ≤ k) 0 () := by
  have test (j n : Nat) :
      safeFor (fun _ x => x) (fun n (_ : Unit) => n ≤ k) j n () ↔ n+j ≤ k := by
    induction j generalizing n with
    | zero => simp [safeFor]
    | succ j ih => rw [safeFor,ih]; omega
  exact ⟨(test k 0).mpr (by omega),fun h => by
    have := (test (k+1) 0).mp (h (k+1))
    omega⟩

-- Two children can be correlated. Both singleton policies are closed
-- under equality of the two results, but no policy including both is.
def compatible (I : Bool → Prop) := ∀ a b, I a → I b → a = b

theorem noLargestIndependent :
    compatible (· = true) ∧ compatible (· = false) ∧
      ¬ ∃ I, compatible I ∧ I true ∧ I false := by
  refine ⟨fun _ _ ha hb => ha.trans hb.symm,fun _ _ ha hb => ha.trans hb.symm,?_⟩
  rintro ⟨_,law,t,f⟩
  exact Bool.noConfusion (law true false t f)

-- Shape-directed inverse of a one-layer algebra. A field denotes a
-- payload or the RESULT of a recursive call according to its source row.
private def fields (f : Family) (tag : String) : E (List YutaRun.Direct.Field) := do
  let some bs := f.decl.shape.rows[f.ctors.idxOf tag]? | throw s!"unknown constructor {tag}"
  return bs

private def inverseArm (wire data : Family) (a : Arm) : E Arm := do
  let .call ctor xs := a.body
  let src ← fields wire a.name
  let dst ← fields data ctor
  let names ← xs.mapM fun x => do
    let .call name [] := x | throw "requires a nested lemma"
    return name
  unless names.mergeSort == a.vars.mergeSort && names.length == dst.length do
    throw "not a permutation of the bound fields"
  for (name,kind) in names.zip dst do
    unless src[a.vars.idxOf name]? == some kind do throw "payload/recursive role mismatch"
  return ⟨ctor,xs,.call a.name (a.vars.map (fun x => .call x []))⟩

-- Independent local replay. Substitute the proposed writer's output
-- slots into the reader's actual branch, using IH only at child slots.
def replay (file : File) : E (List (String × List String)) := do
  let project ← UK35.Bridge.compile file
  let [r,w,c] := file.signatures | throw "expected three signatures"
  let [⟨rn,_,.branches .fold rs⟩,⟨wn,_,.branches .fold ws⟩,⟨cn,arg,.calls calls⟩] :=
    file.definitions | throw "expected two folds and a client"
  unless rn == r.fn && wn == w.fn && cn == c.fn &&
      calls == .call rn [.call wn [.call arg []]] && r.output == w.input &&
      r.input == w.output && c.input == w.input && c.output == w.input do
    throw "wrong roundtrip"
  let reader ← project.source.operation rn
  let wire := reader.dom.root
  let data := reader.cod.root
  ws.mapM fun arm => do
    let .call tag xs := arm.body
    let some back := rs.find? (·.name == tag) | throw "missing observation"
    let .call target args := back.body
    let src ← fields data arm.name
    let mid ← fields wire tag
    unless target == arm.name && args.length == src.length && xs.length == mid.length do
      throw "wrong constructor"
    let mut children := []
    for ((x,kind),arg') in (arm.vars.zip src).zip args do
      let .call y [] := arg' | throw "not a field"
      let i := back.vars.idxOf y
      unless xs[i]? == some (.call x []) && mid[i]? == some kind do
        throw s!"{arm.name}: result is not the one for child {x}"
      if kind == .child then children := x::children
    return (arm.name, children.reverse)

def derive (src : String) : E File := do
  let file ← parseRows src
  let project ← UK35.Bridge.compile file
  let [r] := file.signatures | throw "expected one reader"
  let [⟨_,arg,.branches .fold arms⟩] := file.definitions | throw "expected fold"
  let reader ← project.source.operation r.fn
  let wire := reader.dom.root
  let data := reader.cod.root
  let candidates := arms.filterMap fun arm => (inverseArm wire data arm).toOption
  let ws ← data.ctors.mapM fun name => do
    let some a := candidates.find? (·.name == name)
      | throw s!"unresolved: {name} has no one-layer inverse"
    return a
  let result := {file with
    signatures := [r,⟨"write",r.output,r.input⟩,⟨"roundTrip",r.output,r.output⟩]
    definitions := file.definitions ++ [⟨"write",arg,.branches .fold ws⟩,
      ⟨"roundTrip",arg,.calls (.call r.fn [.call "write" [.call arg []]])⟩]}
  let _ ← replay result
  return result

def reader := "Spec Sequence {
  inductive Bit { Off; On; }
  inductive List(A) { Nil; Cons(A, List(A)); }
  inductive Stack(A) { Empty; Push(Stack(A), A); }
  fn reuse read(linear s: Stack(Bit)): List(Bit);
}
Impl Reader : Spec.Sequence {
  fn read(s) { fold s { Empty => Nil; Push(t, x) => Cons(x, t); } }
}"

def tree := include_str "../Examples/B26/Mirror.yuta"
def applyTo (src x : String) : E String := do
  YutaLang.Execute.process "run" (← derive src) ["roundTrip",x]

#guard (applyTo reader "Nil").toOption == some "Nil"
#guard (applyTo reader "Cons(Off, Cons(On, Nil))").toOption == some "Cons(Off, Cons(On, Nil))"
#guard (applyTo tree "Join(Text(A), B, Blank)").toOption == some "Join(Text(A), B, Blank)"
#guard ((derive tree).bind replay).toOption ==
  some [("Blank",[]),("Text",[]),("Join",["right","left"])]

-- A different checked writer with the same linear usage can permute
-- children incorrectly. A double use is already rejected by the kernel.
def wrong (dup : Bool) : E File := do
  let f ← derive tree
  let defs := f.definitions.map fun d => match d.body with
    | .branches k arms =>
      if d.fn != "write" then d else
      {d with body := .branches k (arms.map fun a =>
        if a.name != "Join" then a else {a with body := .call "Join" [.call "right" [],.call "mark" [],.call (if dup then "right" else "left") []]})}
    | _ => d
  return {f with definitions := defs}

#guard ((wrong false).bind UK35.Bridge.compile).isOk
#guard !((wrong false).bind replay).isOk
#guard !((wrong true).bind UK35.Bridge.compile).isOk

-- A one-layer reader may have several encodings or miss a constructor.
def aliases := (reader.replace "Empty;" "Empty; Other;").replace "Empty => Nil;" "Empty => Nil; Other => Nil;"
#guard (derive aliases).isOk
#guard !(derive (reader.replace "Nil; Cons" "Nil; More; Cons")).isOk


-- Right inverse does not imply preservation of the wire representation.
#guard ((derive aliases).bind fun f => YutaLang.Execute.process "run" f ["read","Other"]).toOption == some "Nil"
#guard ((derive aliases).bind fun f => YutaLang.Execute.process "run" f ["write","Nil"]).toOption == some "Empty"

-- A valid reader that emits two constructors per step is outside this
-- pilot's synthesis rules. This alone is not evidence of impossibility.
def nested := reader.replace "Cons(x, t)" "Cons(x, Cons(On, t))"
#guard ((parseRows nested).bind UK35.Bridge.compile).isOk
#guard !(derive nested).isOk

end RecursiveGoal

open RecursiveGoal YutaLang YutaLang.Rows YutaLang.Symbolic

-- Print the generated program in the existing syntax for independent
-- checking with the regular CLI. The round-trip goal belongs to this pilot.
private def emitExample (f : File) : String := Id.run do
  let mut lines := ["Spec " ++ f.spec ++ " {"]
  for d in f.types do
    let name := showNode (.call d.name (d.params.map fun p => .call p []))
    lines := lines ++ ["  inductive " ++ name ++ " { " ++
      String.intercalate " " (d.ctors.map fun c => showNode c ++ ";") ++ " }"]
  for sig in f.signatures do
    lines := lines ++ ["  fn reuse " ++ sig.fn ++ "(linear value: " ++
      showNode sig.input ++ "): " ++ showNode sig.output ++ ";"]
  lines := lines ++ ["}", "", "Impl " ++ f.impl ++ " : Spec." ++ f.spec ++ " {"]
  for d in f.definitions do
    let head := "  fn " ++ d.fn ++ "(" ++ d.arg ++ ") { "
    match d.body with
    | .calls t => lines := lines ++ [head ++ showNode t ++ " }"]
    | .branches _ arms =>
      lines := lines ++ [head ++ "fold " ++ d.arg ++ " {"]
      for a in arms do
        lines := lines ++ ["    " ++ showNode (.call a.name a.patterns) ++ " => " ++ showNode a.body ++ ";"]
      lines := lines ++ ["  } }"]
  return String.intercalate "\n" (lines ++ ["}"])

def main (args : List String) : IO UInt32 := do
  let src ← match args with
    | [] => pure reader
    | [file] => IO.FS.readFile file
    | _ => IO.eprintln "expected an optional reader file"; return 2
  let result : YutaLang.E String := do
    let text := emitExample (← derive src)
    let _ ← replay (← parseRows text)
    return text
  match result with
  | .ok text => IO.println text; return 0
  | .error msg => IO.eprintln msg; return 1
