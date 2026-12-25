import YutaLang.Rows

/- Replay closed first-order calls on open constructor inputs. The only
   runtime bindings used here are those supplied by interpretProject. -/
namespace YutaLang.Equation
open Rows
abbrev Result := Except String

-- Recover the first-order spine from the accepted kernel term, not Node
-- text. Only constructors have an initial index application in this grammar.
inductive Spine where
  | field (i : Nat)
  | ctor (name : String) (fields : List Spine)
  | call (name : String) (arg : Spine)
  deriving Inhabited

def decode (c : Construction) (r : CheckedRhs) (size : Nat) : Result Spine := do
  unless r.n == size + c.slots.length do throw "frame mismatch"
  go (spineSize r.term + 1) r.term []
where
  spineSize : YutaCore.Term r.n → Nat
    | .app f x => 1 + spineSize f + spineSize x
    | _ => 1
  go : Nat → YutaCore.Term r.n → List (YutaCore.Term r.n) → Result Spine
    | 0,_,_ => throw "spine depth"
    | n+1,.app f x,xs => go n f (x::xs)
    | n+1,.var i,xs => do
      if i.val < size then
        unless xs.isEmpty do throw "applied field"
        return .field i.val
      let some name := c.slots[i.val-size]? | throw "unknown slot"
      if c.dependencies.contains name then
        let [x] := xs | throw "call arity"
        return .call name (← go n x [])
      let _::args := xs | throw "missing constructor index"
      return .ctor name (← args.mapM fun x => go n x [])
    | _,_,_ => throw "outside the first-order grammar"

-- Report the first demanded unknown. The caller must prove every alternative
-- with the same substitution on input and output. Errors retain spent fuel.
inductive Stop where
  | need (x : String) (k : Key)
  | exhausted (message : String)
  | failed (message : String)

abbrev Work := ExceptT Stop (StateM Nat)
abbrev Answer := Node × Bool
abbrev Op := Node → Work Answer
abbrev Env := List (String × Op)
private abbrev Branch := Nat → Node → List Node → List Node → Work Answer

private def tick : Work Unit := do
  let n+1 ← get | throw (.exhausted "unresolved: replay budget exhausted")
  set n


-- Open replay reserves # for symbols. A substitution may insert a tree
-- at any symbol but must preserve every ordinary constructor.
structure Subst where
  apply : Node → Node
  ctor : ∀ x xs, x.startsWith "#" = false →
    apply (.call x xs) = .call x (xs.map apply)

def Subst.answer (s : Subst) (v : Answer) : Answer := (s.apply v.1,v.2)

def Lift {A : Type} (f : A → A) (x y : Work A) : Prop :=
  ∀ ⦃n a m⦄, x.run n = (.ok a,m) → y.run n = (.ok (f a),m)

def Stable (op : Op) := ∀ (s : Subst) x, Lift s.answer (op x) (op (s.apply x))
def Ready (env : Env) := ∀ name op, env.lookup name = some op → Stable op

namespace Lift
variable {A B : Type} {f : A → A} {g : B → B} {x y : Work A}

theorem ret (a : A) : Lift f (pure a) (pure (f a)) := by
  intro n v m h
  change (Except.ok a,n) = (Except.ok v,m) at h
  cases h
  rfl

theorem fail (e : Stop) : Lift f (throw e) y := by
  intro n v m h
  change (Except.error e,n) = (Except.ok v,m) at h
  cases h

theorem seq {p q : A → Work B} (l : Lift f x y)
    (r : ∀ a, Lift g (p a) (q (f a))) : Lift g (x >>= p) (y >>= q) := by
  intro n v m h
  have run (z : Work A) (k : A → Work B) :
      (z >>= k).run n = match z.run n with
        | (.ok a,t) => (k a).run t
        | (.error e,t) => (.error e,t) := by
    change (ExceptT.bindCont k (z.run n).1) (z.run n).2 = _
    cases z.run n with
    | mk a m => cases a <;> rfl
  rw [run] at h ⊢
  cases hx : x.run n with
  | mk a t =>
    rw [hx] at h
    cases a with
    | error => cases h
    | ok a => rw [l hx]; exact r a h

theorem ticks : Lift id tick tick := fun _ _ _ h => h

theorem traverse (f : A → A) (g : B → B) (p q : A → Work B)
    (h : ∀ a, Lift g (p a) (q (f a))) (xs : List A) :
    Lift (List.map g) (xs.mapM p) ((xs.map f).mapM q) := by
  induction xs with
  | nil => simp only [List.map_nil,List.mapM_nil]; exact ret (f := List.map g) []
  | cons a xs ih =>
    rw [List.map_cons,List.mapM_cons,List.mapM_cons]
    exact seq (h a) fun v => seq ih fun vs => ret (f := List.map g) (v::vs)
end Lift

private abbrev CheckedExpr (env : Env) := {e : List Node → Work Node //
  Ready env → ∀ (s : Subst) xs, Lift s.apply (e xs) (e (xs.map s.apply))}

private def compileExpr (env : Env) : Spine → Result (CheckedExpr env)
  | .field i => return ⟨fun xs => match xs[i]? with
      | none => throw (.failed "missing field")
      | some v => pure v, by
        intro _ s xs
        simp only [List.getElem?_map]
        cases xs[i]? with
        | none => exact Lift.fail _
        | some v => exact Lift.ret v⟩
  | .ctor name args => do
    if h : name.startsWith "#" then throw "reserved constructor prefix"
    else
      let fs ← args.mapM (compileExpr env)
      return ⟨fun xs => do
        tick
        return .call name (← fs.mapM fun f => f.val xs), by
          intro ready s xs
          apply Lift.seq Lift.ticks
          intro _
          have l := Lift.traverse id s.apply (fun f : CheckedExpr env => f.val xs)
            (fun f => f.val (xs.map s.apply)) (fun f => f.property ready s xs) fs
          rw [List.map_id] at l
          apply Lift.seq l
          intro ys
          have p := Lift.ret (f := s.apply) (Node.call name ys)
          rw [s.ctor name ys (by simpa using h)] at p
          exact p⟩
  | .call name arg => do
    match h : env.lookup name with
    | none => throw "missing call"
    | some op => do
      let f ← compileExpr env arg
      return ⟨fun xs => do return (← op (← f.val xs)).1, by
        intro ready s xs
        exact Lift.seq (f.property ready s xs) fun v =>
          Lift.seq (ready name op h s v) fun w => Lift.ret (f := s.apply) w.1⟩

private abbrev CheckedBranch (env : Env) := {b : Branch //
  Ready env → ∀ (s : Subst) n orig todo bound,
    Lift s.answer (b n orig todo bound)
      (b n (s.apply orig) (todo.map s.apply) (bound.map s.apply))}

private def eliminate {env : Env} (k : Key) (routes : YutaRun.Direct.Tag k.root.decl → List Bool)
    (arms : YutaRun.Direct.Tag k.root.decl → CheckedBranch env) : Branch
  | 0,_,_,_ => throw (.exhausted "unresolved: replay depth exhausted")
  | n+1,original,todo,bound => do
    tick
    let .call name xs::rest := todo | throw (.failed "missing scrutinee")
    if name.startsWith "#" then throw (.need name k)
    let i := k.root.ctors.idxOf name
    if h : i < k.root.decl.shape.rows.length then
      let j := (⟨i,h⟩ : YutaRun.Direct.Tag k.root.decl)
      unless xs.length == (routes j).length do throw (.failed "wrong arity")
      let ys ← ((routes j).zip xs).mapM fun (down,x) => do
        if down then return (← eliminate k routes arms n x [x] []).1
        return x
      (arms j).val (n+1) original (ys ++ rest) bound
    else
      unless xs.isEmpty do throw (.failed "unexpected constructor")
      throw (.need name k)

private theorem elimLift {env : Env} (k : Key)
    (routes : YutaRun.Direct.Tag k.root.decl → List Bool)
    (arms : YutaRun.Direct.Tag k.root.decl → CheckedBranch env)
    (ready : Ready env) (s : Subst) (n : Nat) (orig : Node) (todo bound : List Node) :
    Lift s.answer (eliminate k routes arms n orig todo bound)
      (eliminate k routes arms n (s.apply orig) (todo.map s.apply) (bound.map s.apply)) := by
  induction n generalizing orig todo bound with
  | zero => rw [eliminate]; exact Lift.fail _
  | succ n ih =>
    simp only [eliminate]
    apply Lift.seq Lift.ticks
    intro _
    match todo with
    | [] => exact Lift.fail _
    | .call name xs :: rest =>
      simp only [List.map_cons]
      cases hc : name.startsWith "#" with
      | true => simp only [ite_true]; exact Lift.fail _
      | false =>
        rw [s.ctor name xs hc]
        simp only [hc,Bool.false_eq_true,ite_false,List.length_map]
        split
        · rename_i h
          let j : YutaRun.Direct.Tag k.root.decl := ⟨_,h⟩
          split
          · rw [List.zip_map_right]
            let p := fun (a : Bool × Node) => do
              if a.1 then return (← eliminate k routes arms n a.2 [a.2] []).1
              return a.2
            have l : ∀ a, Lift s.apply (p a) (p (Prod.map id s.apply a)) := by
              rintro ⟨_|_,x⟩
              · exact Lift.ret (f := s.apply) x
              · exact Lift.seq (ih x [x] []) fun v => Lift.ret (f := s.apply) v.1
            apply Lift.seq (Lift.traverse _ _ p p l ((routes j).zip xs))
            intro ys
            simpa only [List.map_append] using (arms j).property ready s (n+1) orig (ys ++ rest) bound
          · exact Lift.fail _
        · split <;> exact Lift.fail _

private def replay (c : Construction) (env : Env) : BodyTerm → Result (CheckedBranch env)
  | .result whole r => do
    let f ← compileExpr env (← decode c r (r.n-c.slots.length))
    return ⟨fun _ original todo bound => do
      unless todo.isEmpty do throw (.failed "unused fields")
      return (← f.val (if whole then [original] else bound),whole), by
        intro ready s _ orig todo bound
        simp only [List.isEmpty_map]
        split
        · cases whole <;> exact Lift.seq (f.property ready s _) fun v =>
            Lift.ret (f := s.answer) (v,_)
        · exact Lift.fail _⟩
  | .bindField next => do
    let go ← replay c env next
    return ⟨fun n orig todo bound => do
      let x::xs := todo | throw (.failed "missing input")
      go.val n orig xs (x::bound), by
        intro ready s n orig todo bound
        cases todo with
        | nil => exact Lift.fail _
        | cons x xs => exact go.property ready s n orig xs (x::bound)⟩
  | .elim k routes arms => do
    let branches ← YutaRun.Direct.Elim.collect (n := k.root.decl.shape.rows.length)
      (B := fun _ => CheckedBranch env) fun j => replay c env (arms j)
    return ⟨eliminate k routes branches,elimLift k routes branches⟩

def forward (target : Op) : Op := fun x => do
  tick
  target x

abbrev CheckedOp (env : Env) := {op : Op // Ready env → Stable op}

def checkedDerive (c : Construction) (deps : Env) : Result (CheckedOp deps) := do
  if let .bindField (.result false r) := c.body then
    if let .call name (.field 0) ← decode c r 1 then
      match h : deps.lookup name with
      | none => throw "missing forwarding target"
      | some target => return ⟨forward target,fun ready s x =>
          Lift.seq Lift.ticks fun _ => ready name target h s x⟩
  let go ← replay c deps c.body
  return ⟨fun x => do tick; go.val 256 x [x] [],fun ready s x =>
    Lift.seq Lift.ticks fun _ => go.property ready s 256 x [x] []⟩

def derive (c : Construction) (deps : Env) : Result Op :=
  (checkedDerive c deps).map Subtype.val

open YutaRun.Direct

def checkedClause (c : Construction) (deps : Env) (tag : Nat) : Result (CheckedOp deps) := do
  let .elim k routes arms := c.body | throw "expected a fold"
  unless k == c.stage.dom do throw "fold domain mismatch"
  if h : tag < k.root.decl.shape.rows.length then
    let j := (⟨tag,h⟩ : Tag k.root.decl)
    let down := (row k.root.decl j).map (· == .child)
    unless routes j == down do throw "expected recursive fold routes"
    let go ← replay c deps (arms j)
    return ⟨fun input => do
      let .call name xs := input
      if name.startsWith "#" then throw (.need name k)
      unless xs.length == down.length do throw (.failed "wrong clause arity")
      go.val 256 input xs [], by
        rintro ready s (⟨name,xs⟩)
        cases hc : name.startsWith "#" with
        | true => simp only [hc,ite_true]; exact Lift.fail _
        | false =>
          simp only [s.ctor name xs hc,hc,Bool.false_eq_true,ite_false,List.length_map]
          split
          · simpa only [s.ctor name xs hc,List.map_nil] using go.property ready s 256 (.call name xs) xs []
          · exact Lift.fail _⟩
  else throw "unknown fold clause"

def foldClause (c : Construction) (deps : Env) (tag : Nat) : Result Op :=
  (checkedClause c deps tag).map Subtype.val

abbrev Verified := {op : Op // Stable op}
abbrev Library := List (String × Verified)

def forget (lib : Library) : Env := lib.map fun (x,f) => (x,f.val)

theorem readyLib (lib : Library) : Ready (forget lib) := by
  intro name op h
  induction lib with
  | nil => contradiction
  | cons hd tl ih =>
    obtain ⟨x,f⟩ := hd
    simp only [forget,List.map_cons,List.lookup] at h
    split at h
    · cases h; exact f.property
    · exact ih h

def instantiate (σ : String → Node) : Node → Node
  | .call x xs => if x.startsWith "#" then σ x else .call x (xs.map (instantiate σ))

def substitution (σ : String → Node) : Subst :=
  ⟨instantiate σ,fun x xs h => by simp only [instantiate,h,Bool.false_eq_true,ite_false]⟩

theorem replayInstance (op : Verified) {x y : Node} {fuel rest : Nat} {mode : Bool}
    (ok : (op.val x).run fuel = (.ok (y,mode),rest)) (σ : String → Node) :
    (op.val (instantiate σ x)).run fuel = (.ok (instantiate σ y,mode),rest) :=
  op.property (substitution σ) x ok

end YutaLang.Equation
