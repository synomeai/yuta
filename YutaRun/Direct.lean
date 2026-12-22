import YutaRun.Binary

/-! B2.3b: first-order, strictly positive declarations with zero or one
parameter. The only recursive reference is a linear, immediate child. -/
namespace YutaRun.Direct
open YutaCore Meaning
open Binary (lin reuse arrow)

inductive Field where
  | param | child
  deriving DecidableEq, Repr

structure Shape where
  parameter : Bool
  rows : List (List Field)
  deriving Repr

def Shape.valid (d : Shape) : Bool :=
  d.rows.any (fun row => !row.contains .child) &&
    (d.parameter || d.rows.all (fun row => !row.contains .param))

-- Requiring a base row is a policy for this inhabited-data fragment.
-- Strict positivity follows from the field grammar, independently of this check.
structure Decl where
  shape : Shape
  valid : shape.valid = true

def check (d : Shape) : E Decl :=
  if h : d.valid then .ok ⟨d,h⟩ else .error "no base row or unbound parameter"

abbrev Tag (d : Decl) := Fin d.shape.rows.length
def row (d : Decl) (j : Tag d) := d.shape.rows.get j

-- Every prefix which has received a field is one-shot, even when the
-- remaining fields are shareable. The constructor itself may be reused.
def fieldsTy (a self : Term n) : List Field → Term n
  | [] => self
  | b::bs => .pi .once lin (if b == .child then self else a) (wk (fieldsTy a self bs))

def familyTy (d : Decl) : Term n :=
  if d.shape.parameter then arrow .index (.univ 0) (.univ 0) else .univ 0

def instanceTy (d : Decl) (f a : Term n) :=
  if d.shape.parameter then Term.app f a else f

def ctorTy (d : Decl) (f : Term n) (j : Tag d) : Term n :=
  -- Nullary families use a fixed erased trigger to produce a fresh value.
  .pi .many .index (.univ (if d.shape.parameter then 0 else 1))
    (fieldsTy (.var 0) (instanceTy d (wk f) (.var 0)) (row d j))

theorem fieldsSub (a f : Term n) (fs : List Field) (σ : Sub n m) :
    sub σ (fieldsTy a f fs) = fieldsTy (sub σ a) (sub σ f) fs := by
  induction fs with
  | nil => rfl
  | cons b bs ih => cases b <;> simp [fieldsTy,sub,sub_wk,ih]

theorem ctorSub (d : Decl) (j : Tag d) (f : Term n) (σ : Sub n m) :
    sub σ (ctorTy d f j) = ctorTy d (sub σ f) j := by
  unfold ctorTy
  simp only [sub,fieldsSub,instanceTy]
  split <;> simp only [sub,sub_wk] <;> rfl

def lams : Nat → Code → Code
  | 0,c => c
  | k+1,c => .lam true (lams k c)

-- Scott selector. Each handler is forced with one erased argument, then
-- receives fields in declaration order. The captured list is newest first.
def selector (d : Decl) (j : Tag d) : Code :=
  let count := d.shape.rows.length
  let start := Code.app (.slot (count - 1 - j.val)) .absent
  let args := (List.range (row d j).length).reverse
  lams (count-1) (args.foldl (fun c i => .app c (.slot (count+i))) start)

def node (d : Decl) (j : Tag d) (xs : List Value) :=
  Value.closure true (selector d j) (xs.reverse ++ [.absent])

def maker (d : Decl) (j : Tag d) : Value :=
  .closure false (lams (row d j).length (.lam true (selector d j))) []

-- A parameter interpretation can impose an application-specific invariant.
-- Only direct children participate in the recursive premise.
inductive Built (d : Decl) (P : Value → Prop) : Value → Prop where
  | make (j : Tag d) (xs : List Value)
      (arity : xs.length = (row d j).length)
      (payload : ∀ x, (.param,x) ∈ (row d j).zip xs → P x ∧ live x = true)
      (kids : ∀ x, (.child,x) ∈ (row d j).zip xs → Built d P x) :
      Built d P (node d j xs)

theorem smaller (d : Decl) (j : Tag d) (xs : List Value) {x : Value}
    (h : (Field.child,x) ∈ (row d j).zip xs) : sizeOf x < sizeOf (node d j xs) := by
  have mem : x ∈ xs := List.of_mem_zip h |>.2
  have cap : x ∈ xs.reverse ++ [.absent] := List.mem_append_left _ (List.mem_reverse.mpr mem)
  have lt := List.sizeOf_lt_of_mem cap
  unfold node
  simp only [Value.closure.sizeOf_spec]
  omega

theorem Built.liveValue {d P x} (h : Built d P x) : live x = true := by cases h; rfl

-- Multiple declarations share one scope. Equal shapes still get fresh heads.
def addRows (d : Decl) (g : Ctx n) :
    (k : Nat) → k ≤ d.shape.rows.length → Ctx (n+1+k)
  | 0,_ => .bind g .index (familyTy d)
  | k+1,h =>
    let j : Tag d := ⟨d.shape.rows.length - 1 - k,by omega⟩
    .bind (addRows d g k (by omega)) reuse (ctorTy d (.var ⟨k,by change k < n+1+k; omega⟩) j)

def width : List Decl → Nat
  | [] => 0
  | d::ds => width ds + 1 + d.shape.rows.length

def scope : (ds : List Decl) → Ctx (width ds)
  | [] => .nil
  | d::ds => addRows d (scope ds) _ (Nat.le_refl _)

def frame : List Decl → List Value
  | [] => []
  | d::ds => (List.finRange d.shape.rows.length).map (maker d) ++ .absent :: frame ds

theorem frameSize (ds : List Decl) : (frame ds).length = width ds := by
  induction ds <;> simp [frame,width, *] <;> omega

structure Ops (d : Decl) (n : Nat) where
  head : Fin n
  ctor : Tag d → Fin n

def top (d : Decl) (ds : List Decl) : Ops d (width (d::ds)) :=
  ⟨⟨d.shape.rows.length,by rw [width]; omega⟩,
    fun j => ⟨j.val,by rw [width]; have := j.isLt; omega⟩⟩

def Ops.shift (o : Ops d n) (ρ : Ren n m) : Ops d m := ⟨ρ o.head,ρ ∘ o.ctor⟩
def Ops.up (o : Ops d n) := o.shift Fin.succ
def Ops.weaken (o : Ops d (width ds)) (e : Decl) : Ops d (width (e::ds)) :=
  o.shift (fun i => ⟨i.val+1+e.shape.rows.length,by rw [width]; omega⟩)

def Ops.ty (o : Ops d n) (a : Term n) := instanceTy d (.var o.head) a
def Ops.start (o : Ops d n) (j : Tag d) (a : Term n) : Term n :=
  .app (.var (o.ctor j)) (if d.shape.parameter then a else .univ 0)
def Ops.make (o : Ops d n) (j : Tag d) (a : Term n) (args : List (Term n)) :=
  args.foldl Term.app (o.start j a)

theorem installed (d : Decl) (ds : List Decl) (j : Tag d) :
    Runs (frame (d::ds)) (.slot ((top d ds).ctor j).val) (maker d j) := by
  apply Runs.slot _ rfl
  change (frame (d::ds))[j.val]? = _
  rw [frame,List.getElem?_append_left (by simp)]
  simp [j.isLt]

structure Program (ds : List Decl) (t a : Term (width ds)) where
  plan : Plan (width ds)
  checked : Accepted (scope ds) t a plan
  code : Code
  emitted : emit plan = some code

def compile (fuel : Nat) (ds : List Decl) (t a : Term (width ds)) :
    E (Program ds t a) := do
  let p ← (YutaCheck.certify fuel (scope ds) t a).mapError reprStr
  match h : emit p.val with
  | some c => return ⟨p.val,p.property,c,h⟩
  | none => throw "no runtime projection"

def Program.run {ds : List Decl} {t a : Term (width ds)} (p : Program ds t a) (fuel : Nat) :=
  eval fuel (frame ds) p.code

inductive Arguments (g : List Value) : List Code → List Value → Prop where
  | nil : Arguments g [] []
  | cons : Runs g c v → live v = true → Arguments g cs vs → Arguments g (c::cs) (v::vs)

private theorem strict {g cs vs} (h : Arguments g cs vs) (body : Code)
    {f cap} (r : Runs g f (.closure true (lams vs.length body) cap)) :
    Runs g (cs.foldl Code.app f) (.closure true body (vs.reverse ++ cap)) := by
  induction h generalizing f cap with
  | nil => exact r
  | @cons c v cs vs a on _ ih =>
    have next : Runs g (.app f c) (.closure true (lams vs.length body) (v::cap)) :=
      .app r a on .lam
    simpa using ih next

theorem construct {g f cs vs} {d : Decl} {j : Tag d}
    (op : Runs g f (maker d j)) (args : Arguments g cs vs)
    (arity : vs.length = (row d j).length) :
    Runs g (cs.foldl Code.app (.app f .absent)) (node d j vs) := by
  have e : ∀ k, lams k (.lam true (selector d j)) =
      .lam true (lams k (selector d j)) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => simp only [lams,ih]
  unfold maker at op
  rw [e,← arity] at op
  exact strict args (selector d j) (.app op .absent rfl .lam)

theorem introduced {g f cs vs P} {d : Decl} {j : Tag d}
    (op : Runs g f (maker d j)) (args : Arguments g cs vs)
    (arity : vs.length = (row d j).length)
    (fields : ∀ x, (.param,x) ∈ (row d j).zip vs → P x ∧ live x = true)
    (children : ∀ x, (.child,x) ∈ (row d j).zip vs → Built d P x) :
    ∃ v, Built d P v ∧ ∃ fuel, ∀ k ≥ fuel, eval k g (cs.foldl Code.app (.app f .absent)) = .ok v :=
  ⟨_,.make j vs arity fields children,(construct op args arity).eventually⟩

-- The predecessor relation is on the real VM values, not a trusted
-- user-supplied height. The parameter values are not recursive premises.
def Child (d : Decl) (x v : Value) :=
  ∃ j xs, v = node d j xs ∧ (.child,x) ∈ (row d j).zip xs

theorem decreases {d x v} (edge : Child d x v) : sizeOf x < sizeOf v := by
  obtain ⟨j,xs,rfl,h⟩ := edge
  exact smaller d j xs h

theorem wellFounded (d : Decl) : WellFounded (Child d) :=
  Subrelation.wf (fun h => decreases h) (measure (fun v : Value => sizeOf v)).wf

private def headSlot : Code → Nat
  | .slot i => i
  | .lam _ b => headSlot b
  | .app f _ => headSlot f
  | _ => 0

private theorem tagOf (d : Decl) (j : Tag d) :
    headSlot (selector d j) = d.shape.rows.length - 1 - j.val := by
  have binders (k : Nat) (c : Code) : headSlot (lams k c) = headSlot c := by
    induction k <;> simp [lams,headSlot, *]
  have spine (xs : List Nat) (c : Code) :
      headSlot (xs.foldl (fun f i => .app f (.slot (d.shape.rows.length+i))) c) = headSlot c := by
    induction xs generalizing c with
    | nil => rfl
    | cons i xs ih => rw [List.foldl_cons,ih]; rfl
  unfold selector
  rw [binders,spine]
  rfl

theorem injective {d : Decl} {j k : Tag d} {xs ys : List Value}
    (e : node d j xs = node d k ys) : j = k ∧ xs = ys := by
  obtain ⟨_,code,cap⟩ := Value.closure.inj e
  have h := congrArg headSlot code
  rw [tagOf,tagOf] at h
  have a := j.isLt
  have b := k.isLt
  exact ⟨Fin.ext (by omega),by simpa using congrArg List.reverse (List.append_cancel_right cap)⟩

theorem Built.child {d P x v} (h : Built d P v) (edge : Child d x v) : Built d P x := by
  obtain ⟨k,ys,hk,hx⟩ := edge
  cases h with
  | make j xs _ _ kids =>
    obtain ⟨rfl,rfl⟩ := injective hk
    exact kids x hx

-- A plan for an already supplied constructor with all its linear fields.
def applyFields (p : Plan n) (ps : List (Plan n)) :=
  ps.foldl (Plan.app lin) (.app .index p .missing)

private theorem emitSpine (ps : List (Plan n)) {p : Plan n} {f cs}
    (op : emit p = some f) (args : ps.mapM emit = some cs) :
    emit (ps.foldl (Plan.app lin) p) = some (cs.foldl Code.app f) := by
  induction ps generalizing p f cs with
  | nil => simp at args; subst cs; exact op
  | cons a ps ih =>
    cases e : emit a with
    | none => simp [List.mapM_cons,e] at args
    | some c =>
      cases r : ps.mapM emit with
      | none => simp [List.mapM_cons,e,r] at args
      | some rest =>
        simp [List.mapM_cons,e,r] at args
        subst cs
        apply ih _ r
        simp [emit,op,e,Mode.live]

theorem emits {p : Plan n} {ps : List (Plan n)} {f cs}
    (op : emit p = some f) (args : ps.mapM emit = some cs) :
    emit (applyFields p ps) = some (cs.foldl Code.app (.app f .absent)) :=
  emitSpine ps (by simp [emit,op,Mode.live]) args

-- Use the actual code selected by certify/emit. A plan equality identifies
-- the introduction fragment; arbitrary foreign calls need their own proof.
theorem Program.built {ds : List Decl} {t a : Term (width ds)}
    (prog : Program ds t a) {op ps code cs vs P} {d : Decl} {j : Tag d}
    (shape : prog.plan = applyFields op ps)
    (funCode : emit op = some code) (fieldsCode : ps.mapM emit = some cs)
    (ctor : Runs (frame ds) code (maker d j)) (args : Arguments (frame ds) cs vs)
    (arity : vs.length = (row d j).length)
    (fields : ∀ x, (.param,x) ∈ (row d j).zip vs → P x ∧ live x = true)
    (children : ∀ x, (.child,x) ∈ (row d j).zip vs → Built d P x) :
    ∃ v, Built d P v ∧ ∃ fuel, ∀ k ≥ fuel, prog.run k = .ok v := by
  have e := prog.emitted
  rw [shape,emits funCode fieldsCode] at e
  unfold Program.run
  rw [← Option.some.inj e]
  exact introduced ctor args arity fields children

end YutaRun.Direct
