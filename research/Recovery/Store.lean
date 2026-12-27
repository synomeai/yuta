import Init

/-! One record moves from an old format to a new one while it is read, written
and interrupted. A crash loses the staged copy only. Publication is atomic,
there is one record, and operations are sequential: these are assumptions.
From YutaF21.lean (tag archive/before-proof-cleanup). -/
namespace Recovery.Store
variable {A B : Type}

inductive Record (A B : Type) where
  | old (v : A)
  | fresh (b : B)
structure State (A B : Type) where
  live : Record A B
  staged : Option B
inductive Op (A : Type) where
  | read | write (a : A) | prepare | publish | crash

def value (dec : B → A) : Record A B → A
  | .old a => a
  | .fresh b => dec b

def valid (dec : B → A) (s : State A B) (a : A) :=
  value dec s.live = a ∧ ∀ b, s.staged = some b → dec b = a

-- Acknowledged writes invalidate any pending copy. Publication is atomic.
def applyOp (enc : A → B) (dec : B → A) (s : State A B) : Op A → State A B
  | .read => s
  | .write a => ⟨.fresh (enc a), none⟩
  | .prepare => ⟨s.live,some (enc (value dec s.live))⟩
  | .publish => match s.staged with
    | none => s
    | some b => ⟨.fresh b,none⟩
  | .crash => ⟨s.live,none⟩

def logical (a : A) : Op A → A
  | .write x => x
  | _ => a

variable (enc : A → B) (dec : B → A)
theorem step (law : ∀ a, dec (enc a) = a) (o : Op A) {s : State A B} {a : A}
    (h : valid dec s a) : valid dec (applyOp enc dec s o) (logical a o) := by
  cases o with
  | read => exact h
  | write x => exact ⟨law x,by simp [applyOp]⟩
  | crash => exact ⟨h.1,by simp [applyOp]⟩
  | prepare => simp [valid,applyOp,logical,law,h.1]
  | publish =>
    cases e : s.staged with
    | none => simpa [applyOp,e,logical] using h
    | some b => simp [valid,applyOp,e,logical,value,h.2 b e]

def readsFrom (s : State A B) : List (Op A) → List A
  | [] => []
  | o :: os =>
    let rest := readsFrom (applyOp enc dec s o) os
    match o with
    | .read => value dec s.live :: rest
    | _ => rest

def expected (a : A) : List (Op A) → List A
  | [] => []
  | o :: os =>
    let rest := expected (logical a o) os
    match o with
    | .read => a :: rest
    | _ => rest

theorem trace (law : ∀ a, dec (enc a) = a) (os : List (Op A))
    {s : State A B} {a : A} (h : valid dec s a) :
    readsFrom enc dec s os = expected a os := by
  induction os generalizing s a with
  | nil => rfl
  | cons o os ih =>
    have t := ih (step enc dec law o h)
    cases o <;> simp only [readsFrom,expected,t,h.1]

theorem resume (s : State A B) :
    applyOp enc dec (applyOp enc dec (applyOp enc dec s .crash) .prepare) .publish =
    ⟨.fresh (enc (value dec s.live)),none⟩ := rfl

theorem retryIdempotent (law : ∀ a, dec (enc a) = a) (s : State A B) :
    let recover := fun x => applyOp enc dec (applyOp enc dec (applyOp enc dec x .crash) .prepare) .publish
    recover (recover s) = recover s := by
  simp [resume,value,law]
end Recovery.Store

/-! The two faults that break `trace`, as recorded in
research/foundations/notes/yuta_f21.md. -/
namespace Recovery.Store.Faults
-- One bit. The new format stores the negation.
def enc : Bool → Bool := not
def run (op : State Bool Bool → Op Bool → State Bool Bool) (s : State Bool Bool) :
    List (Op Bool) → List Bool
  | [] => []
  | .read :: os => value enc s.live :: run op s os
  | o :: os => run op (op s o) os
def init : State Bool Bool := ⟨.old false,none⟩

-- A crash writes the new tag without the new payload.
def tornTag (s : State Bool Bool) : Op Bool → State Bool Bool
  | .crash => match s.live, s.staged with
    | .old a, some _ => ⟨.fresh a,none⟩
    | _, _ => ⟨s.live,none⟩
  | o => applyOp enc enc s o
-- A write keeps the copy staged before it.
def staleCopy (s : State Bool Bool) : Op Bool → State Bool Bool
  | .write a => ⟨.fresh (enc a),s.staged⟩
  | o => applyOp enc enc s o

#guard run tornTag init [.prepare,.crash,.read] == [true]
#guard expected false [Op.prepare,.crash,.read] == [false]
#guard run staleCopy init [.prepare,.write true,.publish,.read] == [false]
#guard expected false [Op.prepare,.write true,.publish,.read] == [true]
end Recovery.Store.Faults
