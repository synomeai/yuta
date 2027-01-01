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

-- Reading just observes the state. Physical and logical traces use the same fold.
def reads {S : Type} (observe : S → A) (advance : S → Op A → S) (s : S) :
    List (Op A) → List A
  | [] => []
  | .read :: os => observe s :: reads observe advance s os
  | o :: os => reads observe advance (advance s o) os

-- Reading now, after publication, and after each possible write suffices.
theorem trace (s : State A B) (a : A) :
    (∀ os, reads (fun q => value dec q.live) (applyOp enc dec) s os = reads id logical a os) ↔
    Function.LeftInverse dec enc ∧ valid dec s a := by
  constructor
  · intro h
    refine ⟨fun x => (List.cons.inj (h [.write x,.read])).1,
      (List.cons.inj (h [.read])).1, ?_⟩
    intro b hb
    simpa [reads,applyOp,hb,value,logical] using h [.publish,.read]
  · rintro ⟨law,h⟩ os
    induction os generalizing s a with
    | nil => rfl
    | cons o os ih =>
      have t := ih _ _ (step enc dec law o h)
      cases o <;> simp only [reads,t,h.1,id_eq,ih _ _ h]

theorem resume (s : State A B) :
    applyOp enc dec (applyOp enc dec (applyOp enc dec s .crash) .prepare) .publish =
    ⟨.fresh (enc (value dec s.live)),none⟩ := rfl

-- Retrying needs only stability of the encoded value, even for a lossy codec.
theorem retryIdempotent :
    let recover := fun x => applyOp enc dec (applyOp enc dec (applyOp enc dec x .crash) .prepare) .publish
    (∀ s, recover (recover s) = recover s) ↔ ∀ a, enc (dec (enc a)) = enc a := by
  intro recover
  constructor
  · intro h a
    exact Record.fresh.inj (congrArg State.live (h ⟨.old a,none⟩))
  · intro h s
    simp [recover,resume,value,h]
end Recovery.Store

/-! The two faults that break `trace`. -/
namespace Recovery.Store.Faults
-- One bit. The new format stores the negation.
def enc : Bool → Bool := not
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

#guard reads (fun s => value enc s.live) tornTag init [.prepare,.crash,.read] == [true]
#guard reads id logical false [Op.prepare,.crash,.read] == [false]
#guard reads (fun s => value enc s.live) staleCopy init [.prepare,.write true,.publish,.read] == [false]
#guard reads id logical false [Op.prepare,.write true,.publish,.read] == [true]
end Recovery.Store.Faults
