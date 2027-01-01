/-! The equivalence induced by an observation and its faithful quotient.
All setoids are explicit: a carrier may have several observation languages. -/
namespace Yuta.Information
variable {X M N Y I : Type}

theorem mk_iff (e : Setoid X) {x y : X} :
    Quotient.mk e x = Quotient.mk e y ↔ e.r x y :=
  ⟨Quotient.exact, Quotient.sound (s := e)⟩

/-- Distinctions required of a representation. -/
def Keeps (send : X → M) (see : X → Y) := ∀ x y, send x = send y → see x = see y

def indist (see : X → Y) : Setoid X :=
  ⟨fun x y => see x = see y,⟨fun _ => rfl,Eq.symm,Eq.trans⟩⟩

theorem indist_eq (e : Setoid X) (see : X → Y)
    (h : ∀ x y, e.r x y ↔ see x = see y) : e = indist see := by
  cases e with
  | mk r hr =>
    have eq : r = fun x y => see x = see y := funext fun x => funext fun y => propext (h x y)
    cases eq
    rfl

def minimal (see : X → Y) (x : X) : Quotient (indist see) := Quotient.mk _ x

theorem minimal_iff (see : X → Y) (x y : X) : minimal see x = minimal see y ↔ see x = see y :=
  mk_iff (indist see)

def readClass (see : X → Y) : Quotient (indist see) → Y :=
  Quotient.lift see (fun _ _ h => h)

theorem faithful (see : X → Y) {x y : Quotient (indist see)} :
    readClass see x = readClass see y ↔ x = y :=
  ⟨Quotient.inductionOn₂ x y fun _ _ h => Quotient.sound h, congrArg _⟩

/-- A function on classes is determined by its answers on representatives. -/
theorem unique {e : Setoid X} {f g : Quotient e → Y}
    (h : ∀ x, f (Quotient.mk e x) = g (Quotient.mk e x)) : f = g :=
  funext fun q => Quotient.inductionOn q h

/-- A single decision per message must be legal for every input sending it. -/
def Uniform (send : X → M) (allow : X → Y → Prop) :=
  ∃ read : M → Y, ∀ x, allow x (read (send x))

theorem uniform_iff (send : X → M) (allow : X → Y → Prop) :
    Uniform send allow ↔ ∀ m, ∃ y, ∀ x, send x = m → allow x y := by
  constructor
  · rintro ⟨f,h⟩ m
    exact ⟨f m,fun x e => e ▸ h x⟩
  · intro h
    exact ⟨fun m => (h m).choose,fun x => (h _).choose_spec x rfl⟩

def Factors (see : X → Y) (send : X → M) :=
  Uniform send fun x y => y = see x

theorem Factors.keeps {see : X → Y} {send : X → M} (h : Factors see send) :
    Keeps send see := by
  obtain ⟨read,ok⟩ := h
  intro x y e
  exact (ok x).symm.trans ((congrArg read e).trans (ok y))

/-- Quotient decoding is constructive, even with empty answer types. -/
theorem lift_iff (e : Setoid X) (see : X → Y) :
    Factors see (Quotient.mk e) ↔ ∀ x y, e.r x y → see x = see y :=
  ⟨fun h x y r => h.keeps x y (Quotient.sound r),
   fun h => ⟨Quotient.lift see h, fun _ => rfl⟩⟩

theorem quotient_iff (send : X → M) (see : X → Y) :
    Factors see (minimal send) ↔ Keeps send see :=
  lift_iff (indist send) see

abbrev Image (send : X → M) := {m : M // ∃ x, send x = m}
def emit (send : X → M) (x : X) : Image send := ⟨send x,x,rfl⟩

theorem decode_iff (send : X → M) (see : X → Y) :
    Factors see (emit send) ↔ Keeps send see := by
  constructor
  · exact fun h x y e => h.keeps x y (Subtype.ext e)
  · intro h
    exact ⟨fun m => see (Classical.choose m.property),
      fun x => h _ x (Classical.choose_spec (emit send x).property)⟩

/-- Unreachable messages need an answer too. A fallback function is
strictly weaker than an inhabited answer type when the message type is empty. -/
theorem factors_iff (send : X → M) (see : X → Y) :
    Factors see send ↔ Keeps send see ∧ Nonempty (M → Y) := by
  refine ⟨fun h => ⟨h.keeps, by obtain ⟨f,_⟩ := h; exact ⟨f⟩⟩, ?_⟩
  rintro ⟨h,⟨fallback⟩⟩
  apply (uniform_iff _ _).mpr
  intro m
  by_cases e : ∃ x, send x = m
  · obtain ⟨z,hz⟩ := e
    exact ⟨see z,fun x hx => h z x (hz.trans hx.symm)⟩
  · exact ⟨fallback m,fun x hx => (e ⟨x,hx⟩).elim⟩

theorem total_iff [Nonempty Y] (send : X → M) (see : X → Y) :
    Factors see send ↔ Keeps send see :=
  (factors_iff ..).trans (and_iff_left inferInstance)

/-- A separate decoder may be chosen for each query. -/
theorem indexed_iff [Nonempty Y] (send : I → X → M) (see : I → X → Y) :
    (∃ read : I → M → Y, ∀ i x, read i (send i x) = see i x) ↔
    ∀ i, Keeps (send i) (see i) :=
  Classical.skolem.symm.trans (forall_congr' fun i => total_iff (send i) (see i))

theorem empty_answer :
    Keeps (fun _ : Empty => ()) (@id Empty) ∧ ¬ Factors (@id Empty) (fun _ => ()) := by
  constructor
  · intro x; cases x
  · rintro ⟨f,_⟩; exact (f ()).elim

-- The same empty answer type works on the quotient of reachable inputs.
theorem empty_quotient : Factors (@id Empty) (minimal (fun _ : Empty => ())) :=
  (quotient_iff ..).mpr empty_answer.1

theorem trans {a : X → M} {b : X → N} {c : X → Y}
    (ab : Keeps a b) (bc : Keeps b c) : Keeps a c :=
  fun x y e => bc x y (ab x y e)

theorem together (send : X → M) (observe : I → X → Y) :
    Keeps send (fun x i => observe i x) ↔ ∀ i, Keeps send (observe i) :=
  ⟨fun h i x y e => congrFun (h x y e) i,fun h x y e => funext fun i => h i x y e⟩

/-! ## Predicate observations

A message answers a question when some input sending it satisfies the
predicate. This gives false on unreachable messages. No representative
of a message and no decision procedure for the predicate are needed. -/

private def answer (send : X → M) (P : X → Prop) (m : M) :=
  ∃ x, send x = m ∧ P x

private theorem answer_iff (send : X → M) (P : X → Prop)
    (agrees : ∀ x y, send x = send y → (P x ↔ P y)) (y : X) :
    answer send P (send y) ↔ P y :=
  ⟨fun ⟨x,e,p⟩ => (agrees x y e).mp p, fun p => ⟨y,rfl,p⟩⟩

/-- Predicate-valued factorization on all observations. No choice of a
representative is needed, even for unreachable observations. -/
theorem factor (see : X → M) (P : X → Prop) :
    (∃ R : M → Prop, ∀ x, R (see x) ↔ P x) ↔
    ∀ x y, see x = see y → (P x ↔ P y) := by
  constructor
  · rintro ⟨R,h⟩ x y e
    exact (h x).symm.trans (e.symm ▸ h y : R (see x) ↔ P y)
  · exact fun h => ⟨answer see P, answer_iff see P h⟩

/-- A separate answer for each question exists exactly when equal
observations agree on every question. No choice of a joint decoder is needed. -/
theorem factorFamily (see : X → M) (ask : I → X → Prop) :
    (∀ i, ∃ answer : M → Prop, ∀ x, answer (see x) ↔ ask i x) ↔
    ∀ x y, see x = see y → ∀ i, ask i x ↔ ask i y := by
  constructor
  · exact fun answers x y e i => (factor see (ask i)).mp (answers i) x y e
  · exact fun agrees i => (factor see (ask i)).mpr fun x y e => agrees x y e i

/-- Answering each question separately preserves the entire truth profile. -/
theorem answers_iff (send : X → M) (ask : I → X → Prop) :
    (∀ i, ∃ test : M → Prop, ∀ x, test (send x) ↔ ask i x) ↔
      Keeps send (fun x i => ask i x) := by
  rw [factorFamily]
  simp only [Keeps,funext_iff,eq_iff_iff]

/-- Decode the whole truth profile without choosing representatives. -/
theorem profile_iff (send : X → M) (profile : X → I → Prop) :
    Factors profile send ↔ Keeps send profile := by
  refine ⟨Factors.keeps, fun keeps => ⟨fun m i => answer send (fun x => profile x i) m, ?_⟩⟩
  intro x
  exact funext fun i => propext (answer_iff send (fun y => profile y i)
    (fun y z e => Iff.of_eq (congrFun (keeps y z e) i)) x)

/-- The result of a second stage must be independent of the first stage's
representative. This equivalence needs no inhabitant of the answer type. -/
theorem staged (send : X → M) (next : M → N) (see : X → Y) :
    Keeps (next ∘ send) see ↔ ∃ read : Image send → Y,
      (∀ x, read (emit send x) = see x) ∧ Keeps (fun m : Image send => next m.val) read := by
  constructor
  · intro h
    obtain ⟨r,hr⟩ := (decode_iff send see).mpr (fun x y e => h x y (congrArg next e))
    refine ⟨r,hr,?_⟩
    rintro ⟨_,x,rfl⟩ ⟨_,y,rfl⟩ eq
    exact (hr x).trans ((h x y eq).trans (hr y).symm)
  · rintro ⟨r,hr,k⟩ x y e
    exact (hr x).symm.trans ((k (emit send x) (emit send y) e).trans (hr y))

/-- A result modulo an equivalence descends to input classes precisely
when equivalent inputs have equivalent results. -/
theorem map_iff (src : Setoid X) (dst : Setoid Y) (f : X → Y) :
    Factors (fun x => Quotient.mk dst (f x)) (Quotient.mk src) ↔
      ∀ x y, src.r x y → dst.r (f x) (f y) := by
  rw [lift_iff]
  exact forall_congr' fun _ => forall_congr' fun _ => imp_congr_right fun _ => mk_iff dst

/-- The quotient is least among sufficient observations. Mapping classes
to classes needs neither a representative nor an answer for unreachable codes. -/
theorem leastQuotient (send : X → M) (see : X → Y) :
    Keeps send see ↔ Factors (minimal see) (minimal send) :=
  (map_iff (indist send) (indist see) id).symm

theorem least (send : X → M) (see : X → Y) :
    Keeps send see ↔ Factors (minimal see) (emit send) := by
  rw [leastQuotient send see, quotient_iff, decode_iff]

end Yuta.Information
