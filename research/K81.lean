import research.K80

namespace Research.K81
open K76 OpenBoundary
variable {I B C : Type} {J : Interface I} {K : Interface B} {L : Interface C}
  {ρ : I → B} {τ : B → C} {i : I} {V U S : I → Type} {T : B → Type}

-- The lower program may reach any private index internally. At a public
-- return it supplies both the public index and a value of the right fibre.
inductive Out (ρ : I → B) (V : I → Type) : B → Type where
  | back (i : I) (v : V i) : Out ρ V (ρ i)

abbrev Impl (J : Interface I) (K : Interface B) (ρ : I → B) :=
  ∀ {i} (c : J.Cmd i), Comp K (Out ρ (Answer J c)) (ρ i)

def enter (k : ∀ i, V i → Comp K T (ρ i)) : ∀ b, Out ρ V b → Comp K T b
  | _,.back i v => k i v

def resumeAt {c : J.Cmd i} (k : ∀ r : J.Reply c, Comp K T (ρ (J.next c r))) :
    ∀ b, Out ρ (Answer J c) b → Comp K T b
  | _,.back _ (.done r) => k r

def lower {i : I} (f : Impl J K ρ) : Comp J V i → Comp K (Out ρ V) (ρ i)
  | .ret v => .ret (.back _ v)
  | .ask c k => K76.bind (f c) (resumeAt (ρ := ρ) (J := J) (c := c) (fun r => lower f (k r)))

theorem lowerBind (f : Impl J K ρ) (x : Comp J V i) (k : ∀ j, V j → Comp J U j) :
    lower f (K76.bind x k) =
      K76.bind (lower f x) (enter (ρ := ρ) (fun j v => lower f (k j v))) := by
  induction x with
  | ret => rfl
  | ask c k ih =>
    simp only [K76.bind,lower,bindAssoc]
    apply congrArg (K76.bind (f c))
    funext b ans
    cases ans with
    | back j a => cases a with | done r => exact ih r

-- A relational boundary only constrains the lower state at entry/exit.
abbrev RelAt (ρ : I → B) (S : I → Type) (T : B → Type) :=
  ∀ i, S i → T (ρ i) → Prop
def Implements (R : RelAt ρ S T) (d : Rule J S) (e : Rule K T) (f : Impl J K ρ) :=
  ∀ i (c : J.Cmd i) s t, R i s t →
    ∀ (P : (r : J.Reply c) → S (J.next c r) → Prop)
      (Q : Post (Out ρ (Answer J c)) T),
    (∀ r u v, R _ u v → P r u → Q _ (.back _ (.done r)) v) →
    d c s P → wpOf e Q (f c) t

theorem lift {R : RelAt ρ S T} {d : Rule J S} {e : Rule K T} {f : Impl J K ρ}
    (op : Implements R d e f) (p : Comp J V i) (P : Post V S) (Q : Post (Out ρ V) T)
    (out : ∀ j x s t, R j s t → P j x s → Q _ (.back j x) t) (rel : R i s t) :
    wpOf d P p s → wpOf e Q (lower f p) t := by
  induction p with
  | ret x => exact out _ x _ _ rel
  | ask c k ih =>
    rw [lower,sequencing]
    exact op _ c s t rel (fun r => wpOf d P (k r)) _ (fun r u v h => ih r h)

-- Composition removes only the intermediate witness, not the public tag.
def flatten : ∀ b, Out τ (Out ρ V) b → Out (τ ∘ ρ) V b
  | _,.back _ (.back j v) => .back j v

def chain (f : Impl J K ρ) (g : Impl K L τ) : Impl J L (τ ∘ ρ) :=
  fun c => K76.bind (J := L) (V := Out τ (Out ρ (Answer J c))) (lower g (f c))
    (fun j v => .ret (flatten (τ := τ) (ρ := ρ) j v))

theorem lowerChain (f : Impl J K ρ) (g : Impl K L τ) (p : Comp J V i) :
    lower (chain f g) p =
      K76.bind (lower g (lower f p)) (fun j v => .ret (flatten j v)) := by
  induction p with
  | ret => rfl
  | ask c k ih =>
    rw [lower,lower,lowerBind]
    unfold chain
    rw [bindAssoc,bindAssoc]
    apply congrArg (K76.bind (lower g (f c)))
    funext j ans
    cases ans with
    | back _ v =>
      cases v with
      | back _ a => cases a with | done r => exact ih r

end Research.K81

namespace Research.K81
open K76 OpenBoundary
variable {I B C : Type} {J : Interface I} {K : Interface B} {L : Interface C}
  {ρ : I → B} {τ : B → C} {S : I → Type} {T : B → Type} {U : C → Type}

def through (R : RelAt ρ S T) (F : RelAt τ T U) : RelAt (τ ∘ ρ) S U :=
  fun i s u => ∃ t, R i s t ∧ F _ t u

def image {i} {c : J.Cmd i} (R : RelAt ρ S T)
    (P : ∀ r : J.Reply c, S (J.next c r) → Prop) : Post (Out ρ (Answer J c)) T
  | _,.back _ (.done r),t => ∃ s, R _ s t ∧ P r s

theorem compose {R : RelAt ρ S T} {F : RelAt τ T U}
    {d : Rule J S} {e : Rule K T} {z : Rule L U} {f : Impl J K ρ} {g : Impl K L τ}
    (a : Implements R d e f) (b : Implements F e z g) :
    Implements (through R F) d z (chain f g) := by
  rintro i c s u ⟨t,st,tu⟩ P Q post pre
  unfold chain
  rw [sequencing]
  refine lift b (f c) (image (J := J) (c := c) R P) _ ?_ tu
    (a _ c s t st P _ (fun _ _ _ h v => ⟨_,h,v⟩) pre)
  intro j ans t' u' rel accepted
  cases ans with
  | back _ v =>
    cases v with
    | done r =>
      obtain ⟨s',rs,ok⟩ := accepted
      exact post r s' u' ⟨t',rs,rel⟩ ok

end Research.K81
