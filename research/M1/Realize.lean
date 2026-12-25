import research.M1.Scopes
import research.M1.AuditSound
import research.M1.Admission
namespace M1.Total
open UK2 UK3
open YutaUsage (Fits Mode)

-- The data field is executable. Its contract relates each output to the rule.
structure Real {α : Type} (r : Rule α) where
  run : Option α
  iff_run : ∀ x, run = some x ↔ r x

namespace Real
variable {α β : Type} {p : Rule α} {q : α → Rule β}

def done (x : α) : Real (yields x) := ⟨some x,by simp [yields]⟩
def lookup (x : Option α) : Real (found x) := ⟨x,fun _ => Iff.rfl⟩
def fail : Real (reject (α := α)) := ⟨none,by simp [reject]⟩
def impossible (h : ∀ x, ¬ p x) : Real p := ⟨none,by simp [h]⟩

def seq (a : Real p) (b : ∀ x, Real (q x)) : Real (thenR p q) :=
  ⟨a.run.bind fun x => (b x).run,by
    intro y
    simp only [Option.bind_eq_some_iff,iff_run,thenR]⟩

def guardR {c : Prop} (test : Decidable c) (b : Unit → Real p) : Real (require c p) := by
  cases test with
  | isTrue h => exact ⟨(b ()).run,by simp [require,h,iff_run]⟩
  | isFalse h => exact impossible fun _ v => h v.1

def satisfies {test : α → Prop} (a : Real p) (dec : ∀ x, Decidable (test x)) :
    Decidable (∃ x, p x ∧ test x) := by
  cases e : a.run with
  | none => exact .isFalse fun ⟨_,h,_⟩ => by rw [(a.iff_run _).mpr h] at e; contradiction
  | some u =>
    cases dec u with
    | isTrue h => exact .isTrue ⟨u,(a.iff_run _).mp e,h⟩
    | isFalse h =>
      apply isFalse
      rintro ⟨v,j,b⟩
      cases Option.some.inj (e.symm.trans ((a.iff_run _).mpr j))
      exact h b

def existsR (a : Real p) : Decidable (∃ x, p x) := by
  cases e : a.run with
  | some x => exact .isTrue ⟨x,(a.iff_run x).mp e⟩
  | none => exact .isFalse fun ⟨x,h⟩ => by rw [(a.iff_run x).mpr h] at e; contradiction

def piR {p' : Rule Expr} (a : Real p') {f : Mode → Rule Uses} (b : ∀ x, Real (f x)) :
    Real (viaPi p' f) := by
  unfold viaPi
  refine seq a ?_
  intro x
  cases x <;> first | exact fail | exact b _

def pairR {p' : Rule Expr} (a : Real p') {f : Mode → Mode → Expr → Expr → Rule Uses}
    (b : ∀ x y s t, Real (f x y s t)) : Real (viaPair p' f) := by
  unfold viaPair
  refine seq a ?_
  intro x
  cases x <;> first | exact fail | exact b _ _ _ _

end Real
open Real
variable {d : Env}

def normalR (ok : Ready d) (g : Ctx) (a : Expr) : Real (Normal d g a) := by
  have sc := ok.schema
  cases contextOK ok.toBasis sc g with
  | isFalse h => exact impossible fun _ v => h v.1
  | isTrue w =>
    cases asSort ok.toBasis w (infer ok.toBasis sc w a) with
    | no bad => exact impossible fun _ v => bad v.2.1
    | yes l j =>
      have sn := rawSN ok.toBasis w j
      obtain ⟨r,n⟩ := reaches sn
      refine ⟨some (nf a sn),fun y => ?_⟩
      rw [Option.some.injEq]
      exact ⟨fun e => e ▸ (show Normal d g a (nf a sn) from ⟨w,⟨l,j⟩,r,stableOfSettled n⟩),
        fun h => stableUnique (r.join.symm.trans h.2.2.1.join) (stableOfSettled n) h.2.2.2⟩

def headR (ok : Ready d) (g : Ctx) (t : Expr) : Real (Head d g t) := by
  have sc := ok.schema
  cases contextOK ok.toBasis sc g with
  | isFalse h => exact impossible fun _ v => h v.1
  | isTrue w =>
    cases infer ok.toBasis sc w t with
    | no bad => exact impossible fun _ v => bad ⟨_,v.2.1⟩
    | yes a j u =>
      have sn := typeSN ok.toBasis w u
      obtain ⟨r,n⟩ := reaches sn
      have typed := j.conv (.joined r.join)
      refine ⟨some (nf a sn),fun y => ?_⟩
      rw [Option.some.injEq]
      exact ⟨fun e => e ▸ (show Head d g t (nf a sn) from ⟨w,typed,stableOfSettled n⟩),
        fun h => stableUnique (uniqueByNames ok.names typed h.2.1) (stableOfSettled n) h.2.2⟩

def shareR (ok : Ready d) (g : Ctx) (b : Binder) : Decidable (MayShare d g b) := by
  unfold MayShare
  split
  · exact satisfies (normalR ok g b.ty) fun x => decidable_of_iff _ (shareShape_iff d.data x)
  · exact .isTrue trivial

def lamR (d : Env) (g : Ctx) (live : Bool) (k : YutaUsage.Calls) (b : Mode) (u : Uses) :
    Decidable (LambdaOK d g live k b u) := by
  unfold LambdaOK FreeCapture
  infer_instance


def actualR (live : Bool) (ms : List Mode) (xs : List Expr) {go : ChildRules xs}
    (child : ∀ x h b, Real (go x h b)) : Real (actual live ms xs go) := by
  cases ms with
  | nil =>
    cases xs with
    | nil => exact done _
    | cons => exact fail
  | cons b ms =>
    cases xs with
    | nil => exact fail
    | cons x xs =>
      rw [actual]
      exact seq (child _ _ _) fun _ => seq (actualR live ms _ (fun y h => child y (List.mem_cons_of_mem x h)))
        fun _ => done _

def armsR (k : String) (m : Expr) (live : Bool) (rs : List (Row × Nat)) (p : Routes)
    (xs : List Expr) {go : ChildRules xs} (child : ∀ x h b, Real (go x h b)) :
    Real (arms k m live rs p xs go) := by
  cases rs with
  | nil => cases p <;> cases xs <;> first | exact fail | exact done _
  | cons r rs =>
    obtain ⟨r,i⟩ := r
    cases p with
    | nil => cases xs <;> exact fail
    | cons bits p =>
      cases xs with
      | nil => exact fail
      | cons x xs =>
        rw [arms]
        exact seq (lookup _) fun _ => seq (child _ _ _) fun _ =>
          seq (armsR k m live rs p _ (fun y h => child y (List.mem_cons_of_mem x h))) fun _ => done _

def allowR (ok : Ready d) (g : Ctx) (live : Bool) (t : Expr) :
    Real (Allow d g live t) := by
  cases t <;> rw [Allow]
  case univ => exact done _
  case var => exact guardR inferInstance fun _ => done _
  case global => exact seq (lookup _) fun _ => done _
  case pi =>
    exact guardR (shareR ok _ _) fun _ =>
      seq (allowR ok _ _ _) fun _ => seq (allowR ok _ _ _) fun _ => done _
  case sigma =>
    exact guardR (shareR ok _ _) fun _ => guardR (shareR ok _ _) fun _ =>
      seq (allowR ok _ _ _) fun _ => seq (allowR ok _ _ _) fun _ => done _
  case lam =>
    exact guardR (shareR ok _ _) fun _ =>
      seq (allowR ok _ _ _) fun _ => seq (allowR ok _ _ _) fun _ =>
      guardR (lamR _ _ _ _ _ _) fun _ => done _
  case app =>
    exact piR (headR ok _ _) fun _ =>
      seq (allowR ok _ _ _) fun _ => seq (allowR ok _ _ _) fun _ => done _
  case pack =>
    exact pairR (normalR ok _ _) fun _ _ _ _ =>
      seq (allowR ok _ _ _) fun _ => seq (allowR ok _ _ _) fun _ =>
      seq (allowR ok _ _ _) fun _ => done _
  case split =>
    exact pairR (headR ok _ _) fun _ _ _ _ =>
      seq (allowR ok _ _ _) fun _ => seq (allowR ok _ _ _) fun _ =>
      seq (allowR ok _ _ _) fun _ => guardR inferInstance fun _ => done _
  case fam =>
    exact seq (lookup _) fun _ =>
      seq (actualR _ _ _ (fun x _ b => allowR ok g b x)) fun _ => done _
  case intro =>
    exact seq (lookup _) fun _ => seq (lookup _) fun _ =>
      actualR _ _ _ (fun x _ b => allowR ok g b x)
  case elim =>
    exact seq (lookup _) fun _ => guardR inferInstance fun _ =>
      seq (allowR ok _ _ _) fun _ => seq (allowR ok _ _ _) fun _ =>
      seq (armsR _ _ _ _ _ _ (fun x _ b => allowR ok g b x)) fun _ => done _
termination_by sizeOf t
decreasing_by
  all_goals first | decreasing_tactic | (have := List.sizeOf_lt_of_mem (by assumption); simp_wf; omega)


def frameR (ok : Ready d) : (g : Ctx) → Decidable (FrameOK d g)
  | [] => .isTrue trivial
  | b::g => by
    rw [FrameOK]
    letI := frameR ok g
    letI := shareR ok g b
    letI := existsR (allowR ok g false b.ty)
    infer_instance

def budgetR (frame : Ctx) (u : Uses) : Decidable (InBudget frame u) := by
  unfold InBudget
  infer_instance

def permitted (ok : Ready d) (q : Request) (t : Expr) :
    Decidable (∃ u, Allow d q.ctx true t u ∧ InBudget (resources d q.ctx) u) := by
  exact satisfies (allowR ok q.ctx true t) (budgetR (resources d q.ctx))

def decideRequest (ok : Ready d) (q : Request) (t : Expr) :
    Decidable (RequestOK d q t) := by
  cases e : verify ok.toBasis ok.schema q.ctx t q.expected with
  | false =>
    apply isFalse
    rintro ⟨f,u,j,_⟩
    rw [(verifyComplete ok.toBasis ok.schema _ _ _).mpr ⟨f,u,j⟩] at e
    contradiction
  | true =>
    obtain ⟨f,u,j⟩ := (verifyComplete ok.toBasis ok.schema _ _ _).mp e
    cases frameR ok q.ctx with
    | isFalse h => exact .isFalse fun p => h p.2.2.2.1
    | isTrue frame =>
      cases existsR (allowR ok q.ctx false q.expected) with
      | isFalse h => exact .isFalse fun p => h p.2.2.2.2.1
      | isTrue goal =>
        cases permitted ok q t with
        | isFalse h => exact .isFalse fun p => h p.2.2.2.2.2
        | isTrue a => exact .isTrue ⟨f,u,j,frame,goal,a⟩

def admitIn (ok : d.audit true = .ok ()) (q : Request) (t : Expr) :
    Decidable (Admits d q t) := by
  cases decideRequest (Ready.legacy ok) q t with
  | isTrue h => exact .isTrue ⟨auditSound ok,h⟩
  | isFalse h => exact .isFalse fun a => h a.2

def acceptIn (ok : d.audit true = .ok ()) (q : Request) (t : Expr) : Bool :=
  @decide _ (admitIn ok q t)

theorem acceptIn_iff (ok : d.audit true = .ok ()) (q : Request) (t : Expr) :
    acceptIn ok q t = true ↔ Admits d q t :=
  @decide_eq_true_iff _ (admitIn ok q t)

-- The bounded audit is a prerequisite of this entry point only.
def accept (d : Env) (q : Request) (t : Expr) : Bool :=
  match ok : d.audit true with
  | .error _ => false
  | .ok () => acceptIn ok q t

theorem accept_iff (d : Env) (q : Request) (t : Expr) :
    accept d q t = true ↔ d.audit true = .ok () ∧ Admits d q t := by
  unfold accept
  split
  · rename_i h
    simp [h]
  · rename_i h
    simp [h,acceptIn_iff]

theorem accept_sound {q t} (h : accept d q t = true) : Admits d q t :=
  ((accept_iff _ _ _).mp h).2

theorem soundAcceptance {q t} (h : accept d q t = true) :
    Judges d q.ctx t q.expected ∧ ∃ u, Spends d q.ctx t u ∧ InBudget (resources d q.ctx) u :=
  consequences (accept_sound h)

#print axioms accept_iff
#print axioms soundAcceptance
#print axioms allowR
#print axioms acceptIn_iff
end M1.Total
