import research.Right.Member

/-! Local lambdas in a let and in the first argument of a call. A piece
of the kernel syntax suggests a witness. Its position is untrusted. Check
both the lambda itself and the continuation with that witness in scope. -/
namespace Right.Direct
open Surface Surface.Reread
open UK2 (Expr Ctx Field)
open UK3 (In)
open _root_.Param (Sig Declared)
open OneContext.Moves (El Ty Shut Ev)
open Meaning (evalAt applyAt)

abbrev Locals := List (String × Expr × Expr)
abbrev Test := View → Case → Locals → List String → Syn → Expr → Expr → Bool

variable {s : Sig} {M : Marks} {all : List Module} {L : String → Prop} {θ θ₀ : SigMap}
  {c c₀ : Case} {own : View} {m : String} {vs : Locals} {ρ : List (String × Meaning.Val)} {K : Nat}

def Sound (test : Test) (s : Sig) (M : Marks) (all : List Module) (m : String)
    (θ₀ : SigMap) (own : View) : Prop :=
  ∀ {xs b a t vs c L θ ρ K}, (∀ J, J < K → Knows s M all m J θ₀ own) →
    Ext Plain θ₀ θ → Here s M L θ own c → Here s M L θ {own with vars := vs} c → c.waiting = [] →
    Is s (One θ) L t a → test own c vs xs b a t = true → Env s M all K θ ρ vs →
    (xs = [] → ∀ {J N o}, J+cost N < K → evalAt all N m ρ b = some o → At s M all J o (θ.act t) (θ.act a)) ∧
    (xs ≠ [] → At s M all K (.fn m ρ xs b) (θ.act t) (θ.act a))

/-- Only for proposing a witness. No rule is added to kernel conversion. -/
def peel : Expr → Expr
  | .app f x => match peel f with
    | .lam _ _ _ b => UK2.subst [x] b
    | g => .app g x
  | t => t

def pick : Nat → Expr → Option Expr
  | 0, .app _ x => some x
  | n+1, .app f _ => pick n f
  | _,_ => none

theorem peelLive : ∀ {t}, In L 0 t → In L 0 (peel t)
  | .app f x,h => by
    rw [peel]
    have k := peelLive (t := f) h.1
    split
    · rename_i eq
      rw [eq] at k
      exact liveSub (seen := [x]) k.2 ⟨h.2,trivial⟩
    · exact ⟨k,h.2⟩
  | .univ _,h | .var _,h | .global _,h | .lam ..,h | .pi ..,h | .sigma ..,h
  | .pack ..,h | .split ..,h | .intro ..,h | .fam ..,h | .elim ..,h => h

theorem pickLive {t u n} (h : In L 0 t) (p : pick n t = some u) : In L 0 u := by
  induction n generalizing t with
  | zero => cases t <;> simp [pick] at p; subst u; exact h.2
  | succ n ih => cases t <;> simp [pick] at p; exact ih h.1 p

def under (test : Test) (own : View) (c : Case) (vs : Locals) (a t : Expr)
    (n : Nat) (x : String) (ps : List Surface.Param) (b rest : Syn) (A : Expr) : Bool :=
  !ps.isEmpty && noFn b && match pick n (peel t) with
  | some u =>
    (enter b.pos "" own b (ps.map Meaning.paramName) A u vs own c).isOk &&
    test own c ((x,u,A)::vs) [] rest a t
  | none => false

def slot := "$argument"

def separate : Syn → Bool
  | .name _ x _ => x != slot
  | _ => false

def bindOK (test : Test) (own : View) (c : Case) (vs : Locals) (a t : Expr) : Syn → Bool
  | .bind _ _ (.var _ x) (some ty) (.lam _ ps b) rest =>
    match Reread.type deep ty {own with vars := vs} c with
    | .ok (A,d) => d.waiting.isEmpty && under test own c vs a t 0 x ps b rest A
    | _ => false
  | .call p (.name p' f ts) (.lam q ps b :: xs) =>
    f != slot && xs.all separate &&
    match Reread.term deep (.name p' f ts) none {own with vars := vs} c with
    | .ok ((_,.pi _ _ A _),d) =>
      d.waiting.isEmpty && under test own c vs a t xs.length slot ps b
        (.call p (.name p' f ts) (.name q slot [] :: xs)) A
    | _ => false
  | _ => false

theorem localSame {x ts w} (ne : x ≠ slot) :
    Meaning.local_ ((slot,w)::ρ) x ts = Meaning.local_ ρ x ts := by
  simp [Meaning.local_,List.lookup,beq_eq_false_iff_ne.mpr ne]

theorem nameSame {x ts w p n} (ne : x ≠ slot) :
    evalAt all n m ((slot,w)::ρ) (.name p x ts) = evalAt all n m ρ (.name p x ts) := by
  cases n with
  | zero => rfl
  | succ n => rw [evalAt.eq_def,evalAt.eq_def all (n+1) m ρ]; dsimp only; rw [localSame ne]

theorem argsSame {xs : List Syn} {w n} (h : xs.all separate = true) :
    xs.mapM (evalAt all n m ((slot,w)::ρ)) = xs.mapM (evalAt all n m ρ) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.all_cons,Bool.and_eq_true] at h
    rw [List.mapM_cons,List.mapM_cons,ih h.2]
    obtain ⟨q,_⟩ := h
    cases x <;> simp [separate] at q
    rw [nameSame q]

theorem replaceCall {p p' f ts q ps b xs n o} (ne : f ≠ slot) (sep : xs.all separate = true)
    (more : ps.isEmpty = false)
    (ev : evalAt all n m ρ (.call p (.name p' f ts) (.lam q ps b :: xs)) = some o) :
    evalAt all n m ((slot,.fn m ρ (ps.map Meaning.paramName) b)::ρ)
      (.call p (.name p' f ts) (.name q slot [] :: xs)) = some o := by
  cases n with
  | zero => cases ev
  | succ n =>
    have arg : evalAt all n m ((slot,.fn m ρ (ps.map Meaning.paramName) b)::ρ) (.name q slot []) =
        evalAt all n m ρ (.lam q ps b) := by
      cases n with
      | zero => rfl
      | succ n => simp [evalAt,Meaning.local_,List.lookup,more]
    rw [evalAt.eq_def] at ev ⊢
    dsimp only at ev ⊢
    simp only [localSame ne,nameSame ne,special,List.length_cons,List.mapM_cons,arg,argsSame sep] at ev ⊢
    exact ev

section
variable {test : Test} (D : Declared s) (full : s.holes = [])
  (H₀ : Here s M Plain θ₀ own c₀) (ih : Sound test s M all m θ₀ own)
  (kn : ∀ J, J < K → Knows s M all m J θ₀ own) (ext : Ext Plain θ₀ θ)
  (Hu : Here s M L θ own c) (H : Here s M L θ {own with vars := vs} c)
  (st : c.waiting = []) (E : Env s M all K θ ρ vs)
include D full H₀ ih kn ext Hu H st E

theorem underSound {a t n x ps b rest A J o}
    (i : Is s (One θ) L t a) (ka : IsTy s (One θ) L A)
    (q : under test own c vs a t n x ps b rest A = true)
    (run : ps.isEmpty = false → ∃ N, J + cost N < K ∧
      evalAt all N m ((x,.fn m ρ (ps.map Meaning.paramName) b)::ρ) rest = some o) :
    At s M all J o (θ.act t) (θ.act a) := by
  simp only [under,Bool.and_eq_true,Bool.not_eq_true'] at q
  obtain ⟨⟨ne,no⟩,q⟩ := q
  split at q
  · rename_i u pick_
    have live := pickLive (peelLive i.live) pick_
    simp only [Bool.and_eq_true] at q
    obtain ⟨en,q⟩ := q
    cases read : enter b.pos "" own b (ps.map Meaning.paramName) A u vs own c with
    | error => rw [read] at en; cases en
    | ok y =>
      have j := enterMember D full no Hu H st ka live read
      have v := (entered D full H₀ (fun _ _ _ _ _ _ => Calm.rests no _ _)
        kn ext Hu H st ka live read E).2 (by simpa using ne)
      obtain ⟨N,lt,ev⟩ := run ne
      exact (ih kn ext Hu (H.within (oneVar (x := x) j)) st i q (.cons v E)).1 rfl lt ev
  · cases q

theorem bindSound {a t J N o body}
    (i : Is s (One θ) L t a) (q : bindOK test own c vs a t body = true)
    (lt : J + cost N < K) (ev : evalAt all N m ρ body = some o) :
    At s M all J o (θ.act t) (θ.act a) := by
  unfold bindOK at q
  split at q
  · split at q
    · rename_i A d ty
      simp only [Bool.and_eq_true,List.isEmpty_iff] at q
      have ka := TypeIs.at ((reads D full deep).type _ H.made) H ty q.1
      refine underSound D full H₀ ih kn ext Hu H st E i ka q.2 fun more => ?_
      cases N with
      | zero => cases ev
      | succ N =>
        refine ⟨N,Nat.lt_of_le_of_lt (Nat.add_le_add_left (costMono (Nat.le_succ N)) J) lt,?_⟩
        cases N with
        | zero => cases ev
        | succ N =>
          rw [evalAt.eq_def] at ev
          dsimp only at ev
          rw [evalAt.eq_def all (N+1) m ρ] at ev
          dsimp only at ev
          rw [more] at ev
          exact ev
    · cases q
  · simp only [Bool.and_eq_true,bne_iff_ne] at q
    obtain ⟨⟨ne,sep⟩,q⟩ := q
    split at q
    · rename_i r k u A B d read
      simp only [Bool.and_eq_true,List.isEmpty_iff] at q
      have j := TermIs.at ((reads D full deep).term _ _ H.made .none) H read q.1
      exact underSound D full H₀ ih kn ext Hu H st E i (j.ty.dom H.closed).1 q.2
        fun more => ⟨N,lt,replaceCall ne sep more ev⟩
    · cases q
  · cases q
end
#print axioms bindSound
end Right.Direct
