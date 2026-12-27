import Yuta.Surface.HintScope

/-! The reader may be given any candidates. The checks, including the
temporary kernel and each source branch, are the only evidence exported. -/
namespace Surface.Reread.Hints
open UK2 UK3
open _root_.Param (Sig)
open OneContext.Moves (Ty)

def HasType (d : Kernel) (t a : Expr) : Prop :=
  _root_.Param.Types d.fams.sig d.module.scope.ctx (d.module.scope.at_ (d.entry t))
    (d.module.scope.at_ (d.entry a))

theorem typed_sound {d t a} (q : typed d t a = true) : HasType d t a := by
  unfold typed at q
  obtain ⟨_,q⟩ := Bool.and_eq_true_iff.mp q
  dsimp only at q
  split at q
  · rename_i A _ l j g _ _
    split at q
    · rename_i h _
      unfold HasType
      rw [← g.eq, ← A.eq]
      exact h
    · cases q
  · cases q

variable {v : View} {c d : Case} {h : LambdaHint} {t g : Expr}

/-- Evidence refers only to the actual argument context and types. -/
def TypedAt (v : View) (c : Case) (t g : Expr) : Prop :=
  (∀ L, Made L v c → In L 0 t) ∧
  ∃ a expected k, settleIn v.w.defs c.facts g = .ok expected ∧
    context v.w.env.kernel c.env [t,a,expected] = some k ∧
    HasType k t expected ∧ HasType k t a

theorem instantiate_sound (q : instantiate h g v c = .ok (t,d)) :
    d = c ∧ TypedAt v c t g := by
  unfold instantiate at q
  split at q
  · rename_i u a expected prep e
    split at q
    · cases q
    · rename_i k ck
      split at q
      · rename_i ok
        cases q
        obtain ⟨goal,other⟩ := Bool.and_eq_true_iff.mp ok
        refine ⟨rfl,(fun _ m => (prepare_live m prep).1),a,expected,k,e,ck,typed_sound goal,?_⟩
        rcases Bool.or_eq_true_iff.mp other with eq | good
        · cases eq_of_beq eq; exact typed_sound goal
        · exact typed_sound (Bool.and_eq_true_iff.mp good).1
      · cases q
  · cases q
  · cases q

def Compared (v : View) (t : Expr) (l : Leaf) : Prop :=
  Comparison v.bodies v.w.defs l.state.facts l.state.next l.goal (apps t l.args) l.value

theorem same_sound {l : Leaf} (q : same v t l = true) : Compared v t l := by
  unfold same at q
  split at q
  · exact comparisonOf ‹_›
  · cases q

theorem verify_sound {ls} (q : verify ls g h v c = .ok (t,d)) :
    d = c ∧ TypedAt v c t g ∧ ∀ l ∈ ls, same v t l = true := by
  unfold verify at q
  split at q
  · cases q
  · rename_i u e ok
    split at q
    · rename_i all
      cases q
      exact ⟨rfl,(instantiate_sound ok).2,List.all_eq_true.mp all⟩
    · cases q

theorem retry {test : LambdaHint → R Expr} {k ks m}
    (q : test h v c = .error (.wrong m)) :
    choose test h (k::ks) v c = choose test k ks v c := by
  simp only [choose,q]

theorem choose_ok {test : LambdaHint → R Expr} {hs}
    (q : choose test h hs v c = .ok (t,d)) : ∃ k, test k v c = .ok (t,d) := by
  induction hs generalizing h with
  | nil => exact ⟨h,q⟩
  | cons k ks ih =>
    simp only [choose] at q
    split at q
    · exact ih q
    · exact ⟨h,q⟩

variable {p : Pos} {ps : List Surface.Param} {body : Syn} {readBody : Expr → R Expr}

/-- The postcondition has no reference to the supplied table or lookup key. -/
def Verified (readBody : Expr → R Expr) (p : Pos) (ps : List Surface.Param)
    (v : View) (c : Case) (t g : Expr) : Prop :=
  TypedAt v c t g ∧ ∃ ls d, under readBody p ps g [] v c = .ok (ls,d) ∧
    ∀ l ∈ ls, same v t l = true

theorem checked_sound (H : Hints) (q : checked H p ps body g readBody v c = .ok (t,d)) :
    d = c ∧ Verified readBody p ps v c t g := by
  unfold checked at q
  dsimp only at q
  split at q
  · cases q
  · split at q
    · cases q
    · rename_i ls e ok
      obtain ⟨_,test⟩ := choose_ok q
      obtain ⟨r,ty,comp⟩ := verify_sound test
      exact ⟨r,ty,ls,e,ok,comp⟩

theorem lambda_sound (H : Hints) {a}
    (q : lambda H p ps body g readBody v c = .ok ((t,a),d)) :
    d = c ∧ a = g ∧ ((∃ e, direct readBody p ps g v c = .ok (t,e)) ∨
      Verified readBody p ps v c t g) := by
  have use (h : (checked H p ps body g readBody v c).map (fun (u,e) => ((u,g),e)) =
      .ok ((t,a),d)) : d = c ∧ a = g ∧ Verified readBody p ps v c t g := by
    cases k : checked H p ps body g readBody v c with
    | error => rw [k] at h; cases h
    | ok r =>
      obtain ⟨u,e⟩ := r
      rw [k] at h
      cases h
      exact ⟨(checked_sound H k).1,rfl,(checked_sound H k).2⟩
  unfold lambda at q
  dsimp only at q
  split at q
  · rename_i u e ok; cases q; exact ⟨rfl,rfl,.inl ⟨e,ok⟩⟩
  · split at q
    · cases q
    · obtain ⟨x,y,z⟩ := use q; exact ⟨x,y,.inr z⟩
    · cases q
  · obtain ⟨x,y,z⟩ := use q; exact ⟨x,y,.inr z⟩
  · cases q

#print axioms typed_sound
#print axioms instantiate_sound
#print axioms same_sound
#print axioms verify_sound
#print axioms retry
#print axioms checked_sound
#print axioms lambda_sound
end Surface.Reread.Hints
