import research.M1.Schema
namespace M1.Total
open UK2 UK3

variable {d : Env} {g : Ctx}
def infer {g : Ctx} (ok : d.audit true = .ok ()) (sc : Schema d) (w : Formed d g) :
    (t : Expr) → Answer d g t
  | .univ i => .yes (.univ (i+1)) .univ ⟨_,.univ⟩
  | .var i => by
    cases e : g[i]? with
    | some b => exact .yes _ (.var e) (lookupType ok w e)
    | none =>
      apply Answer.no
      rintro ⟨_,j⟩
      obtain ⟨_,h⟩ := needs j
      rw [e] at h; contradiction
  | .app f x => applyChecked ok w (infer ok sc w f) (infer ok sc w x)
  | .pack s x y => by
    exact packChecked ok w (asSort ok w (infer ok sc w s))
      (infer ok sc w x) (infer ok sc w y)
  | .pi k b a e => by
    cases asSort ok w (infer ok sc w a) with
    | no bad => exact .no fun ⟨_,j⟩ => bad (needs j).1
    | yes i u =>
      let v := Formed.cons (b := ⟨b,a⟩) w u
      cases asSort ok v (infer ok sc v e) with
      | no bad => exact .no fun ⟨_,j⟩ => bad (needs j).2
      | yes l z => exact .yes _ (.pi u z) ⟨_,.univ⟩
  | .sigma b c a e => by
    cases asSort ok w (infer ok sc w a) with
    | no bad => exact .no fun ⟨_,j⟩ => bad (needs j).1
    | yes i u =>
      let v := Formed.cons (b := ⟨b,a⟩) w u
      cases asSort ok v (infer ok sc v e) with
      | no bad => exact .no fun ⟨_,j⟩ => bad (needs j).2
      | yes l z => exact .yes _ (.sigma u z) ⟨_,.univ⟩
  | .lam k b a e => by
    cases asSort ok w (infer ok sc w a) with
    | no bad => exact .no fun ⟨_,j⟩ => bad (needs j).1
    | yes i u =>
      let v := Formed.cons (b := ⟨b,a⟩) w u
      cases infer ok sc v e with
      | no bad => exact .no fun ⟨_,j⟩ => bad (needs j).2
      | yes l z ty =>
        refine .yes _ (.lam u z) ?_
        obtain ⟨_,r⟩ := ty
        exact ⟨_,.pi u r⟩
  | .split x m t => by
    exact splitChecked ok w (infer ok sc w x) (fun v => infer ok sc v m)
      (fun v => infer ok sc v t)
  | .global k => globalAnswer sc w k
  | .fam k xs => familyAnswer ok sc w k xs (fun x _ => infer ok sc w x)
  | .intro k i xs => constructorAnswer ok sc w k i xs (fun x _ => infer ok sc w x)
  | .elim k p m bs x => elimAnswer ok sc w k p m bs x
      (infer ok sc w m) (fun t _ => infer ok sc w t) (infer ok sc w x)
termination_by t => sizeOf t
decreasing_by
  all_goals first | decreasing_tactic | (have := List.sizeOf_lt_of_mem (by assumption); simp_wf; omega)

def check (ok : d.audit true = .ok ()) (sc : Schema d) (w : Formed d g)
    (t a : Expr) : Bool :=
  match asSort ok w (infer ok sc w a), infer ok sc w t with
  | .yes _ u,.yes _ _ v => same _ _ (typeSN ok w v) (rawSN ok w u)
  | _,_ => false

theorem complete (ok : d.audit true = .ok ()) (sc : Schema d) (w : Formed d g)
    (t a : Expr) :
    check ok sc w t a = true ↔ TypeOf d g a ∧ Judges d g t a := by
  unfold check
  cases asSort ok w (infer ok sc w a) with
  | no bad => simp [bad]
  | yes l u =>
    cases infer ok sc w t with
    | no bad => exact ⟨by simp,fun h => False.elim (bad ⟨_,h.2⟩)⟩
    | yes b j h =>
      exact ⟨fun e => ⟨⟨l,u⟩,(exactTarget ok j _ _).mp e⟩,
        fun e => (exactTarget ok j _ _).mpr e.2⟩

def contextOK (ok : d.audit true = .ok ()) (sc : Schema d) :
    (g : Ctx) → Decidable (Formed d g)
  | [] => .isTrue .nil
  | b :: g => by
    cases contextOK ok sc g with
    | isFalse bad => exact .isFalse fun | .cons w _ => bad w
    | isTrue w =>
      cases asSort ok w (infer ok sc w b.ty) with
      | yes _ j => exact .isTrue (.cons w j)
      | no bad => exact .isFalse fun | .cons _ j => bad ⟨_,j⟩

def verify (ok : d.audit true = .ok ()) (sc : Schema d) (g : Ctx) (t a : Expr) : Bool :=
  match contextOK ok sc g with
  | .isTrue w => check ok sc w t a
  | .isFalse _ => false

theorem verifyComplete (ok : d.audit true = .ok ()) (sc : Schema d) (g : Ctx) (t a : Expr) :
    verify ok sc g t a = true ↔ Formed d g ∧ TypeOf d g a ∧ Judges d g t a := by
  unfold verify
  cases contextOK ok sc g with
  | isTrue w => simp [complete, w]
  | isFalse h => simp [h]

#print axioms verifyComplete

theorem emptyOK : Env.audit {} true = .ok () := by rfl

def closed (t a : Expr) : Bool := check emptyOK emptySchema .nil t a

theorem closedComplete (t a : Expr) :
    closed t a = true ↔ TypeOf {} [] a ∧ Judges {} [] t a :=
  complete emptyOK emptySchema .nil t a

#print axioms complete
#print axioms closedComplete
end M1.Total
