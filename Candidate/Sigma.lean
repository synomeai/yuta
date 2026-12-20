import Candidate.Rules

namespace Yuta.Pilot
open Expr

def openPair (body x y : Expr) := instantiate (subst (upSub (single x)) body) y

theorem openLift (z x y : Expr) : openPair (liftTwo z) x y = z := by
  unfold openPair liftTwo instantiate
  rw [subst_rename,subst_rename,subst_subst]
  have idSub : subst (single y) ∘ ((upSub (single x) ∘ Nat.succ) ∘ Nat.succ) = var := by
    funext i; rfl
  rw [idSub,subst_id]

variable {g : Ctx} {b s : Binder} {a t x y e z ann : Expr} {d r p q : Bag}

theorem substitutePair
    (l : Has g x a p) (sl : safe b.usage p) (cl : Supply g b x)
    (h : Has g y (instantiate t x) q) (sh : safe s.usage q) (ch : Supply g s y)
    (body : Has ((s,t)::(b,a)::g) e z (inside s (inside b d))) :
    Has g (openPair e x y) (openPair z x y) (d ++ p ++ q) := by
  have w := body.sub (SubOK.lift (b := s) (a := t) (plug l sl cl))
  rw [extend_inside] at w
  have v := beta w h sh ch
  rw [replace_inside sl] at v
  exact v.perm (List.perm_append_comm.append_right _)

theorem invertPair (v : Has g (.pair ann x y) (.sigma b s a t) r) :
    ∃ p q, Has g x a p ∧ safe b.usage p ∧ Supply g b x ∧
      Has g y (instantiate t x) q ∧ safe s.usage q ∧ Supply g s y ∧ (p ++ q).Perm r := by
  generalize he : Expr.pair ann x y = u at v
  generalize ht : Expr.sigma b s a t = w at v
  induction v <;> cases he
  case pair =>
    cases ht
    exact ⟨_,_,by assumption,by assumption,by assumption,by assumption,by assumption,
      by assumption,.refl _⟩
  case perm p _ ih =>
    obtain ⟨_,_,l,sl,cl,h,sh,ch,pq⟩ := ih rfl ht
    exact ⟨_,_,l,sl,cl,h,sh,ch,pq.trans p⟩

theorem preserveUnpack (v : Has g (.unpack (.pair ann x y) e) z r) :
    Has g (openPair e x y) z r := by
  generalize he : Expr.unpack (.pair ann x y) e = u at v
  induction v <;> cases he
  case unpack _ _ pkg _ body _ =>
    obtain ⟨_,_,l,sl,cl,h,sh,ch,pq⟩ := invertPair pkg
    have w := substitutePair l sl cl h sh ch body
    rw [openLift,List.append_assoc] at w
    exact w.perm (List.perm_append_comm.trans (pq.append_right _))
  case perm p _ ih => exact (ih rfl).perm p

theorem accepted_unpack (v : Accept g (.unpack (.pair ann x y) e) z) :
    Accept g (openPair e x y) z := by
  obtain ⟨wf,d,h,all⟩ := v
  exact ⟨wf,d,preserveUnpack h,all⟩
end Yuta.Pilot
