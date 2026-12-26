import Yuta.Kernel.UK3.Judgment
namespace UK3
open UK2

theorem headPar {t u} (h : step t = some u) : Par t u := by
  cases t <;> try contradiction
  case app f x =>
    cases f <;> try contradiction
    cases h; exact .beta (.same _) (.same _)
  case split x m t =>
    cases x <;> try contradiction
    cases h; exact .pair (.same _) (.same _) (.same _)
  case elim key p m bs x =>
    cases x <;> try contradiction
    case intro k j xs =>
      by_cases e : key = k
      · subst k
        cases a : bs[j]? with
        | none => simp [step,guard,a] at h
        | some b =>
          cases r : p[j]? with
          | none => simp [step,guard,a,r] at h
          | some bits =>
            by_cases len : bits.length = xs.length
            · rw [dispatch a r len] at h
              cases h; exact .iota (.same _) (.same _) (.same _) a r len
            · simp [step,guard,a,r,len] at h; contradiction
      · simp [step,guard,e] at h; contradiction

def Chain (xs ys : List Expr) := ∀ F : List Expr → Expr,
    (∀ {u v}, Pars u v → Par (F u) (F v)) → Star (F xs) (F ys)

theorem Join.runBoth {a b} (p : Join a b) (s) : Join (run s a) (run s b) :=
  p.map _ (fun h => h.sub (fun _ => .same _))

theorem Join.app {a b x y} (p : Join a b) (q : Join x y) : Join (.app a x) (.app b y) :=
  (p.map (fun f => .app f x) (fun h => .app h (.same _))).trans
    (q.map (fun t => .app b t) (fun h => .app (.same _) h))

theorem Star.fam {key xs} (p : Star (.fam key xs) t) (m) :
    ∃ ys, t = .fam key ys ∧ Star (apps m xs) (apps m ys) := by
  generalize e : Expr.fam key xs = z at p
  induction p generalizing xs with
  | refl => exact ⟨_,e.symm,.refl⟩
  | cons h _ ih =>
    cases e
    cases h with
    | fam r =>
      obtain ⟨_,eq,u⟩ := ih rfl
      exact ⟨_,eq,.cons ((Par.same _).spine r) u⟩

theorem Join.fam {key xs ys} (p : Join (.fam key xs) (.fam key ys)) (m) :
    Join (apps m xs) (apps m ys) := by
  obtain ⟨_,s,t⟩ := p
  obtain ⟨_,e,l⟩ := s.fam m
  obtain ⟨_,f,u⟩ := t.fam m
  cases e.symm.trans f
  exact ⟨_,l,u⟩

theorem View.meaning {a b} (p : View a b) : Join a b := by
  induction p with
  | joined h => exact h
  | mapped _ s ih => exact ih.runBoth s
  | refl => exact .refl _

theorem Converts.meaning {a b} (p : Converts a b) : Join a b := by
  induction p with
  | joined h => exact h
  | mapped _ s ih => exact ih.runBoth s
  | app _ _ l r => exact l.app r
  | refl => exact .refl _
#print axioms Converts.meaning
end UK3
