import research.UK3.Judgment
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

theorem chainNorm {n} (ih : ∀ {t u}, norm n t = .ok u → Star t u)
    {xs ys} (h : List.mapM (norm n) xs = .ok ys) : Chain xs ys := by
  induction xs generalizing ys with
  | nil => cases h; intro _ _; exact .refl
  | cons x xs rec =>
    simp only [List.mapM_cons,bindOK,pureOK] at h
    obtain ⟨y,a,z,b,rfl⟩ := h
    intro F k
    exact ((ih a).map (fun w => F (w::xs)) (fun l => k (.cons l (.same _)))).trans
      (rec b (fun ws => F (y::ws)) (fun l => k (.cons (.same _) l)))

theorem normStar {n t u} (ok : norm n t = .ok u) : Star t u := by
  induction n generalizing t u with
  | zero => contradiction
  | succ n ih =>
    rw [norm.eq_def] at ok
    cases e : step t with
    | some v =>
      simp only [e] at ok
      exact .cons (headPar e) (ih ok)
    | none =>
      have finish : ∀ {z}, Star t z → (match step z with
          | some v => norm n v | _ => pure z) = .ok u → Star t u := by
        intro z p l
        apply p.trans
        split at l
        · rename_i k; exact .cons (headPar k) (ih l)
        · cases l; exact .refl
      simp only [e] at ok
      cases t <;> simp only [bindOK,pureOK] at ok
      case var | univ | global => obtain ⟨_,rfl,h⟩ := ok; exact finish .refl h
      case pi k b a t =>
        obtain ⟨a',ha,t',ht,_,rfl,h⟩ := ok
        refine finish (z := (.pi k b a' t')) ?_ h
        apply Star.trans ((ih ha).map (fun w => (.pi k b w t)) (fun l => .pi l (.same _)))
        exact (ih ht).map (fun w => (.pi k b a' w)) (fun l => .pi (.same _) l)
      case sigma b c a t =>
        obtain ⟨a',ha,t',ht,_,rfl,h⟩ := ok
        refine finish (z := (.sigma b c a' t')) ?_ h
        apply Star.trans ((ih ha).map (fun w => (.sigma b c w t)) (fun l => .sigma l (.same _)))
        exact (ih ht).map (fun w => (.sigma b c a' w)) (fun l => .sigma (.same _) l)
      case lam k b a t =>
        obtain ⟨a',ha,t',ht,_,rfl,h⟩ := ok
        refine finish (z := (.lam k b a' t')) ?_ h
        apply Star.trans ((ih ha).map (fun w => (.lam k b w t)) (fun l => .lam l (.same _)))
        exact (ih ht).map (fun w => (.lam k b a' w)) (fun l => .lam (.same _) l)
      case app  f x =>
        obtain ⟨f',hf,x',hx,_,rfl,h⟩ := ok
        refine finish (z := (.app f' x')) ?_ h
        apply Star.trans ((ih hf).map (fun w => (.app w x)) (fun l => .app l (.same _)))
        exact (ih hx).map (fun w => (.app f' w)) (fun l => .app (.same _) l)
      case pack  s x y =>
        obtain ⟨s',hs,x',hx,y',hy,_,rfl,h⟩ := ok
        refine finish (z := (.pack s' x' y')) ?_ h
        apply Star.trans ((ih hs).map (fun w => (.pack w x y)) (fun l => .pack l (.same _) (.same _)))
        apply Star.trans ((ih hx).map (fun w => (.pack s' w y)) (fun l => .pack (.same _) l (.same _)))
        exact (ih hy).map (fun w => (.pack s' x' w)) (fun l => .pack (.same _) (.same _) l)
      case split  x m t =>
        obtain ⟨x',hx,m',hm,t',ht,_,rfl,h⟩ := ok
        refine finish (z := (.split x' m' t')) ?_ h
        apply Star.trans ((ih hx).map (fun w => (.split w m t)) (fun l => .split l (.same _) (.same _)))
        apply Star.trans ((ih hm).map (fun w => (.split x' w t)) (fun l => .split (.same _) l (.same _)))
        exact (ih ht).map (fun w => (.split x' m' w)) (fun l => .split (.same _) (.same _) l)
      case fam key X =>
        obtain ⟨X',hX,_,rfl,h⟩ := ok
        refine finish (z := (.fam key X')) ?_ h
        exact chainNorm ih hX (fun w => (.fam key w)) (fun l => .fam l)
      case intro key j X =>
        obtain ⟨X',hX,_,rfl,h⟩ := ok
        refine finish (z := (.intro key j X')) ?_ h
        exact chainNorm ih hX (fun w => (.intro key j w)) (fun l => .intro l)
      case elim key p m B x =>
        obtain ⟨m',hm,B',hB,x',hx,_,rfl,h⟩ := ok
        refine finish (z := (.elim key p m' B' x')) ?_ h
        apply Star.trans ((ih hm).map (fun w => (.elim key p w B x)) (fun l => .elim l (.same _) (.same _)))
        apply Star.trans (chainNorm ih hB (fun w => (.elim key p m' w x)) (fun l => .elim (.same _) l (.same _)))
        exact (ih hx).map (fun w => (.elim key p m' B' w)) (fun l => .elim (.same _) (.same _) l)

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
  | normed h => exact (normStar h).join
  | mapped _ s ih => exact ih.runBoth s
  | refl => exact .refl _

theorem Converts.meaning {a b} (p : Converts a b) : Join a b := by
  induction p with
  | joined h => exact h
  | reduced h => exact (normStar h).join
  | common h k => exact ⟨_,normStar h,normStar k⟩
  | mapped _ s ih => exact ih.runBoth s
  | app _ _ l r => exact l.app r
  | refl => exact .refl _
#print axioms Converts.meaning
end UK3
