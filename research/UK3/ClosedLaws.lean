import research.UK3.Closed
import research.UK3.Dynamic
import research.UK3.Normalization

/-! What `Closed.eval` returns is reached by the kernel's own reduction, so
`Closed.normalize` returns the same term as `UK2.norm`, whenever both return. -/
namespace UK3.Closed
open UK2 Expr
variable {d : Env}

theorem scopePush (v : Val) (g) : scope (v::g) = Dynamic.push (scope g) (quote v) := by
  funext i; cases i <;> simp [scope,Dynamic.push]

theorem scopeAt {g : List Val} {i : Nat} {v} (h : g[i]? = some v) : scope g i = quote v := by
  induction g generalizing i with
  | nil => simp at h
  | cons w g ih =>
    cases i with
    | zero => simp at h; subst w; simp [scope]
    | succ i => simp at h; simp [scope,ih h]

theorem scopeNil : run (scope []) = id := by
  have h : scope [] = plug [] := by funext i; simp [scope,plug]
  rw [h,runPlug,runEmpty]

theorem quotesGet {xs : List Val} : quotes xs = xs.map quote := by
  induction xs <;> simp_all [quotes]

/-- A result that the kernel reaches. -/
def Good (t : Expr) (r : E Val) := ∀ v, r = .ok v → Star t (quote v)

theorem Star.app {f f' x x'} (p : Star f f') (q : Star x x') : Star (.app f x) (.app f' x') :=
  (p.map (.app · x) (fun h => .app h (.same _))).trans (q.map (.app f' ·) (fun h => .app (.same _) h))

inductive Stars : List Expr → List Expr → Prop where
  | nil : Stars [] []
  | cons : Star x y → Stars xs ys → Stars (x::xs) (y::ys)

theorem Star.chain {xs ys : List Expr} (h : Stars xs ys) (key j) :
    Star (.intro key j xs) (.intro key j ys) := by
  suffices H : ∀ l, Star (.intro key j (l ++ xs)) (.intro key j (l ++ ys)) from H []
  induction h with
  | nil => intro _; exact .refl
  | @cons x y xs ys a _ ih =>
    intro l
    have s := a.map (fun w => .intro key j (l ++ w::xs)) (fun r => .intro (Pars.at r l xs))
    apply s.trans
    have t := ih (l ++ [y])
    simpa only [List.append_assoc,List.singleton_append] using t

theorem argumentGood {go : Expr → E Val} {g} (ih : ∀ t, Good (run (scope g) t) (go t)) (live x) :
    Good (run (scope g) x) (argument go g live x) := by
  intro v h
  cases live with
  | true => exact ih x v h
  | false => simp [argument] at h; subst v; simp only [quote]; exact .refl

theorem argumentsGood {go : Expr → E Val} {g} (ih : ∀ t, Good (run (scope g) t) (go t))
    (xs bits vs) (h : arguments go g xs bits = .ok vs) :
    Stars (xs.map (run (scope g))) (vs.map quote) := by
  induction xs generalizing bits vs with
  | nil => simp [arguments] at h; subst vs; exact .nil
  | cons x xs rec =>
    simp only [arguments,bindOK,pureOK] at h
    obtain ⟨v,a,ws,b,rfl⟩ := h
    exact .cons (argumentGood ih _ x v a) (rec _ _ b)

theorem callGood {ev : List Val → Expr → E Val} (ih : ∀ g t, Good (run (scope g) t) (ev g t))
    (f x) : Good (.app (quote f) (quote x)) (call ev f x) := by
  intro v h
  cases f <;> simp only [call] at h <;> try contradiction
  rename_i g k b a t
  have s := ih _ _ v h
  rw [scopePush,← Dynamic.beta] at s
  simp only [quote,runLam]
  exact .cons (.beta (.same _) (.same _)) s

theorem feedGood {ev : Val → Val → E Val} {again : Val → E Val} {key p m bs}
    (hc : ∀ f x, Good (.app (quote f) (quote x)) (ev f x))
    (hr : ∀ x, Good (.elim key p m bs (quote x)) (again x)) :
    ∀ (xs : List (Val × Bool)) f t, Star t (quote f) →
      Good (apps t (inputs key p m bs (xs.map fun x => quote x.1) (xs.map Prod.snd)))
        (feed ev again f xs) := by
  intro xs
  induction xs with
  | nil => intro f t s v h; simp [feed] at h; subst v; simpa [inputs,apps] using s
  | cons z xs ih =>
    intro f t s v h
    obtain ⟨x,r⟩ := z
    simp only [feed,bindOK] at h
    obtain ⟨f',a,h⟩ := h
    have one := (Star.app s (.refl (t := quote x))).trans (hc f x _ a)
    cases r with
    | false =>
      simp only [Bool.false_eq_true,ite_false] at h
      simpa [inputs,apps] using ih f' _ one v h
    | true =>
      simp only [ite_true,bindOK] at h
      obtain ⟨y,b,f2,c,h⟩ := h
      have two := (Star.app one (hr x _ b)).trans (hc f' y _ c)
      simpa [inputs,apps] using ih f2 _ two v h

theorem sound (n : Nat) :
    (∀ g t, Good (run (scope g) t) (eval d n g t)) ∧
    (∀ g k p m bs x, Good
      (.elim k p (run (scope g) m) (bs.map (run (scope g))) (quote x)) (dispatch d n g k p m bs x)) := by
  induction n with
  | zero => constructor <;> intros <;> intro _ h <;> simp [eval,dispatch] at h <;> contradiction
  | succ n ih =>
    obtain ⟨ev,di⟩ := ih
    constructor
    · intro g t v h
      cases t with
      | var i =>
        simp only [eval] at h
        rw [runVar]
        split at h
        · rename_i u e; rw [scopeAt e]; simp only [quote]; exact ev _ _ v h
        · rename_i e; cases h; rw [scopeAt e]; exact .refl
        · contradiction
      | lam => simp only [eval,Except.ok.injEq] at h; subst v; simp only [quote]; exact .refl
      | univ | pi | sigma | fam =>
        simp only [eval,Except.ok.injEq] at h; subst v; simp only [quote]; exact .refl
      | global => simp only [eval] at h; contradiction
      | app f x =>
        simp only [eval,bindOK] at h
        obtain ⟨f',a,x',b,h⟩ := h
        rw [runApp]
        exact (Star.app (ev g f _ a) (argumentGood (ev g) _ x _ b)).trans (callGood ev f' x' v h)
      | pack s x y =>
        simp only [eval,bindOK,pureOK] at h
        obtain ⟨x',a,y',b,rfl⟩ := h
        simp only [runPack,quote]
        exact ((argumentGood (ev g) _ x _ a).map (fun w => .pack _ w _)
          (fun r => .pack (.same _) r (.same _))).trans
          ((argumentGood (ev g) _ y _ b).map (fun w => .pack _ _ w)
          (fun r => .pack (.same _) (.same _) r))
      | split x m t =>
        simp only [eval,bindOK] at h
        obtain ⟨w,a,h⟩ := h
        cases w <;> simp only at h <;> try contradiction
        rename_i s x' y'
        have b := ev _ _ v h
        have c := ev g x _ a
        rw [scopePush,scopePush,← Dynamic.two] at b
        simp only [quote] at c
        rw [runSplit]
        exact (c.map (fun w => .split w _ _) (fun r => .split r (.same _) (.same _))).trans
          (.cons (.pair (.same _) (.same _) (.same _)) b)
      | intro k j xs =>
        simp only [eval,bindOK,pureOK] at h
        obtain ⟨vs,a,rfl⟩ := h
        simp only [runIntro,quote,quotesGet]
        exact Star.chain (argumentsGood (ev g) _ _ _ a) k j
      | elim k p m bs x =>
        simp only [eval,bindOK] at h
        obtain ⟨w,a,h⟩ := h
        rw [runElim]
        exact ((ev g x _ a).map (fun w => .elim k p _ _ w) (fun r => .elim (.same _) (.same _) r)).trans
          (di g k p m bs w v h)
    · intro g k p m bs x v h
      cases x with
      | pair | fn => simp only [dispatch] at h; contradiction
      | later e u =>
        simp only [dispatch,bindOK] at h
        obtain ⟨w,a,h⟩ := h
        simp only [quote]
        refine ((ev e u _ a).map (fun w => .elim k p _ _ w) (fun r => .elim (.same _) (.same _) r)).trans ?_
        split at h
        · contradiction
        · exact di g k p m bs w v h
      | node l j xs =>
        simp only [dispatch] at h
        split at h <;> try contradiction
        rename_i e
        subst l
        split at h <;> try contradiction
        rename_i b bits arm route
        split at h <;> try contradiction
        rename_i len
        simp only [bindOK] at h
        obtain ⟨f,a,h⟩ := h
        have s := feedGood (key := k) (p := p) (m := run (scope g) m) (bs := bs.map (run (scope g)))
          (callGood ev) (di g k p m bs) (xs.zip bits) f _ (ev g b _ a) v h
        have l : (xs.zip bits).map (fun x => quote x.1) = xs.map quote := by
          rw [show (fun x : Val × Bool => quote x.1) = quote ∘ Prod.fst from rfl,← List.map_map,
            List.map_fst_zip (by omega)]
        have r : (xs.zip bits).map Prod.snd = bits := List.map_snd_zip (by omega)
        rw [l,r] at s
        simp only [quote,quotesGet]
        exact .cons (.iota (.same _) (.same _) (.same _) (by simp [arm]) route (by simpa using len)) s

/-- The kernel reaches every result of the evaluator. -/
theorem evalStar {n t v} (h : eval d n [] t = .ok v) : Star t (quote v) := by
  have s := (sound (d := d) n).1 [] t v h
  rwa [scopeNil] at s

theorem normalizeStar {t u} (h : normalize d t = .ok u) : Star t u := by
  simp only [normalize,bindOK] at h
  obtain ⟨v,a,h⟩ := h
  split at h
  · cases h; exact evalStar a
  · exact (evalStar a).trans (normStar h)

/-- Both ways of computing an accepted closed term give the same term. -/
theorem agrees {q : Request} {t u w n} (ok : q.check d t = .ok ())
    (h : normalize d (expanded d t) = .ok u) (k : norm n (expanded d t) = .ok w) : u = w := by
  have s := normalizeStar h
  have nw := checkedNormal ok k
  have nu : normal u = true := by
    simp only [normalize,bindOK] at h
    obtain ⟨v,_,h⟩ := h
    split at h
    · rename_i e; cases h; exact e
    · exact completeForm h (Delta.noGlobals (Delta.expandedMulti ok s) rfl)
  exact ((s.join.symm).trans (normStar k).join).unique nu nw

#print axioms evalStar
#print axioms agrees
end UK3.Closed
