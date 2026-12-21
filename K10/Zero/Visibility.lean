import K10.Zero.Check

namespace Yuta.K10.Z
open K1 UseTree

-- Free references in the uncompressed plan that survive projection.
def reads {n : Nat} : K7.Plan n → Fin n → Bool
  | .missing, _ => false
  | .var j, i => i == j
  | .lam _ q, i => reads q i.succ
  | .app q r, i => reads q i || reads r i
  | .pack b c q r, i => (b && reads q i) || (c && reads r i)
  | .split _ _ q r, i => reads q i || reads r i.succ.succ

def silent (x : UseTree.Tree n) (q : K7.Plan n) : Prop :=
  ∀ i, (demand x i).get 1 = 0 → reads q i = false

theorem boundDemand (x : UseTree.Tree (n+1)) (i : Fin n) :
    demand (.bind x) i = demand x i.succ := by
  simp only [demand,uses,eval,tailBasis]

private theorem zeroSum (a b : Q) (h : a+b = 0) : a = 0 ∧ b = 0 := by
  cases a <;> cases b <;> first | decide | contradiction

private theorem scaled (b : Mode) (a : Q)
    (h : (weight b).get 1 * a = 0) (k : live b = true) : a = 0 := by
  cases b with
  | index => contradiction
  | pass b => cases b <;> cases a <;> first | rfl | contradiction

private theorem argSilent {n : Nat} {g : Ctx n} {x : Term n}
    (b : Mode) (ih : ∀ {t q}, scan g x = some (t,q) → silent t q)
    {v r} (h : argument b (fun _ => scan g x)
      = some (v,r)) :
    live b = true → silent v r := by
  cases b with
  | index => intro h; contradiction
  | pass => exact fun _ => ih h

theorem scanSilent {n : Nat} {g : Ctx n} {x : Term n} {t q}
    (h : scan g x = some (t,q)) : silent t q := by
  induction x with
  | univ | pi | sigma => simp only [scan,Option.some.injEq,Prod.mk.injEq] at h
                         obtain ⟨rfl,rfl⟩ := h
                         exact fun _ _ => rfl
  | var j =>
    cases h
    intro i a
    by_cases e : i = j
    · subst i
      simp only [demand,uses,eval,basis,ite_true] at a
      contradiction
    · simp [reads,e]
  | lam k b a x _ ih =>
    rw [scan] at h
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨v,r⟩,hv,_,_,_,_,h⟩ := h
    cases h
    intro i z
    rw [boundDemand] at z
    exact ih hv _ z
  | app f x ih jh =>
    rw [scan] at h
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    obtain ⟨a,_,h⟩ := h
    split at h <;> try contradiction
    rename_i k b A B _
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨⟨u,p⟩,hu,⟨v,r⟩,hv,h⟩ := h
    cases h
    intro i z
    have w := zeroSum ((demand u i).get 1) ((weight b).get 1 * (demand v i).get 1) z
    split
    · rename_i l
      have hr := argSilent b jh hv l i (scaled _ _ w.2 l)
      simp only [reads,ih hu i w.1,hr,Bool.or_self]
    · exact ih hu i w.1
  | pack s x y _ ih jh =>
    rw [scan] at h
    split at h <;> try contradiction
    rename_i b c A B _
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    obtain ⟨⟨u,p⟩,hu,⟨v,r⟩,hv,h⟩ := h
    cases h
    intro i z
    have w := zeroSum ((weight b).get 1 * (demand u i).get 1)
      ((weight c).get 1 * (demand v i).get 1) z
    simp only [reads,Bool.or_eq_false_iff]
    constructor
    · cases l : live b with
      | false => rfl
      | true => exact argSilent b ih hu l i (scaled _ _ w.1 l)
    · cases l : live c with
      | false => rfl
      | true => exact argSilent c jh hv l i (scaled _ _ w.2 l)
  | split x m y ih _ jh =>
    rw [scan] at h
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    obtain ⟨a,_,h⟩ := h
    split at h <;> try contradiction
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨⟨u,p⟩,hu,⟨v,r⟩,hv,_,_,h⟩ := h
    cases h
    intro i z
    have w := zeroSum ((demand u i).get 1) ((demand (.bind (.bind v)) i).get 1) z
    rw [boundDemand,boundDemand] at w
    simp only [reads,ih hu i w.1,jh hv _ w.2,Bool.or_self]

theorem indexSilent {g : Ctx n} {x : Term n} {t q}
    (h : scan g x = some (t,q)) (i : Fin n) (ok : accepts .index (demand t i) = true) :
    reads q i = false := by
  have z : demand t i = 0 := (accepts_iff _ _).mp ok
  exact scanSilent h i (by rw [z]; rfl)

theorem indexLambda {g : Ctx n} {x : Term (n+1)} {a : Term n} {t q}
    (h : scan g (.lam k .index a x) = some (t,q)) :
    ∃ body, q = .lam false body ∧ reads body 0 = false := by
  rw [scan] at h
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at h
  obtain ⟨⟨v,r⟩,hv,_,ok,_,_,h⟩ := h
  cases h
  exact ⟨r,rfl,indexSilent hv 0 (by simpa [guard] using ok)⟩

-- Split binds the second field at slot 0 and the first at slot 1.
theorem indexSplit {g : Ctx n} {x : Term n} {m : Term (n+1)} {y : Term (n+2)} {t q}
    {a : Term n} {b : Term (n+1)} {l r}
    (head : (norm <$> inferWith norm g x) = some (.sigma l r a b))
    (h : scan g (.split x m y) = some (t,q)) :
    ∃ p body, q = .split (live l) (live r) p body ∧
      (l = .index → reads body 1 = false) ∧ (r = .index → reads body 0 = false) := by
  simp only [scan,head,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
  obtain ⟨_,e,h⟩ := h
  cases e
  simp only [Option.bind_eq_some_iff] at h
  obtain ⟨⟨u,p⟩,hu,⟨v,w⟩,hv,_,ok,h⟩ := h
  cases h
  simp [guard] at ok
  exact ⟨_,_,rfl,fun e => indexSilent hv 1 (e ▸ ok.2),fun e => indexSilent hv 0 (e ▸ ok.1)⟩
end Yuta.K10.Z
