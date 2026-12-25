import research.B53.Conversion

/- The logical fragment. The interface assumes keys are from one fixed table.
   Grade validation and code generation are separate obligations. -/
namespace B53
open YutaRun.Direct (Tag)
def natK : Key := ⟨0,Tests.Direct.natD⟩
def lin : YutaUsage.Mode := .pass .linear
def many : YutaUsage.Mode := .pass .reuse

def domain (k : Key) (o : B52.Op) : Key := if o == .payload then natK else k

def replaceArg {k : Key} {j : Tag k.decl} (v : Pos k j → Term n)
    (i : Pos k j) (x : Term n) : Pos k j → Term n :=
  fun h => if h = i then x else v h

-- Each step extends the parent at the *original* position. The next
-- recursive result is never substituted for the child in the motive.
def telescope (k : Key) (p : Routes) (j : Tag k.decl) (M : Term n)
    (v : Pos k j → Term n) : List (Pos k j) → Term n
  | [] => M.app (.node k j v)
  | i::is =>
    let o := route k p j i
    let tail := telescope k p j (wk M) (replaceArg (wk ∘ v) i (.var 0)) is
    if o == .down then
      .pi .once .index (.ref k) (.pi .once lin (.app (wk M) (.var 0)) (wk tail))
    else .pi .once lin (.ref (domain k o)) tail

def methodTy (k : Key) (p : Routes) (M : Term n) (j : Tag k.decl) :=
  telescope k p j M (fun _ => .univ 0) (List.finRange _)

theorem subTel (σ : Sub n m) (k : Key) (p : Routes) (j : Tag k.decl)
    (M : Term n) (v : Pos k j → Term n) (is : List (Pos k j)) :
    sub σ (telescope k p j M v is) =
    telescope k p j (sub σ M) (sub σ ∘ v) is := by
  induction is generalizing n m with
  | nil => rfl
  | cons i is ih =>
    have e : sub (under σ) ∘ replaceArg (wk ∘ v) i (.var 0) =
        replaceArg (wk ∘ (sub σ ∘ v)) i (.var 0) := by
      funext h
      by_cases hi : h = i
      · subst h; simp [replaceArg]; rfl
      · simp [replaceArg,hi,sub_wk]
    simp only [telescope]
    split <;> simp only [sub,sub_wk,ih,e] <;> rfl

theorem subMethod (σ : Sub n m) (k : Key) (p : Routes) (M : Term n) (j : Tag k.decl) :
    sub σ (methodTy k p M j) = methodTy k p (sub σ M) j := by
  unfold methodTy; rw [subTel]; rfl

theorem renMethod (ρ : Ren n m) (k : Key) (p : Routes) (M : Term n) (j : Tag k.decl) :
    ren ρ (methodTy k p M j) = methodTy k p (ren ρ M) j := by
  simp only [← sub_var_ren,subMethod]

namespace Logic
abbrev G (n : Nat) := Fin n → Term n
def push (g : G n) (A : Term n) : G (n+1) := Fin.cases (wk A) (wk ∘ g)
def motiveTy (k : Key) (i : Nat) : Term n := .pi .many .index (.ref k) (.univ i)

inductive Has : {n : Nat} → G n → Term n → Term n → Prop where
  | var (i) : Has g (.var i) (g i)
  | univ : Has g (.univ i) (.univ (i+1))
  | pi : Has g A (.univ i) → Has (push g A) B (.univ j) →
      Has g (.pi c b A B) (.univ (max i j))
  | sigma : Has g A (.univ i) → Has (push g A) B (.univ j) →
      Has g (.sigma a b A B) (.univ (max i j))
  | lam : Has g A (.univ i) → Has (push g A) t B → Has g (.lam c b A t) (.pi c b A B)
  | app : Has g f (.pi c b A B) → Has g x A → Has g (.app f x) (inst B x)
  | pack : Has g (.sigma a b A B) (.univ i) → Has g x A → Has g y (inst B x) →
      Has g (.pack (.sigma a b A B) x y) (.sigma a b A B)
  | split : Has g x (.sigma a b A B) → Has (push g (.sigma a b A B)) M (.univ i) →
      Has (push (push g A) B) t (expose (.sigma a b A B) M) → Has g (.split x M t) (inst M x)
  | ref : Has g (.ref k) (.univ 0)
  | node {k : Key} {j : Tag k.decl} {xs : Pos k j → Term n} :
      (∀ i, Has g (xs i) (.ref (if (YutaRun.Direct.row k.decl j).get i == .param then natK else k))) →
      Has g (.node k j xs) (.ref k)
  | elim {k : Key} {f : Tag k.decl → Term n} : Has g M (motiveTy k i) →
      (∀ j, Has g (f j) (methodTy k p M j)) → Has g t (.ref k) →
      Has g (.elim k p M f t) (.app M t)
  | conv : Has g t A → Join A B → Has g t B

variable {n m : Nat} {g : G n} {h : G m} {t A : Term n}

def Weak (g : G n) (h : G m) (ρ : Ren n m) := ∀ i, h (ρ i) = ren ρ (g i)
theorem Weak.upOne {ρ : Ren n m} (p : Weak g h ρ) (B : Term n) :
    Weak (push g B) (push h (ren ρ B)) (up ρ) := by
  intro i
  cases i using Fin.cases with
  | zero => exact (ren_wk ρ B).symm
  | succ i => exact (congrArg wk (p i)).trans (ren_wk ρ _).symm

theorem Has.rename (a : Has g t A) {ρ : Ren n m} (w : Weak g h ρ) :
    Has h (ren ρ t) (ren ρ A) := by
  induction a generalizing m with
  | var i => rw [← w i]; exact .var _
  | univ => exact .univ
  | ref => exact .ref
  | pi _ _ x y => exact .pi (x w) (y (w.upOne _))
  | sigma _ _ x y => exact .sigma (x w) (y (w.upOne _))
  | lam _ _ x y => exact .lam (x w) (y (w.upOne _))
  | app _ _ x y => rw [ren_inst]; exact .app (x w) (y w)
  | pack _ _ _ i x y => exact .pack (i w) (x w) (by simpa only [ren_inst] using y w)
  | split _ _ _ x y z =>
    rw [ren_inst]
    exact .split (x w) (y (w.upOne _)) (by simpa only [ren_expose,ren] using z ((w.upOne _).upOne _))
  | node _ x => exact .node fun i => x i w
  | elim _ _ _ M s x =>
    exact .elim (M w) (fun j => by rw [← renMethod]; exact s j w) (x w)
  | conv _ eq x =>
    exact .conv (x w) (by simpa only [sub_var_ren] using eq.substitute (Term.var ∘ ρ))

def Maps (g : G n) (h : G m) (σ : Sub n m) := ∀ i, Has h (σ i) (sub σ (g i))
theorem Maps.upOne {σ : Sub n m} (p : Maps g h σ) (B : Term n) :
    Maps (push g B) (push h (sub σ B)) (under σ) := by
  intro i
  cases i using Fin.cases with
  | zero =>
    change Has _ (.var 0) (sub (under σ) (wk B))
    rw [sub_wk]; exact .var _
  | succ i =>
    change Has _ (wk (σ i)) (sub (under σ) (wk (g i)))
    rw [sub_wk]; exact (p i).rename (ρ := Fin.succ) (fun _ => rfl)

theorem Has.substitute (a : Has g t A) {σ : Sub n m} (w : Maps g h σ) :
    Has h (sub σ t) (sub σ A) := by
  induction a generalizing m with
  | var i => exact w i
  | univ => exact .univ
  | ref => exact .ref
  | pi _ _ x y => exact .pi (x w) (y (w.upOne _))
  | sigma _ _ x y => exact .sigma (x w) (y (w.upOne _))
  | lam _ _ x y => exact .lam (x w) (y (w.upOne _))
  | app _ _ x y => rw [sub_inst]; exact .app (x w) (y w)
  | pack _ _ _ i x y => exact .pack (i w) (x w) (by simpa only [sub_inst] using y w)
  | split _ _ _ x y z =>
    rw [sub_inst]
    exact .split (x w) (y (w.upOne _)) (by simpa only [sub_expose,sub] using z ((w.upOne _).upOne _))
  | node _ x => exact .node fun i => x i w
  | elim _ _ _ M s x =>
    exact .elim (M w) (fun j => by rw [← subMethod]; exact s j w) (x w)
  | conv _ eq x => exact .conv (x w) (eq.substitute _)
end Logic
end B53

namespace B53
open YutaRun.Direct (Tag row)
variable {k : Key} {j : Tag k.decl} {n : Nat}

theorem routeField (p : Routes) (i : Pos k j) :
    (route k p j i).field = (row k.decl j).get i := by
  have h := congrArg (fun bs : List YutaRun.Direct.Field => bs[i.val]?)
    (B52.original (policy k p) j)
  change ((ops k p j).map B52.Op.field)[i.val]? = _ at h
  rw [List.getElem?_map, List.getElem?_eq_getElem i.isLt] at h
  unfold route
  cases he : (ops k p j)[i.val]? <;> rw [he] at h
  · contradiction
  · exact Option.some.inj h

theorem afterField (p : Routes) (M : Term n) (v : Pos k j → Term n)
    (i : Pos k j) (x : Term n) (is : List (Pos k j)) :
    inst (telescope k p j (wk M) (replaceArg (wk ∘ v) i (.var 0)) is) x =
    telescope k p j M (replaceArg v i x) is := by
  have hv : sub (single x) ∘ replaceArg (wk ∘ v) i (.var 0) = replaceArg v i x := by
    funext a
    by_cases h : a = i
    · subst a; simp [replaceArg]; rfl
    · simp only [Function.comp_apply,replaceArg,ite_eq_right h]; exact inst_wk _ _
  unfold inst; rw [subTel,hv,show sub (single x) (wk M) = M from inst_wk _ _]

namespace Logic
-- One proof for any constructor arity, including nullary and mixed recursion.
theorem iota {g : G n} {p : Routes} {M : Term n} {l : Nat}
    {arms : Tag k.decl → Term n} {xs : Pos k j → Term n}
    (m : Has g M (motiveTy k l)) (s : ∀ a, Has g (arms a) (methodTy k p M a))
    (fields : ∀ i, Has g (xs i) (.ref (if (row k.decl j).get i == .param then natK else k))) :
    Has g (step k p j M arms xs) (.app M (.node k j xs)) := by
  suffices ∀ (is : List (Pos k j)) (v : Pos k j → Term n) (f : Term n),
      (∀ a, a ∉ is → v a = xs a) → Has g f (telescope k p j M v is) →
      Has g (feed k p j M arms xs f is) (.app M (.node k j xs)) from
    this _ (fun _ => .univ 0) _ (by simp) (s j)
  intro is
  induction is with
  | nil =>
    intro v f h hf
    rw [show v = xs from funext fun a => h a (by simp)] at hf
    exact hf
  | cons i is ih =>
    intro v f h hf
    have agree : ∀ a, a ∉ is → replaceArg v i (xs i) a = xs a := by
      intro a ha
      by_cases e : a = i
      · simp [replaceArg,e]
      · simp [replaceArg,e,h a (by simp [e,ha])]
    have field := fields i
    rw [← routeField p i] at field
    simp only [feed,telescope] at hf ⊢
    apply ih _ _ agree
    rw [← afterField]
    cases e : route k p j i <;> rw [e] at field hf
    · exact .app hf field
    · exact .app hf field
    · have recCall := Has.elim m s field
      have ap := Has.app hf field
      change Has g _ (.pi .once lin (.app (sub (single (xs i)) (wk M)) (xs i))
        (sub (under (single (xs i))) (wk _))) at ap
      rw [sub_wk, show sub (single (xs i)) (wk M) = M from inst_wk _ _] at ap
      have r := Has.app ap recCall
      rw [inst_wk] at r
      exact r
end Logic
end B53
