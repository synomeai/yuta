import K7.Check

namespace Yuta.K7.Conv

-- Directed beta computation, including congruence under both split binders.
inductive Path : {n : Nat} → Term n → Term n → Prop where
  | refl : Path t t
  | trans : Path t u → Path u v → Path t v
  | pi : Path A A' → Path B B' → Path (.pi k b A B) (.pi k b A' B')
  | lam : Path A A' → Path t t' → Path (.lam k b A t) (.lam k b A' t')
  | app : Path f f' → Path x x' → Path (.app f x) (.app f' x')
  | sigma : Path A A' → Path B B' → Path (.sigma b c A B) (.sigma b c A' B')
  | pack : Path S S' → Path x x' → Path y y' → Path (.pack S x y) (.pack S' x' y')
  | split : Path r r' → Path M M' → Path t t' → Path (.split r M t) (.split r' M' t')
  | beta : Path (.app (.lam k b A t) x) (inst t x)
  | openPair : Path (.split (.pack S x y) M t) (unpack t x y)

section
variable {n m : Nat} {t T : Term n} {Γ : Ctx n}

theorem Path.subst (h : Path t T) (σ : Sub n m) : Path (sub σ t) (sub σ T) := by
  induction h generalizing m with
  | refl => exact .refl
  | trans _ _ l r => exact .trans (l σ) (r σ)
  | pi _ _ a b => exact .pi (a σ) (b (under σ))
  | lam _ _ a b => exact .lam (a σ) (b (under σ))
  | app _ _ a b => exact .app (a σ) (b σ)
  | sigma _ _ a b => exact .sigma (a σ) (b (under σ))
  | pack _ _ _ a b c => exact .pack (a σ) (b σ) (c σ)
  | split _ _ _ r a b => exact .split (r σ) (a (under σ)) (b (under (under σ)))
  | beta => rw [sub_inst]; exact .beta
  | openPair => rw [sub_unpack]; exact .openPair

theorem reduces (fuel : Nat) (a : Term n) : Path a (reduce fuel a) := by
  induction fuel generalizing n with
  | zero => exact .refl
  | succ f ih =>
    cases a with
    | univ | var => exact .refl
    | pi => exact .pi (ih _) (ih _)
    | lam => exact .lam (ih _) (ih _)
    | sigma => exact .sigma (ih _) (ih _)
    | pack => exact .pack (ih _) (ih _) (ih _)
    | app g x =>
      apply Path.trans (.app (ih g) (ih x))
      rw [reduce]
      split
      · rename_i h; rw [h]; exact .trans .beta (ih _)
      · exact .refl
    | split r M t =>
      apply Path.trans (.split (ih r) .refl .refl)
      rw [reduce]
      split
      · rename_i h; rw [h]; exact .trans .openPair (ih _)
      · exact .split .refl (ih _) (ih _)

def Join (a b : Term n) := ∃ z, Path a z ∧ Path b z

end

-- Only expose a head or compare via a common reduct, never cast on demand.
inductive Typed : {n : Nat} → Ctx n → Term n → Term n → Prop where
  | univ : Typed Γ (.univ i) (.univ (i+1))
  | var (i) : Typed Γ (.var i) (lookup Γ i)
  | pi : Typed Γ A S → Path S (.univ i) → Typed (.bind Γ b A) B T → Path T (.univ j) →
      Typed Γ (.pi k b A B) (.univ (max i j))
  | sigma : Typed Γ A S → Path S (.univ i) → Typed (.bind Γ b A) B T → Path T (.univ j) →
      Typed Γ (.sigma b c A B) (.univ (max i j))
  | lam : Typed Γ A S → Path S (.univ i) → Typed (.bind Γ b A) t B →
      Typed Γ (.lam k b A t) (.pi k b A B)
  | app : Typed Γ f F → Path F (.pi k b A B) → Typed Γ x X → Join X A →
      Typed Γ (.app f x) (inst B x)
  | pack : Typed Γ S U → Path U (.univ i) → Path S (.sigma b c A B) →
      Typed Γ x X → Join X A → Typed Γ y Y → Join Y (inst B x) →
      Typed Γ (.pack S x y) S
  | split : Typed Γ r R → Path R (.sigma b c A B) →
      Typed (.bind Γ .linear (.sigma b c A B)) M U → Path U (.univ i) →
      Typed (.bind (.bind Γ b A) c B) t T → Join T (expose (.sigma b c A B) M) →
      Typed Γ (.split r M t) (inst M r)

variable {n : Nat} {t T : Term n} {Γ : Ctx n} {view : View}
def Computes (view : View) := ∀ {n} (a : Term n), Path a (view a)

theorem viewed (v : Computes view) {a : Option (Term n)}
    (e : (view <$> a) = some t) : ∃ u, a = some u ∧ Path u t := by
  cases a with
  | none => contradiction
  | some u => cases e; exact ⟨_,rfl,v u⟩

theorem meets (v : Computes view) (e : view t = view T) : Join t T :=
  ⟨view t,v t,by rw [e]; exact v T⟩

private theorem guarded {p : Prop} [Decidable p] {u v : Term n}
    (e : (if p then some u else none) = some v) : p ∧ u = v := by
  split at e <;> simp_all

theorem sound (v : Computes view) (e : inferWith view Γ t = some T) : Typed Γ t T := by
  induction t with
  | univ => cases e; exact .univ
  | var => cases e; exact .var _
  | pi _ _ _ _ a b =>
    rw [inferWith] at e
    split at e <;> try contradiction
    rename_i l r
    obtain ⟨_,i,p⟩ := viewed v l
    obtain ⟨_,j,q⟩ := viewed v r
    cases e; exact .pi (a i) p (b j) q
  | sigma _ _ _ _ a b =>
    rw [inferWith] at e
    split at e <;> try contradiction
    rename_i l r
    obtain ⟨_,i,p⟩ := viewed v l
    obtain ⟨_,j,q⟩ := viewed v r
    cases e; exact .sigma (a i) p (b j) q
  | lam _ _ _ _ a b =>
    rw [inferWith] at e
    split at e <;> try contradiction
    rename_i l r
    obtain ⟨_,i,p⟩ := viewed v l
    cases e; exact .lam (a i) p (b r)
  | app _ x a b =>
    rw [inferWith] at e
    split at e <;> try contradiction
    rename_i l r
    obtain ⟨F,i,p⟩ := viewed v l
    obtain ⟨eq,rfl⟩ := guarded e
    obtain ⟨_,h,q⟩ := viewed v r
    rw [eq] at q
    exact .app (a i) p (b h) ⟨_,q,v _⟩
  | pack S x y a b c =>
    rw [inferWith] at e
    split at e <;> try contradiction
    rename_i head u l r
    obtain ⟨_,i,p⟩ := viewed v u
    obtain ⟨⟨ex,ey⟩,rfl⟩ := guarded e
    have path : Path S (view S) := v S
    rw [head] at path
    exact .pack (a i) p path (b l) (meets v ex) (c r) (meets v ey)
  | split _ _ _ r a b =>
    rw [inferWith] at e
    split at e <;> try contradiction
    rename_i hr
    dsimp only at e
    split at e <;> try contradiction
    rename_i hm ht
    obtain ⟨_,i,p⟩ := viewed v hr
    obtain ⟨_,j,q⟩ := viewed v hm
    obtain ⟨eq,rfl⟩ := guarded e
    exact .split (r i) p (a j) q (b ht) (meets v eq)

open Mixed
inductive Context : {n : Nat} → Ctx n → Prop where
  | nil : Context .nil
  | bind : Context Δ → Typed Δ A S → Path S (.univ i) →
      (∃ z, Path A z ∧ (many b = true → shareable z = true)) → Context (.bind Δ b A)

theorem contextSound (v : Computes view) (h : contextOK view Γ = true) : Context Γ := by
  induction Γ with
  | nil => exact .nil
  | bind g b A ih =>
    rw [contextOK] at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨prev,permission⟩,_⟩,ty⟩ := h
    split at ty <;> try contradiction
    rename_i eq
    obtain ⟨_,i,p⟩ := viewed v eq
    exact .bind (ih prev) (sound v i) p ⟨view A,v A,by
      intro m; simp_all [permits]⟩

theorem checked {f : Nat} {p : Plan n} (e : check f Γ t = some (T,p)) :
    Context Γ ∧ Typed Γ t T ∧
    ∃ d, scan (fun x => reduce f x) Γ t = some (d,p) ∧ OK (modes Γ) d := by
  let norm : View := fun a => reduce f a
  have comp : Computes norm := fun a => reduces f a
  change checkWith norm Γ t = _ at e
  unfold checkWith at e
  cases ht : inferWith norm Γ t <;> cases hs : scan norm Γ t <;>
    simp [ht,hs,guard] at e
  rename_i pair
  obtain ⟨d,q⟩ := pair
  split at e <;> try contradiction
  rename_i valid
  simp at e
  split at e <;> try contradiction
  rename_i ok
  cases e
  exact ⟨contextSound comp valid.1,sound comp ht,d,rfl,ok⟩

end Yuta.K7.Conv
