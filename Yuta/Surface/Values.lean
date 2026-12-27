import Yuta.Surface.Image
import Yuta.Kernel.OneContext.Placed
import Yuta.Surface.Meaning

/-! Values of the source and closed kernel terms. `At K v t A` says that the
value `v` is what the term `t` of the type `A` says: the same constructor with
such fields, a pair of such parts, or a function that gives such results for
such arguments. A function can be given to a function, so the relation counts
down: at `K` it asks a function only for results that cost less than `K`. A
proof of an equation says nothing, whatever term it is. -/
namespace OneContext.Moves
open UK2 UK2.Expr UK3
open Many (erase eraseSub Each)

/-! ### Equal types have equal parts -/

theorem Ev.app {t u x y} (h : Ev t u) (k : Ev x y) : Ev (.app t x) (.app u y) := by
  simp only [Ev,erase] at *; exact h.app k
theorem Ev.inst {a b x y} (h : Ev a b) (k : Ev x y) : Ev (UK2.subst [x] a) (UK2.subst [y] b) := by
  simp only [Ev,eraseSub]; exact Even.inst h (.cons k .nil)
theorem Ev.beta {k m a t x} : Ev (.app (.lam k m a t) x) (UK2.subst [x] t) := by
  simp only [Ev,erase,eraseSub]; exact ⟨_,.par (.beta (.same _) (.same _)) .refl,.refl⟩
theorem Ev.ofPi {k b k' b' a a' t t'} (h : Ev (.pi k b a t) (.pi k' b' a' t')) : Ev a a' ∧ Ev t t' := by
  simp only [Ev,erase] at *; exact h.pi
theorem Ev.ofSigma {k b k' b' a a' t t'} (h : Ev (.sigma k b a t) (.sigma k' b' a' t')) : Ev a a' ∧ Ev t t' := by
  simp only [Ev,erase] at *; exact h.sigma
theorem Ev.ofFam {k l xs ys} (h : Ev (.fam k xs) (.fam l ys)) : k = l ∧ Each Ev xs ys := by
  simp only [Ev,erase] at h; exact h.ofFam.imp_right (Many.mapEach (E := Even) (f := erase))
theorem Ev.ofIntro {k l i j xs ys} (h : Ev (.intro k i xs) (.intro l j ys)) : k = l ∧ i = j ∧ Each Ev xs ys := by
  simp only [Ev,erase] at h
  obtain ⟨a,b,c⟩ := h.ofIntro
  exact ⟨a,b,Many.mapEach (E := Even) (f := erase) c⟩
theorem Ev.ofPack {S x y S' x' y'} (h : Ev (.pack S x y) (.pack S' x' y')) : Ev x x' ∧ Ev y y' := by
  simp only [Ev,erase] at h
  obtain ⟨_,l,r⟩ := h
  obtain ⟨_,_,_,rfl,a,b⟩ := l.pack
  obtain ⟨_,_,_,e,c,d⟩ := r.pack
  cases e; exact ⟨a.trans c.symm,b.trans d.symm⟩
/-- Types of different forms are not equal. -/
theorem Ev.piFam {k b a t l xs} (h : Ev (.pi k b a t) (.fam l xs)) : False := by
  simp only [Ev,erase] at h; cases h.head (h := (1,"")) (h' := (3,l)) rfl rfl
theorem Ev.piSigma {k b a t k' b' a' t'} (h : Ev (.pi k b a t) (.sigma k' b' a' t')) : False := by
  simp only [Ev,erase] at h; cases h.head (h := (1,"")) (h' := (2,"")) rfl rfl
theorem Ev.sigmaFam {k b a t l xs} (h : Ev (.sigma k b a t) (.fam l xs)) : False := by
  simp only [Ev,erase] at h; cases h.head (h := (2,"")) (h' := (3,l)) rfl rfl

end OneContext.Moves

namespace Surface.Reread
open UK2 UK2.Expr UK3
open _root_.Param (Sig Declared Decl)
open OneContext.Many (erase eraseSub Each)
open OneContext.Moves (Even El Ty Vals Shut Ev First indicesAt fieldsAt resultAt raisesPlug)
open Meaning (evalAt applyAt)

/-- What the kernel's names stand for in the source. -/
structure Marks where
  /-- The constructor of a family with a given number. -/
  ctor : String → Nat → String → Prop
  /-- The families that are equations. -/
  eq : String → Prop

/-! ### Proofs -/

/-- A type whose values are proofs of equations and nothing else. -/
inductive Proofs (s : Sig) (M : Marks) : Expr → Prop
  | eq : Ev A (.fam k ix) → M.eq k → Proofs s M A
  | pi : Ev A (.pi k m X B) → (∀ u, Shut u → El s.fams u X → Proofs s M (UK2.subst [u] B)) → Proofs s M A
  | sigma : Ev A (.sigma k m X B) → Proofs s M X → (∀ u, Shut u → El s.fams u X → Proofs s M (UK2.subst [u] B)) → Proofs s M A

section
variable {s : Sig} {M : Marks} {A B X t u x y : Expr}
theorem Proofs.conv (h : Proofs s M A) (e : Ev B A) : Proofs s M B := by
  cases h with
  | eq a b => exact .eq (e.trans a) b
  | pi a b => exact .pi (e.trans a) b
  | sigma a b c => exact .sigma (e.trans a) b c
theorem Proofs.ofPi {k m} (h : Proofs s M (.pi k m X B)) (sh : Shut u) (j : El s.fams u X) : Proofs s M (UK2.subst [u] B) := by
  cases h with
  | eq a => exact a.piFam.elim
  | sigma a => exact a.piSigma.elim
  | pi a b => obtain ⟨p,q⟩ := a.ofPi; exact (b u sh (j.conv p)).conv (q.inst (.refl _))
theorem Proofs.ofSigma {k m} (h : Proofs s M (.sigma k m X B)) : Proofs s M X ∧ ∀ u, Shut u → El s.fams u X → Proofs s M (UK2.subst [u] B) := by
  cases h with
  | eq a => exact a.sigmaFam.elim
  | pi a => exact a.symm.piSigma.elim
  | sigma a b c => obtain ⟨p,q⟩ := a.ofSigma; exact ⟨b.conv p,fun u sh j => (c u sh (j.conv p)).conv (q.inst (.refl _))⟩
theorem Proofs.ofFam {k ix} (h : Proofs s M (.fam k ix)) : M.eq k := by
  cases h with
  | pi a => exact a.symm.piFam.elim
  | sigma a => exact a.symm.sigmaFam.elim
  | eq a b => obtain ⟨rfl,_⟩ := a.ofFam; exact b

end

/-! ### Values -/

abbrev Acts := Meaning.Val → Expr → Expr → Prop
mutual
inductive Rel (s : Sig) (M : Marks) (F : Acts) : Meaning.Val → Expr → Expr → Prop
  | proof : Proofs s M A → Rel s M F .proof t A
  | pair : Ev A (.sigma k m X B) → Ev t (.pack S x y) → Rel s M F a x X → Rel s M F b y (UK2.subst [x] B) → Rel s M F (.pair a b) t A
  | con : Ev A (.fam k ix) → Ev t (.intro k j ys) → M.ctor k j c → s.find k = some g → g.shape.rows[j]? = some r →
      Rels s M F vs (ix.take g.params).reverse ((r.fields.drop g.params).map (Field.binding k)) (ys.drop g.params) → Rel s M F (.con c vs) t A
  | fn : Ev A (.pi k m X B) → F (.fn h ρ ps b) t A → Rel s M F (.fn h ρ ps b) t A
/-- Values for the binders `bs`, below the values `seen`. -/
inductive Rels (s : Sig) (M : Marks) (F : Acts) : List Meaning.Val → List Expr → Ctx → List Expr → Prop
  | nil : Rels s M F [] seen [] []
  | cons : Rel s M F v y (UK2.subst seen b.ty) → Rels s M F vs (y::seen) bs ys → Rels s M F (v::vs) seen (b::bs) (y::ys)
end

variable {s : Sig} {M : Marks} {A B X t u x y : Expr} {F G : Acts} {v : Meaning.Val}
theorem Rel.conv (hF : ∀ {v t A t' A'}, F v t A → Ev t' t → Ev A' A → F v t' A') (h : Rel s M F v t A) (e : Ev u t) (e' : Ev B A) : Rel s M F v u B := by
  cases h with
  | proof a => exact .proof (a.conv e')
  | pair a b c d => exact .pair (e'.trans a) (e.trans b) c d
  | con a b c d f g => exact .con (e'.trans a) (e.trans b) c d f g
  | fn a b => exact .fn (e'.trans a) (hF b e e')
theorem Rels.conv (hF : ∀ {v t A t' A'}, F v t A → Ev t' t → Ev A' A → F v t' A') : ∀ {vs seen seen' bs ys ys'}, Rels s M F vs seen bs ys →
    Each Ev seen' seen → Each Ev ys' ys → Rels s M F vs seen' bs ys'
  | _,_,_,_,_,_,.nil,_,.nil => .nil
  | _,_,_,_,_,_,.cons a b,e,.cons p q => .cons (a.conv hF p (by
      simp only [Ev,eraseSub]; exact Even.inst (.refl _) (OneContext.Many.eachMap e))) (b.conv hF (.cons p e) q)
theorem Rels.retype (hF : ∀ {v t A t' A'}, F v t A → Ev t' t → Ev A' A → F v t' A') : ∀ {vs seen bs cs ys}, Rels s M F vs seen bs ys →
    OneContext.Moves.SameTypes bs cs → Rels s M F vs seen cs ys
  | _,_,[],[],_,.nil,_ => .nil
  | _,_,_::_,_::_,_,.cons a b,.cons e r => .cons (a.conv hF (.refl _) (e.at_ _).symm) (b.retype hF r)

mutual
theorem Rel.mono (h : ∀ v t A, F v t A → G v t A) : ∀ {v t A}, Rel s M F v t A → Rel s M G v t A
  | _,_,_,.proof a => .proof a
  | _,_,_,.pair a b c d => .pair a b (Rel.mono h c) (Rel.mono h d)
  | _,_,_,.con a b c d e f => .con a b c d e (Rels.mono h f)
  | _,_,_,.fn a b => .fn a (h _ _ _ b)
theorem Rels.mono (h : ∀ v t A, F v t A → G v t A) : ∀ {vs seen bs ys}, Rels s M F vs seen bs ys → Rels s M G vs seen bs ys
  | _,_,_,_,.nil => .nil
  | _,_,_,_,.cons a b => .cons (Rel.mono h a) (Rels.mono h b)
end

/-- What a run of `n` nested steps can cost. -/
def cost : Nat → Nat
  | 0 => 0
  | n+1 => (n+2)*(cost n+1)
theorem costStep (n) : cost (n+1) = n*(cost n+1)+2*(cost n+1) := by simp only [cost,Nat.add_mul]
theorem costMono {n m} (h : n ≤ m) : cost n ≤ cost m := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step m _ ih => change _ ≤ cost (m+1); have := costStep m; have := Nat.zero_le (m*(cost m+1)); omega

variable (s M) (all : List Module)
/-- `v` is what `t` says, for all that costs less than `K`. -/
def At (K : Nat) : Meaning.Val → Expr → Expr → Prop :=
  Rel s M fun v t A => ∀ {k m X B}, Ev A (.pi k m X B) → ∀ J n (_ : J+cost n < K) {w u r}, Shut u → El s.fams u X → At (J+cost n) w u X →
    applyAt all n v [w] = some r → At J r (.app t u) (UK2.subst [u] B)
termination_by K
decreasing_by all_goals omega

/-- What `At K` asks of a function. -/
def Gives (K : Nat) : Acts := fun v t A => ∀ {k m X B}, Ev A (.pi k m X B) → ∀ J n (_ : J+cost n < K) {w u r}, Shut u → El s.fams u X → At s M all (J+cost n) w u X →
    applyAt all n v [w] = some r → At s M all J r (.app t u) (UK2.subst [u] B)
variable {s M all}
theorem At.eq {K} : At s M all K = Rel s M (Gives s M all K) := by rw [At]; rfl

theorem At.both (K) : (∀ {v t A t' A'}, At s M all K v t A → Ev t' t → Ev A' A → At s M all K v t' A') := by
  induction K using Nat.strongRecOn with
  | ind K ih =>
    intro v t A t' A' h e e'
    rw [At.eq] at h ⊢
    refine h.conv (fun {v t A t' A'} f e e' k m X B q J n lt w u r sh j a p => ?_) e e'
    exact ih J (by omega) (f (e'.symm.trans q) J n lt sh j a p) (e.app (.refl _)) (.refl _)
theorem At.conv {K} (h : At s M all K v t A) (e : Ev u t) (e' : Ev B A) : At s M all K v u B := At.both K h e e'
theorem Gives.conv {K v t A t' A'} (f : Gives s M all K v t A) (e : Ev t' t) (e' : Ev A' A) : Gives s M all K v t' A' :=
  fun q J n lt _ _ _ sh j a p => (f (e'.symm.trans q) J n lt sh j a p).conv (e.app (.refl _)) (.refl _)
theorem givesConv {K} : ∀ {v t A t' A'}, Gives s M all K v t A → Ev t' t → Ev A' A → Gives s M all K v t' A' := fun f e e' => Gives.conv f e e'
theorem Gives.down {J K} (le : J ≤ K) (h : Gives s M all K v t A) : Gives s M all J v t A := fun q I n lt => h q I n (by omega)
theorem At.down {J K} (le : J ≤ K) (h : At s M all K v t A) : At s M all J v t A := by
  rw [At.eq] at h ⊢; exact h.mono fun _ _ _ => Gives.down le

theorem applyProof {n vs} : applyAt all n .proof vs = some .proof := by cases n <;> cases vs <;> simp [applyAt]
/-- A function that is applied. -/
theorem At.app {K J n k m w r} (h : At s M all K v t (.pi k m X B)) (lt : J+cost n < K) (sh : Shut u) (j : El s.fams u X) (a : At s M all (J+cost n) w u X)
    (p : applyAt all n v [w] = some r) : At s M all J r (.app t u) (UK2.subst [u] B) := by
  rw [At.eq] at h
  cases h with
  | proof h => rw [applyProof] at p; cases p; rw [At.eq]; exact .proof (h.ofPi sh j)
  | pair h => exact h.piSigma.elim
  | con h => exact h.piFam.elim
  | fn _ f => exact f (.refl _) J n lt sh j a p

/-! ### What a value of a type is -/

theorem At.proof {K} (h : Proofs s M A) : At s M all K .proof t A := by rw [At.eq]; exact .proof h
theorem At.ofPi {K k m} (h : At s M all K v t (.pi k m X B)) : (v = .proof ∧ Proofs s M (.pi k m X B)) ∨ ∃ h ρ ps b, v = .fn h ρ ps b := by
  rw [At.eq] at h
  cases h with
  | proof h => exact .inl ⟨rfl,h⟩
  | pair h => exact h.piSigma.elim
  | con h => exact h.piFam.elim
  | fn => exact .inr ⟨_,_,_,_,rfl⟩
theorem At.pair {K k m S a b} (p : At s M all K a x X) (q : At s M all K b y (UK2.subst [x] B)) : At s M all K (.pair a b) (.pack S x y) (.sigma k m X B) := by
  rw [At.eq] at p q ⊢; exact .pair (.refl _) (.refl _) p q
theorem At.ofSigma {K k m S} (h : At s M all K v (.pack S x y) (.sigma k m X B)) : (v = .proof ∧ Proofs s M (.sigma k m X B)) ∨
    ∃ a b, v = .pair a b ∧ At s M all K a x X ∧ At s M all K b y (UK2.subst [x] B) := by
  rw [At.eq] at h
  cases h with
  | proof h => exact .inl ⟨rfl,h⟩
  | fn h => exact h.symm.piSigma.elim
  | con h => exact h.sigmaFam.elim
  | pair e e' p q =>
    obtain ⟨a,b⟩ := e.ofSigma
    obtain ⟨c,d⟩ := e'.ofPack
    exact .inr ⟨_,_,rfl,At.conv (At.eq ▸ p) c a,At.conv (At.eq ▸ q) d (b.inst c)⟩
/-- Values for the binders `bs`, below the values `seen`. -/
abbrev Ats (s : Sig) (M : Marks) (all : List Module) (K : Nat) := Rels s M (Gives s M all K)
theorem Ats.cons {K vs seen b bs ys} (h : At s M all K v y (UK2.subst seen b.ty)) (k : Ats s M all K vs (y::seen) bs ys) : Ats s M all K (v::vs) seen (b::bs) (y::ys) :=
  Rels.cons (At.eq ▸ h) k
theorem Ats.down {J K vs seen bs ys} (le : J ≤ K) (h : Ats s M all K vs seen bs ys) : Ats s M all J vs seen bs ys := h.mono fun _ _ _ => Gives.down le
theorem relsBelow {F : Acts} {as : List Expr} : ∀ {vs bs xs ys}, Rels s M F vs xs (tel (raises (plug as) xs.length) bs) ys ↔ Rels s M F vs (xs ++ as) bs ys
  | [],[],_,_ => ⟨fun h => by cases h; exact .nil,fun h => by cases h; exact .nil⟩
  | _::_,[],_,_ => by constructor <;> (intro h; cases h)
  | [],_::_,_,_ => by constructor <;> (intro h; cases h)
  | _::_,b::bs,xs,ys => by
    constructor
    · intro h
      cases h with
      | cons p q => exact .cons (by rw [← raisesPlug]; exact p) (relsBelow (xs := _::xs).mp q)
    · intro h
      cases h with
      | cons p q => exact .cons (by show Rel _ _ _ _ _ (UK2.subst xs (UK3.run _ b.ty)); rw [raisesPlug]; exact p) (relsBelow (xs := _::xs).mpr q)

/-- A constructor with the fields `ys`, in a type with the first arguments `as`. -/
theorem At.con {K k j c g r as as' ix ys vs} (m : M.ctor k j c) (found : s.find k = some g) (tag : g.shape.rows[j]? = some r) (size : as.length = g.params)
    (h : Ats s M all K vs [] (fieldsAt g k as r) ys) (size' : as'.length = g.params) : At s M all K (.con c vs) (.intro k j (as' ++ ys)) (.fam k (as ++ ix)) := by
  rw [At.eq]
  refine .con (.refl _) (.refl _) m found tag ?_
  rw [← size,List.take_left,size,← size',List.drop_left,size']
  exact relsBelow (xs := []).mp h
theorem At.ofFam {K k k' j as as' ix ys} (ne : ¬ M.eq k) (h : At s M all K v (.intro k' j (as' ++ ys)) (.fam k (as ++ ix)))
    (size : ∀ g, s.find k = some g → as.length = g.params) (size' : k' = k → as'.length = as.length) :
    ∃ c vs g r, v = .con c vs ∧ M.ctor k j c ∧ s.find k = some g ∧ g.shape.rows[j]? = some r ∧ Ats s M all K vs [] (fieldsAt g k as r) ys := by
  rw [At.eq] at h
  cases h with
  | proof h => exact (ne h.ofFam).elim
  | pair h => exact h.symm.sigmaFam.elim
  | fn h => exact h.symm.piFam.elim
  | @con _ _ _ _ _ _ _ g₀ _ _ e e' c f g h =>
    obtain ⟨rfl,u⟩ := e.ofFam
    obtain ⟨same,rfl,w⟩ := e'.ofIntro
    refine ⟨_,_,_,_,rfl,c,f,g,(relsBelow (xs := [])).mpr ?_⟩
    have size := size _ f
    have size' := (size' same).trans size
    have u := u.take g₀.params
    have w := w.drop g₀.params
    rw [← size,List.take_left,size] at u
    rw [← size',List.drop_left,size'] at w
    exact h.conv (@givesConv _ _ _ K) u.reverse w

/-! ### Applying to several arguments -/

theorem applyNil {n f} : applyAt all n f [] = some f := by cases n <;> simp [applyAt]
theorem applySplit {n home vars ps b v vs r} (h : applyAt all n (.fn home vars ps b) (v::vs) = some r) :
    ∃ m g, n = m+1 ∧ applyAt all (m+1) (.fn home vars ps b) [v] = some g ∧ applyAt all m g vs = some r := by
  cases n with
  | zero => simp [applyAt] at h
  | succ n =>
    refine ⟨n,?_⟩
    rw [applyAt.eq_def] at h
    dsimp only at h
    split at h
    · cases h
    · obtain ⟨g,p,q⟩ := Option.bind_eq_some_iff.mp h
      exact ⟨g,rfl,by rw [applyAt.eq_def]; dsimp only; rw [show evalAt all n home _ b = some g from p]; exact applyNil,q⟩
    · refine ⟨_,rfl,?_,h⟩
      rw [applyAt.eq_def]; dsimp only
      split
      · rename_i e; cases e
      · rename_i no _ _ e; cases e; exact (no rfl).elim
      · rename_i e; cases e; exact applyNil
end Surface.Reread

namespace Surface.Reread
open UK2 UK3
open _root_.Param (Sig)
open OneContext.Moves (Ev Shut El)
variable {s : Sig} {M : Marks} {all : List Module}

/-- Equal members of `A`, functions at every closed argument. -/
inductive Meets (s : Sig) : Expr → Expr → Expr → Prop where
  | same : Ev l r → Meets s A l r
  | each : Ev A (.pi k m X B) → (∀ u, Shut u → El s.fams u X → Meets s (UK2.subst [u] B) (.app l u) (.app r u)) → Meets s A l r

/-- What is equal at every argument has the same values. -/
theorem At.meets {A l r} (h : Meets s A l r) : ∀ {K w}, At s M all K w r A → At s M all K w l A := by
  induction h with
  | same e => exact fun j => j.conv e (.refl _)
  | each e _ ih =>
    intro K w j
    have j := j.conv (.refl _) e.symm
    refine At.conv ?_ (.refl _) e
    rcases j.ofPi with ⟨rfl,p⟩ | ⟨_,_,_,_,rfl⟩
    · exact .proof p
    · rw [At.eq]
      refine .fn (.refl _) fun {k' m' X B} e' J n lt w u r sh i a ap => ?_
      obtain ⟨eX,eB⟩ := e'.ofPi
      have i' := i.conv eX.symm
      exact (ih u sh i' (j.app lt sh i' (a.conv (.refl _) eX) ap)).conv (.refl _) (eB.inst (.refl _)).symm

end Surface.Reread
