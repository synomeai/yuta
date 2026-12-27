import Yuta.Surface.Judgement

/-! Soundness of a source derivation, independently of the comparison algorithm. -/
namespace Surface.Reread.Judgement
open UK2 UK3
open OneContext.Moves (Ev El Shut Ty Vals fieldsAt)
open Meaning (evalAt applyAt)
open _root_.Param (Declared)

variable {D : Language} {Φ : Facts} {Γ Δ : Context} {all : List Module} {home : String}
  {K N J : Nat} {ρ σ : List (String × Meaning.Val)} {a b u t : Expr} {w : Meaning.Val} {e : Syn}

theorem Equal.sound (h : Equal Φ a b) (ok : TrueAt Φ) : Ev a b := by
  induction h with
  | compute q => exact q
  | fact i => exact ok _ i
  | symm _ ih => exact ih.symm
  | trans _ _ i j => exact i.trans j
  | app _ _ i j => exact i.app j
  | inst _ _ i j => exact i.inst j

theorem Same.sound (h : Same D Φ a t u) (ok : TrueAt Φ) : Meets D.sig a t u := by
  induction h with
  | equal q => exact .same (q.sound ok)
  | each q _ ih => exact .each (q.sound ok) ih

abbrev Relates (D : Language) (all : List Module) (K : Nat) :=
  At D.sig D.marks all K

inductive Values (D : Language) (all : List Module) (K : Nat) :
    List (String × Meaning.Val) → Context → Prop where
  | nil : Values D all K [] []
  | cons {w t a ρ Γ : _} : Relates D all K w t a → Values D all K ρ Γ →
      Values D all K ((x,w)::ρ) ((x,t,a)::Γ)

theorem Values.down (h : Values D all K ρ Γ) (le : J ≤ K) : Values D all J ρ Γ := by
  induction h with
  | nil => exact .nil
  | cons r _ ih => exact .cons (At.down le r) ih

theorem Values.append (h : Values D all K ρ Γ) (g : Values D all K σ Δ) :
    Values D all K (ρ ++ σ) (Γ ++ Δ) := by
  induction h with
  | nil => exact g
  | cons r _ ih => exact .cons r ih

theorem Values.lookup (h : Values D all K ρ Γ) (x : String) (ts : List Syn) :
    (local_ Γ x ts = none ∧ local_ ρ x ts = none) ∨
    ∃ t a w, local_ Γ x ts = some (t,a) ∧ local_ ρ x ts = some w ∧ Relates D all K w t a := by
  unfold local_
  split
  · induction h with
    | nil => exact .inl ⟨rfl,rfl⟩
    | @cons y _ _ _ _ _ a _ ih =>
      rw [List.lookup_cons,List.lookup_cons]
      cases x == y with
      | true => exact .inr ⟨_,_,_,rfl,rfl,a⟩
      | false => exact ih
  · exact .inl ⟨rfl,rfl⟩

theorem Values.absent (h : Values D all K ρ Γ) {x ts} (no : local_ Γ x ts = none) :
    local_ ρ x ts = none := by
  rcases h.lookup x ts with z | ⟨_,_,_,i,_⟩
  · exact z.2
  · rw [no] at i; cases i

def Fits (D : Language) (all : List Module) (K : Nat)
    (result : Option (List (String × Meaning.Val))) (out : Option Context) :=
  match out with
  | none => result = none
  | some Δ => ∃ more, result = some more ∧ Values D all K more Δ

theorem Fits.join {x y l r} (h : Fits D all K x l) (g : Fits D all K y r) :
    Fits D all K (do return (← y) ++ (← x)) (combine l r) := by
  cases l with
  | none =>
    change x = none at h
    rw [h]; cases y <;> rfl
  | some l =>
    obtain ⟨ls,rfl,vl⟩ := h
    cases r with
    | none =>
      change y = none at g
      rw [g]; rfl
    | some r =>
      obtain ⟨rs,rfl,vr⟩ := g
      exact ⟨_,rfl,vr.append vl⟩

def FieldLaw (D : Language) (all : List Module) (K : Nat) (ps : List Pat)
    (xs seen : List Expr) (bs : Ctx) (out : Option Context) :=
  ∀ {ws}, Ats D.sig D.marks all K ws seen bs xs → Fits D all K (Meaning.fits.go ps ws) out

theorem Pattern.sound {pat out} (h : Pattern D Φ pat t a out) (ok : TrueAt Φ)
    (value : Relates D all K w t a) : Fits D all K (Meaning.fits pat w) out := by
  induction h using Pattern.rec
    (motive_2 := fun ps xs seen bs out _ => FieldLaw D all K ps xs seen bs out)
    generalizing w with
  | wild => exact ⟨[],by cases w <;> rfl,.nil⟩
  | var => exact ⟨_,by cases w <;> rfl,.cons value .nil⟩
  | conv x y _ ih => exact ih (At.conv value (x.sound ok).symm (y.sound ok).symm)
  | pair mem _ _ il ir =>
    rcases At.ofSigma value with ⟨rfl,q⟩ | ⟨l,r,rfl,j,k⟩
    · obtain ⟨j,k⟩ := q.ofSigma
      have p := il (At.proof j)
      exact Fits.join p (ir (At.proof (k _ (mem ok).1 (mem ok).2)))
    · exact Fits.join (il j) (ir k)
  | pairMiss _ il =>
    rcases At.ofSigma value with ⟨rfl,q⟩ | ⟨l,r,rfl,j,k⟩
    · have p := il (At.proof q.ofSigma.1)
      change Meaning.fits _ .proof = none at p
      rw [Meaning.fits]; simp [p,Fits]
    · have p := il j
      change Meaning.fits _ l = none at p
      rw [Meaning.fits]; simp [p,Fits]
  | con found row len size ne unique _ ih =>
    obtain ⟨name,vs,g,r,rfl,mark,f,j,args⟩ := At.ofFam ne value
      (fun _ q => by cases q.symm.trans found; exact len) (fun _ => size.trans len.symm)
    cases f.symm.trans found
    cases j.symm.trans row
    cases unique _ mark
    rw [Meaning.fits,beq_self_eq_true,ite_eq_left rfl]
    exact ih args
  | miss ne neq =>
    unfold Relates at value
    rw [At.eq] at value
    cases value with
    | proof q => exact (ne q.ofFam).elim
    | pair q => exact q.symm.sigmaFam.elim
    | fn q => exact q.symm.piFam.elim
    | con a t m =>
      obtain ⟨rfl,_⟩ := a.ofFam
      obtain ⟨_,rfl,_⟩ := t.ofIntro
      change Meaning.fits _ _ = none
      rw [Meaning.fits,ite_eq_right (by exact fun eq => neq _ m (eq_of_beq eq).symm)]
  | nil =>
    intro vs js
    cases js
    exact ⟨[],rfl,.nil⟩
  | cons _ _ ih rest =>
    intro vs js
    cases js with
    | cons j js =>
      rw [Meaning.fits.go]
      exact Fits.join (ih (by unfold Relates; rw [At.eq]; exact j)) (rest js)
  | missHead _ ih =>
    intro vs js
    cases js with
    | cons j js =>
      have p := ih (by unfold Relates; rw [At.eq]; exact j)
      change Meaning.fits _ _ = none at p
      change Meaning.fits.go _ _ = none
      rw [Meaning.fits.go]; simp [p]

theorem Arm.sound {alts} (h : Arm D Φ t a alts Δ e) (ok : TrueAt Φ)
    (value : Relates D all K w t a) :
    ∃ more, Meaning.choose alts w = some (more,e) ∧ Values D all K more Δ := by
  unfold Meaning.choose
  induction h with
  | hit pat =>
    obtain ⟨more,i,v⟩ := pat.sound ok value
    exact ⟨more,by simp only [List.findSome?_cons,i,Option.map_some],v⟩
  | skip pat _ ih =>
    have i := pat.sound ok value
    change Meaning.fits _ w = none at i
    simpa only [List.findSome?_cons,i,Option.map_none] using ih

theorem Equation.sound {x} (h : Equation D x Δ) :
    Values D all K (if x == "" then [] else [(x,.proof)]) Δ := by
  cases h with
  | none => exact .nil
  | named ne mark =>
    rw [ite_eq_right (by simpa using ne)]
    exact .cons (At.proof (.eq (.refl _) mark)) .nil

def Globals (D : Language) (all : List Module) (home : String) (K : Nat) :=
  ∀ {x t a}, D.names x t a → ∀ {p ts N J w}, J + cost N ≤ K →
    evalAt all N home [] (.name p x ts) = some w → Relates D all J w t a

theorem Globals.down (g : Globals D all home K) (le : J ≤ K) : Globals D all home J :=
  fun {_ _ _} h {_ _ _ _ _} b ev => g h (Nat.le_trans b le) ev

theorem Ordinary.eval {f p xs} (h : Ordinary Γ xs f) (v : Values D all K ρ Γ) :
    evalAt all (N+1) home ρ (.call p f xs) =
      (evalAt all N home ρ f).bind fun g =>
        (xs.mapM (evalAt all N home ρ)).bind fun ws => applyAt all N g ws := by
  cases h with
  | localName q =>
    rcases v.lookup _ _ with ⟨no,_⟩|⟨_,_,_,eq,src,_⟩
    · rw [q] at no; cases no
    · rw [evalAt.eq_def]
      simp only [src,Option.isNone_some,Bool.false_and,Bool.false_eq_true,↓reduceIte]
      rfl
  | name q up ne ab inj =>
    rw [evalAt.eq_def]
    simp only [v.absent q,up,ne,ab,inj,Bool.and_false,Bool.false_eq_true,↓reduceIte]
    rfl
  | other no =>
    cases f <;> first | exact (no _ _ _ rfl).elim | (rw [evalAt.eq_def]; rfl)

theorem Constructor.eval {xs x} (h : Constructor Γ x e xs) (v : Values D all K ρ Γ)
    (ev : evalAt all (N+1) home ρ e = some w) :
    ∃ ws, xs.mapM (evalAt all N home ρ) = some ws ∧ w = .con x ws := by
  cases h with
  | bare q up ne =>
    rw [evalAt.eq_def] at ev
    simp only [v.absent q,ne,Bool.false_and,Bool.false_eq_true,up,↓reduceIte] at ev
    cases ev
    exact ⟨[],rfl,rfl⟩
  | call q up ab inj =>
    rw [evalAt.eq_def] at ev
    simp only [v.absent q,up,ab,inj,Option.isNone_none,Bool.true_and,Bool.false_eq_true,↓reduceIte] at ev
    obtain ⟨ws,j,k⟩ := Option.bind_eq_some_iff.mp ev
    cases k; exact ⟨ws,j,rfl⟩

def Result (D : Language) (all : List Module) (home : String) (Φ : Facts)
    (Γ : Context) (e : Syn) (t a : Expr) :=
  ∀ {N K ρ w}, TrueAt Φ → Globals D all home (K+cost N) → Values D all (K+cost N) ρ Γ →
    evalAt all N home ρ e = some w → Relates D all K w t a

def Arguments (D : Language) (all : List Module) (home : String) (Φ : Facts)
    (Γ : Context) (f a : Expr) (xs : List Syn) (t b : Expr) :=
  ∀ {N m K ρ g ws w}, TrueAt Φ → Globals D all home (K+m*(cost m+1)+cost N) →
    Values D all (K+m*(cost m+1)+cost N) ρ Γ → Relates D all (K+m*(cost m+1)) g f a →
    xs.mapM (evalAt all N home ρ) = some ws → applyAt all m g ws = some w →
    Relates D all K w t b

def Components (D : Language) (all : List Module) (home : String) (Φ : Facts)
    (Γ : Context) (es : List Syn) (seen : List Expr) (bs : Ctx) (xs : List Expr) :=
  ∀ {N K ρ ws}, TrueAt Φ → Globals D all home (K+cost N) → Values D all (K+cost N) ρ Γ →
    es.mapM (evalAt all N home ρ) = some ws → Ats D.sig D.marks all K ws seen bs xs

theorem typeSound (h : Types D Φ Γ e a) (ok : TrueAt Φ) : Ty D.sig.fams a := by
  induction h using Types.rec
    (motive_1 := fun _ _ _ _ _ _ => True)
    (motive_2 := fun _ _ _ _ _ _ _ _ => True)
    (motive_3 := fun _ _ _ _ _ _ _ => True)
    (motive_4 := fun _ _ _ _ _ => True)
    (motive_6 := fun Φ _ _ seen bs xs _ => TrueAt Φ → Vals D.sig.fams seen bs xs) with
  | reference _ j => exact j ok
  | family i _ ih => exact i.forms _ (ih ok)
  | same form _ l _ r _ _ => exact form.forms _ _ (l ok).2 (r ok).2
  | empty _ ih => exact ih ok
  | arrow _ _ _ ih rest => exact .pi (ih ok) fun u sh m => rest u sh m ok
  | product _ _ _ ih rest => exact .sigma (ih ok) fun u sh m => rest u sh m ok
  | convert _ eq ih => exact (ih ok).conv (eq.sound ok)
  | noIndices => trivial
  | index _ x _ _ ih good => exact ⟨(x good).2,ih good⟩
  | _ => trivial

theorem stepCost (K n) : K + cost n + cost n ≤ K + cost (n+1) := by
  rw [costStep]; have := Nat.zero_le (n*(cost n+1)); omega

theorem callCost (K n) : K + n*(cost n+1) + cost n ≤ K + cost (n+1) := by
  rw [costStep]; omega

theorem Results.fn {X B z zs p k m} (body : ∀ u, Shut u → El D.sig.fams u X →
    Result D all home Φ ((Surface.Param.name z,u,X)::Γ)
      (Closure.resume p ⟨(Surface.Param.name z,u,X)::Γ,zs,e⟩) (.app t u) (UK2.subst [u] B)) :
    Result D all home Φ Γ (.lam p (z::zs) e) t (.pi k m X B) := by
  intro N K ρ w ok g v ev
  cases N with
  | zero => cases ev
  | succ N =>
    rw [evalAt.eq_def] at ev
    cases ev
    unfold Relates
    rw [At.eq]
    refine .fn (.refl _) ?_
    intro k' m' X' B' eq J n lt w u r sh j val ap
    obtain ⟨left,right⟩ := eq.ofPi
    have env : Values D all (J+cost n) ((Surface.Param.name z,w)::ρ) ((Surface.Param.name z,u,X)::Γ) :=
      .cons (val.conv (.refl _) left) (v.down (by omega))
    refine At.conv (t := .app t u) (A := UK2.subst [u] B) ?_ (.refl _) (right.inst (.refl _)).symm
    cases n with
    | zero => cases ap
    | succ n =>
      rw [applyAt.eq_def] at ap
      dsimp only at ap
      cases zs with
      | nil =>
        obtain ⟨y,q,h⟩ := Option.bind_eq_some_iff.mp ap
        rw [applyNil] at h
        cases h
        have le : cost n ≤ cost (n+1) := costMono (Nat.le_succ n)
        exact body u sh (j.conv left.symm) (K := J) (N := n) ok (g.down (by omega)) (env.down (by omega)) q
      | cons a as =>
        simp only [List.map_cons,applyNil] at ap
        cases ap
        exact body u sh (j.conv left.symm) (K := J) (N := n+1) ok (g.down (by omega)) env (by rw [Closure.resume]; simp [evalAt])

theorem Arguments.step {f X B x es k m}
    (eq : Equal Φ a (.pi k m X B)) (typed : Member D Φ x X)
    (arg : Result D all home Φ Γ e x X)
    (next : Arguments D all home Φ Γ (.app f x) (UK2.subst [x] B) es t b) :
    Arguments D all home Φ Γ f a (e::es) t b := by
  intro N j K ρ z ws w ok g v ft es' ap
  rw [List.mapM_cons] at es'
  obtain ⟨wx,ex,rest⟩ := Option.bind_eq_some_iff.mp es'
  obtain ⟨ys,ey,q⟩ := Option.bind_eq_some_iff.mp rest
  cases q
  obtain ⟨sh,mem⟩ := typed ok
  have funAt := At.conv ft (.refl _) (eq.sound ok).symm
  rcases funAt.ofPi with ⟨rfl,pr⟩ | ⟨h',ρ',ps,bd,rfl⟩
  · rw [applyProof] at ap
    cases ap
    exact next ok g v (At.proof (pr.ofPi sh mem)) ey applyProof
  · obtain ⟨i,z,rfl,a₁,a₂⟩ := applySplit ap
    have le : cost i ≤ cost (i+1) := costMono (Nat.le_succ i)
    have big : K+i*(cost i+1)+cost (i+1) < K+(i+1)*(cost (i+1)+1) := by
      have : i*(cost i+1) ≤ i*(cost (i+1)+1) := Nat.mul_le_mul_left _ (by omega)
      rw [Nat.add_mul]; omega
    have y := funAt.app big sh mem (At.down (by omega) (arg ok g v ex)) a₁
    exact next ok (g.down (by omega)) (v.down (by omega)) y ey a₂

/-- Preservation uses only the given inputs, the meanings of declarations
at smaller costs, and the equations of the branch. -/
theorem Reads.sound (h : Reads D Φ Γ e t a) : Result D all home Φ Γ e t a := by
  induction h using Reads.rec
    (motive_2 := fun Φ Γ f a xs t b _ => Arguments D all home Φ Γ f a xs t b)
    (motive_3 := fun Φ Γ es seen bs xs _ => Components D all home Φ Γ es seen bs xs)
    (motive_4 := fun _ _ _ _ _ => True)
    (motive_5 := fun _ _ _ _ _ => True)
    (motive_6 := fun _ _ _ _ _ _ _ => True) with
  | var q =>
    intro n k ρ w _ _ env ev
    rcases env.lookup _ _ with ⟨no,_⟩|⟨_,_,_,eq,src,j⟩
    · rw [q] at no; cases no
    cases eq.symm.trans q
    cases n with
    | zero => cases ev
    | succ n =>
      rw [evalAt.eq_def] at ev
      dsimp only at ev
      rw [src] at ev
      cases ev
      exact At.down (Nat.le_add_right ..) j
  | @declared _ _ ts _ _ _ p q name =>
    intro n k ρ w _ g env ev
    apply g name (p := p) (ts := ts) (Nat.le_refl _)
    cases n with
    | zero => cases ev
    | succ n =>
      rw [evalAt.eq_def] at ev ⊢
      dsimp only at ev ⊢
      rw [env.absent q] at ev
      simpa only [local_,List.lookup_nil,ite_self] using ev
  | refl no mark =>
    intro n k ρ w _ _ env ev
    cases n with
    | zero => cases ev
    | succ n =>
      rw [evalAt.eq_def] at ev
      dsimp only at ev
      rw [env.absent no] at ev
      cases ev
      exact At.proof (.eq (.refl _) mark)
  | ctor head mark found row len size _ ih =>
    intro n k ρ w ok g env ev
    cases n with
    | zero => cases ev
    | succ n =>
      obtain ⟨ws,run,rfl⟩ := head.eval env ev
      have le := Nat.add_le_add_left (show cost n ≤ cost (n+1) from costMono (Nat.le_succ n)) k
      exact At.con mark found row len (ih ok (g.down le) (env.down le) run) size
  | call head _ _ fn args =>
    intro n k ρ w ok g env ev
    cases n with
    | zero => cases ev
    | succ n =>
      rw [head.eval env] at ev
      obtain ⟨z,run,q⟩ := Option.bind_eq_some_iff.mp ev
      obtain ⟨ws,es,ap⟩ := Option.bind_eq_some_iff.mp q
      have l := callCost k n
      exact args ok (g.down l) (env.down l) (fn ok (g.down l) (env.down l) run) es ap
  | unitFn _ ih =>
    intro n k ρ w ok g env ev
    cases n with
    | zero => cases ev
    | succ n =>
      rw [evalAt.eq_def] at ev
      have le := Nat.add_le_add_left (show cost n ≤ cost (n+1) from costMono (Nat.le_succ n)) k
      exact ih ok (g.down le) (env.down le) ev
  | fn _ ih => exact Results.fn ih
  | pair first _ _ left right =>
    intro n k ρ w ok g env ev
    cases n with
    | zero => cases ev
    | succ n =>
      rw [evalAt.eq_def] at ev
      dsimp only at ev
      rw [first] at ev
      obtain ⟨_,eq,q⟩ := Option.bind_eq_some_iff.mp ev
      cases eq
      obtain ⟨x,ex,q⟩ := Option.bind_eq_some_iff.mp q
      obtain ⟨y,ey,q⟩ := Option.bind_eq_some_iff.mp q
      cases q
      have le := Nat.add_le_add_left (show cost n ≤ cost (n+1) from costMono (Nat.le_succ n)) k
      exact At.pair (left ok (g.down le) (env.down le) ex) (right ok (g.down le) (env.down le) ey)
  | bind _ _ pat _ _ first body =>
    intro n k ρ w ok g env ev
    cases n with
    | zero => cases ev
    | succ n =>
      rw [evalAt.eq_def] at ev
      obtain ⟨x,ex,q⟩ := Option.bind_eq_some_iff.mp ev
      obtain ⟨xs,fit,eb⟩ := Option.bind_eq_some_iff.mp q
      have le := stepCost k n
      obtain ⟨vs,h,j⟩ := pat.sound ok (first ok (g.down le) (env.down le) ex)
      cases fit.symm.trans h
      have sm := Nat.le_trans (Nat.le_add_right _ _) le
      exact body ok (g.down sm) (j.append (env.down sm)) eb
  | cases _ armsEq eq _ first body =>
    intro n k ρ w ok g env ev
    cases n with
    | zero => cases ev
    | succ n =>
      rw [evalAt.eq_def] at ev
      obtain ⟨x,ex,q⟩ := Option.bind_eq_some_iff.mp ev
      obtain ⟨⟨xs,src⟩,fit,eb⟩ := Option.bind_eq_some_iff.mp q
      have le := stepCost k n
      obtain ⟨vs,h,j⟩ := armsEq.sound ok (first ok (g.down le) (env.down le) ex)
      cases fit.symm.trans h
      have sm := Nat.le_trans (Nat.le_add_right _ _) le
      exact body ok (g.down sm) ((j.append eq.sound).append (env.down sm)) eb
  | rewrite _ _ _ _ body =>
    intro n k ρ w ok g env ev
    cases n with
    | zero => cases ev
    | succ n =>
      rw [evalAt.eq_def] at ev
      have le := Nat.add_le_add_left (show cost n ≤ cost (n+1) from costMono (Nat.le_succ n)) k
      exact body ok (g.down le) (env.down le) ev
  | conv _ eq ih =>
    intro n k ρ w ok g env ev
    exact At.conv (ih ok g env ev) (.refl _) (eq.sound ok).symm
  | compare _ eq ih =>
    intro n k ρ w ok g env ev
    exact At.meets (eq.sound ok) (ih ok g env ev)
  | split cover _ ih =>
    intro n k ρ w ok g env ev
    obtain ⟨Ψ,i,yes⟩ := cover ok
    exact ih Ψ i yes g env ev
  | impossible bad =>
    intro n k ρ w ok
    exact (bad ok).elim
  | nil =>
    intro n m k ρ y vs w _ _ _ j es ap
    cases es
    rw [List.reverse_nil,applyNil] at ap
    cases ap
    exact At.down (Nat.le_add_right ..) j
  | cons eq _ typed _ arg tail => exact Arguments.step eq typed arg tail
  | noFields =>
    intro n k ρ ws _ _ _ es
    cases es
    exact .nil
  | field _ _ first rest =>
    intro n k ρ ws ok g env es
    rw [List.mapM_cons] at es
    obtain ⟨x,ex,q⟩ := Option.bind_eq_some_iff.mp es
    obtain ⟨xs,more,q⟩ := Option.bind_eq_some_iff.mp q
    cases q
    exact Ats.cons (first ok g env ex) (rest ok g env more)
  | _ => trivial

#print axioms Equal.sound
#print axioms Same.sound
#print axioms Pattern.sound
#print axioms Arm.sound
#print axioms typeSound
#print axioms Reads.sound

end Surface.Reread.Judgement
