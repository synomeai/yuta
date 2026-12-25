import research.Declarations.Column
import research.UK3.Sharing

/-! Permission to copy. Typing and counting do not look at the claim `share` of
a constant, so it is followed here: when a closed column is unfolded, every
binder that may be copied has a type whose values may be copied. -/
namespace Decl
open UK2 UK3
open UK2.Expr
open YutaUsage (Mode)

/-- The type reaches one whose values may be copied. -/
def Shared (data : List String) (t : Expr) : Prop := ∃ u, Star t u ∧ shareShape data u = true

variable {data : List String} {cl : Claims} {ρ : SigMap} {δ : Bodies}

theorem shapeStep {t u} (p : Par t u) : shareShape data t = true → shareShape data u = true := by
  induction p using Par.rec (motive_2 := fun _ _ _ => True) with
  | sigma _ _ a b =>
    intro h
    simp only [shareShape,Bool.and_eq_true,Bool.or_eq_true] at h ⊢
    exact ⟨h.1.imp_right a,h.2.imp_right b⟩
  | @pi _ _ _ _ k => intro h; cases k with
    | many => rfl
    | once => exact h
  | nil | cons => trivial
  | _ => intro h; simp_all [shareShape]

theorem shapeStar {t u} (p : Star t u) (h : shareShape data t = true) : shareShape data u = true := by
  induction p with
  | refl => exact h
  | cons s _ ih => exact ih (shapeStep s h)

theorem Shared.join {a b} (j : Join a b) (h : Shared data b) : Shared data a := by
  obtain ⟨v,p,s⟩ := h
  obtain ⟨z,l,r⟩ := j
  obtain ⟨w,x,y⟩ := confluence p r
  exact ⟨w,l.trans y,shapeStar x s⟩

theorem Shared.mono {more : List String} (sub : ∀ k, data.contains k = true → more.contains k = true) {t}
    (h : Shared data t) : Shared more t := by
  obtain ⟨v,p,s⟩ := h
  refine ⟨v,p,?_⟩
  have := shapeMoves (θ := {}) rfl sub s
  rwa [SigMap.actId] at this

theorem joinApps {f g} (j : Join f g) : ∀ xs, Join (apps f xs) (apps g xs)
  | [] => j
  | x::xs => joinApps (j.map (.app · x) (fun p => .app p (.same _))) xs

/-- Every claim is right after unfolding, at any arguments. -/
def Vows (data : List String) (cl : Claims) (ρ : SigMap) : Prop :=
  ∀ k n, cl.lookup k = some n → ∀ xs, xs.length = n → Shared data (apps (ρ.glob k) xs)

theorem claimedShared (c : ρ.Closed) (w : Vows data cl ρ) : ∀ t n, claimed cl t n = true → ∀ s xs, xs.length = n →
    Shared data (apps (run s (ρ.act t)) xs)
  | .global k,n,h,s,xs,l => by
    rw [SigMap.act,c k s]
    exact w k n (by simpa [claimed] using h) xs l
  | .app f x,n,h,s,xs,l => by
    rw [SigMap.act,runApp]
    exact claimedShared c w f (n+1) h s (run s (ρ.act x)::xs) (by simp [l])
  | .var _,_,h,_,_,_ | .univ _,_,h,_,_,_ | .pi ..,_,h,_,_,_ | .lam ..,_,h,_,_,_ | .sigma ..,_,h,_,_,_ | .pack ..,_,h,_,_,_
  | .split ..,_,h,_,_,_ | .fam ..,_,h,_,_,_ | .intro ..,_,h,_,_,_ | .elim ..,_,h,_,_,_ => by simp [claimed] at h

theorem sharesShared (c : ρ.Closed) (fam : ρ.fam = id) (w : Vows data cl ρ) (red : ∀ n t, Same ρ t (weak δ n t)) :
    ∀ n t, shares data cl δ n t = true → ∀ s, Shared data (run s (ρ.act t))
  | 0,_,h,_ => by simp [shares] at h
  | n+1,t,h,s => by
    refine .join ((red limit t).runBoth s) ?_
    rw [shares] at h
    split at h
    · rename_i e; rw [e,SigMap.act,runUniv]; exact ⟨_,.refl,rfl⟩
    · rename_i e; rw [e,SigMap.act,runPi]; exact ⟨_,.refl,rfl⟩
    · rename_i e; rw [e,SigMap.act,runFam,fam]; exact ⟨_,.refl,h⟩
    · rename_i b k a t e
      rw [e,SigMap.act,runSigma]
      simp only [Bool.and_eq_true,Bool.or_eq_true] at h
      have part : ∀ {m : Mode} {x r}, ((m == .index) = true ∨ shares data cl δ n x = true) →
          ∃ u, Star (run r (ρ.act x)) u ∧ ((m == .index) = true ∨ shareShape data u = true) := by
        intro m x r h
        rcases h with i | y
        · exact ⟨_,.refl,.inl i⟩
        · obtain ⟨u,p,q⟩ := sharesShared c fam w red n x y r
          exact ⟨u,p,.inr q⟩
      obtain ⟨u,p,x⟩ := part (r := s) h.1
      obtain ⟨v,q,y⟩ := part (r := up s) h.2
      refine ⟨.sigma b k u v,(p.map (.sigma b k · _) (fun r => .sigma r (.same _))).trans
        (q.map (.sigma b k u ·) (fun r => .sigma (.same _) r)),?_⟩
      simp only [shareShape,Bool.and_eq_true,Bool.or_eq_true]
      exact ⟨x,y⟩
    · exact claimedShared c w _ 0 h s [] rfl

theorem everywhereShared (c : ρ.Closed) (fam : ρ.fam = id) (w : Vows data cl ρ) (red : ∀ n t, Same ρ t (weak δ n t)) :
    ∀ n t, everywhere cl δ data n t = true → ∀ s xs, xs.length = n → Shared data (apps (run s (ρ.act t)) xs)
  | 0,t,h,s,xs,l => by
    cases List.length_eq_zero_iff.mp l
    exact sharesShared c fam w red 1000 t h s
  | n+1,t,h,s,xs,l => by
    refine .join (joinApps ((red limit t).runBoth s) xs) ?_
    rw [everywhere] at h
    split at h
    · rename_i k b a t e
      rw [e,SigMap.act,runLam]
      cases xs with
      | nil => simp at l
      | cons x xs =>
        have next := everywhereShared c fam w red n t h (run (plug [x]) ∘ up s) xs (by simpa using l)
        rw [← runRun,runPlug] at next
        exact .join (joinApps (Star.cons (.beta (.same _) (.same _)) .refl).join xs) next
    · exact claimedShared c w _ (n+1) h s xs l

/-! What the checker accepts is evident after unfolding -/

theorem validShared {d : Env} (c : ρ.Closed) (fam : ρ.fam = id) (w : Vows data cl ρ)
    (red : ∀ n t, Same ρ t (weak δ n t)) {b : Binder} (ok : validate d cl δ b data = .ok ()) : Share data (ρ.binder b) := by
  intro on
  unfold validate at ok
  have on : (b.mode == .pass .reuse || b.mode == .pass .ghostReuse) = true := on
  simp only [on,ite_true] at ok
  split at ok
  · rename_i h
    have := sharesShared c fam w red _ _ h Expr.var
    rwa [runIdentity] at this
  · contradiction

variable {d : Env} {θ : SigMap}

theorem argsEvident {check : Bool → Expr → E Info} (ih : ∀ {live x p}, check live x = .ok p → Evident data (ρ.act x))
    {live seen bs xs u} (ok : checkArgs θ δ check live seen bs xs = .ok u) : ∀ x ∈ xs, Evident data (ρ.act x) := by
  induction bs generalizing seen xs u with
  | nil => cases xs with
    | nil => simp
    | cons => simp [checkArgs,throw] at ok
  | cons b bs rec =>
    cases xs with
    | nil => simp
    | cons x xs =>
      simp only [checkArgs,bindOK,pureOK] at ok
      obtain ⟨_,a,_,_,_,tail,_⟩ := ok
      exact List.forall_mem_cons.mpr ⟨ih a,rec tail⟩

theorem armsEvident {n live g key m} {plans : List (List Mode × Info)}
    (ih : ∀ {live g t p}, infer d cl θ δ n live g t = .ok p → Evident data (ρ.act t)) {cs : Cases}
    (ok : (cs.mapM fun x => do
      let s ← branchScope key x.1.1 x.2.1 m
      let q ← infer d cl θ δ n live g x.2.2
      equal θ δ q.ty (s.expected key x.1.2 x.1.1 m)
      pure (s.recursive,q)) = .ok plans) : ∀ x ∈ cs, Evident data (ρ.act x.2.2) := by
  induction cs generalizing plans with
  | nil => simp
  | cons x xs rec =>
    rw [List.mapM_cons] at ok
    simp only [bindOK,pureOK] at ok
    obtain ⟨_,⟨_,_,_,term,_⟩,_,tail,_⟩ := ok
    exact List.forall_mem_cons.mpr ⟨ih term,rec tail⟩

theorem inferEvident (valid : ∀ b, validate d cl δ b = .ok () → Share data (ρ.binder b))
    (glob : ∀ k, Evident data (ρ.glob k)) : ∀ n {live g t p}, infer d cl θ δ n live g t = .ok p → Evident data (ρ.act t)
  | 0,_,_,_,_,h => by rw [infer] at h; contradiction
  | n+1,live,g,t,p,h => by
    have ih := @inferEvident valid glob n
    cases t <;> simp only [infer,bindOK,pureOK] at h <;> rw [SigMap.act]
    case univ => exact .univ
    case var => exact .var
    case global => exact glob _
    case pi =>
      obtain ⟨_,⟨_,a,_⟩,_,v,_,⟨_,b,_⟩,_⟩ := h
      exact .pi (valid _ v) (ih a) (ih b)
    case sigma =>
      obtain ⟨_,⟨_,a,_⟩,_,v,_,⟨_,b,_⟩,_,w,_⟩ := h
      exact .sigma (valid _ v) (valid _ w) (ih a) (ih b)
    case lam =>
      obtain ⟨_,⟨_,a,_⟩,_,v,_,b,_⟩ := h
      exact .lam (valid _ v) (ih a) (ih b)
    case app =>
      obtain ⟨_,a,_,_,h⟩ := h
      split at h
      · rw [bindOK] at h
        obtain ⟨_,u,_⟩ := h
        exact .app (ih a) (argsEvident ih u _ (by simp))
      · contradiction
    case pack =>
      obtain ⟨_,⟨_,a,_⟩,_,_,h⟩ := h
      split at h
      · rw [bindOK] at h
        obtain ⟨_,u,_⟩ := h
        have all := argsEvident ih u
        exact .pack (ih a) (all _ (by simp)) (all _ (by simp))
      · contradiction
    case split =>
      obtain ⟨_,x,_,_,h⟩ := h
      split at h
      · simp only [bindOK,pureOK] at h
        obtain ⟨_,⟨_,m,_⟩,_,e,_⟩ := h
        exact .split (ih x) (ih m) (ih e)
      · contradiction
    case fam =>
      obtain ⟨_,_,_,u,_⟩ := h
      exact .fam (by simpa using argsEvident ih u)
    case intro =>
      obtain ⟨_,_,h⟩ := h
      split at h
      · rw [bindOK] at h
        obtain ⟨_,u,_⟩ := h
        exact .intro (by simpa using argsEvident ih u)
      · contradiction
    case elim k p m bs x =>
      obtain ⟨f,_,h⟩ := h
      split at h
      · rename_i coverage
        simp at coverage
        simp only [bindOK] at h
        obtain ⟨_,m,_,_,_,x,_,_,h⟩ := h
        split at h
        · split at h
          · rw [bindOK] at h
            obtain ⟨_,plans,_⟩ := h
            have all := armsEvident ih plans
            have cut := armsOf (rs := f.rows.zipIdx) (p := p) (bs := bs) (by simpa using coverage.2.symm)
              (coverage.1.trans coverage.2.symm)
            refine .elim (ih m) ?_ (ih x)
            intro b mem
            obtain ⟨b',mem',rfl⟩ := List.mem_map.mp mem
            rw [← cut] at mem'
            obtain ⟨z,q,rfl⟩ := List.mem_map.mp mem'
            exact all z q
          · contradiction
        · contradiction
      · contradiction

/-! Columns -/

/-- What claims has a name that the column declares. -/
theorem claimsKnown {k n} : ∀ {s : List Item}, (claims s).lookup k = some n → ¬Delta.Fresh (env s).globals k
  | [],l,_ => by simp [claims] at l
  | .data ..::s,l,f => claimsKnown (s := s) l f
  | .const b none::s,l,f => claimsKnown (s := s) l fun z m => f z (List.mem_cons_of_mem _ m)
  | .const b (some m)::s,l,f => by
    have ne : (k == b.name) = false := by simpa using Ne.symm (f b (List.mem_cons_self ..))
    simp only [claims,List.lookup_cons,ne] at l
    exact claimsKnown l fun z m => f z (List.mem_cons_of_mem _ m)

/-- A column whose entries were accepted one after the other, each in some view. -/
inductive Checked : List Item → Prop where
  | nil : Checked []
  | cons {s : List Item} {x : Item} {θ : SigMap} {δ : Bodies} : Checked s → View (env s).globals θ → Reads θ δ →
      accept (env s) (claims s) θ δ .none x = .ok () → Checked (x::s)

theorem Checked.column {s} (h : Checked s) : Column s := by
  induction h with
  | nil => exact .empty
  | cons _ v r ok ih => exact ih.accept v r ok

structure Honest (s : List Item) : Prop where
  vows : Vows (env s).data (claims s) (full (env s).globals)
  bodies : ∀ k, Evident (env s).data ((full (env s).globals).glob k)

theorem Column.reduces {s} (h : Column s) (v : View (env s).globals θ) (r : Reads θ δ) (n t) :
    Same (full (env s).globals) t (weak δ n t) :=
  (weakSame r n t).move h.closes (v.refine h.ordered.1 (fullFam _) (fullCovers h.ordered.1 θ))

theorem Evident.mono {more : List String} (sub : ∀ k, data.contains k = true → more.contains k = true) {t}
    (h : Evident data t) : Evident more t := by
  have := h.move (θ := {}) (e := more) (fun _ _ => runGlobal _ _) sub (fun _ => .global)
  rwa [SigMap.actId] at this

theorem Checked.honest {s} (h : Checked s) (c : Complete (env s)) : Honest s := by
  induction h with
  | nil => exact ⟨fun _ _ h => by simp [claims] at h,fun _ => .global⟩
  | @cons s x θ δ h v r ok ih =>
    cases x with
    | data key share f =>
      have old := ih c
      have sub : ∀ k, (env s).data.contains k = true → (env (.data key share f::s)).data.contains k = true := by
        intro k m
        simp only [env]
        split
        · simpa using .inr (by simpa using m)
        · exact m
      exact ⟨fun k n l xs e => (old.vows k n l xs e).mono sub,fun k => Evident.mono sub (old.bodies k)⟩
    | const a share =>
      have old := ih fun x m => c x (List.mem_cons_of_mem _ m)
      have col := h.column
      have red := col.reduces v r
      have next := (Checked.cons h v r ok).column
      obtain ⟨t,e⟩ := c a (List.mem_cons_self ..)
      have whole : full (a::(env s).globals) =
          ⟨id,fun k => if k = a.name then (full (env s).globals).act t else (full (env s).globals).glob k⟩ := by
        rw [full,e]
      simp only [accept] at ok
      split at ok <;> try contradiction
      rename_i new
      have fr := (freshOK new).1
      simp only [bindOK,e] at ok
      obtain ⟨p,i,l,_,_,_,ok⟩ := ok
      have known : ∀ k, k ≠ a.name → (full (env (.const a share::s)).globals).glob k = (full (env s).globals).glob k := by
        intro k n; simp only [env]; rw [whole]; simp [n]
      have here : (full (env (.const a share::s)).globals).glob a.name = (full (env s).globals).act t := by
        simp only [env]; rw [whole]; simp
      have fam := fullFam (env s).globals
      have body : ∃ p, infer (env s) (claims s) θ δ limit a.binding.mode.consumes [] t = .ok p := by
        split at ok
        · split at ok
          · obtain ⟨p,i,_⟩ := bindOK.mp ok; exact ⟨p,i⟩
          · contradiction
        · obtain ⟨p,i,_⟩ := bindOK.mp ok; exact ⟨p,i⟩
      obtain ⟨p',i'⟩ := body
      have ev := inferEvident (fun b q => validShared col.closes fam old.vows red q) old.bodies _ i'
      have vow : ∀ n, share = some n → everywhere (claims s) δ (env s).data n t = true := by
        rintro n rfl
        simp only at ok
        split at ok
        · obtain ⟨_,_,ok⟩ := bindOK.mp ok
          obtain ⟨_,_,ok⟩ := bindOK.mp ok
          split at ok
          · split at ok
            · rename_i q; simpa [show (Mutation.none == Mutation.noClaim) = false from rfl] using q
            · contradiction
          · contradiction
        · contradiction
      have notOld : ∀ k n, (claims s).lookup k = some n → k ≠ a.name := by
        rintro k n l rfl
        exact claimsKnown l fr
      refine ⟨?_,fun k => ?_⟩
      · intro k n l xs len
        change Shared (env s).data _
        by_cases q : k = a.name
        · subst q
          rw [here]
          cases share with
          | none => exact absurd rfl (notOld _ _ l)
          | some m =>
            simp only [claims,List.lookup_cons,beq_self_eq_true,Option.some.injEq] at l
            subst l
            have := everywhereShared col.closes fam old.vows red _ _ (vow _ rfl) Expr.var xs len
            rwa [runIdentity] at this
        · rw [known k q]
          refine old.vows k n ?_ xs len
          cases share with
          | none => exact l
          | some m =>
            have ne : (k == a.name) = false := by simpa using q
            simpa only [claims,List.lookup_cons,ne] using l
      · change Evident (env s).data _
        by_cases q : k = a.name
        · subst q; rw [here]; exact ev
        · rw [known k q]; exact old.bodies k

/-- After unfolding, every binder of an accepted term that may be copied has a
type whose values may be copied, in the sense of the present kernel. -/
theorem Checked.evident {s n live g t p} (h : Checked s) (c : Complete (env s)) (v : View (env s).globals θ) (r : Reads θ δ)
    (ok : infer (env s) (claims s) θ δ n live g t = .ok p) : Evident (env s).data ((full (env s).globals).act t) :=
  have o := h.honest c
  have col := h.column
  inferEvident (fun _ q => validShared col.closes (fullFam _) o.vows (col.reduces v r) q) o.bodies n ok

#print axioms Checked.honest
#print axioms Checked.evident
end Decl
