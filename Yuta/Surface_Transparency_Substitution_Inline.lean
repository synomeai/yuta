import Yuta.Surface_Transparency_Substitution_Direct
import Yuta.Surface_Coverage

namespace Surface
namespace Reread.Judgement
open Yuta.Term
variable {D : Language} {Φ : Equations} {Γ Δ : Context} {t A : Expr}

/-- Only a name in the written pattern can be introduced by a match. -/
private theorem Pattern.absent {p k} (h : Pattern D Φ p t A (some Γ))
    (no : k ∉ p.binds) : Γ.lookup k = none := by
  have both {l r : Option Context} {g : Context} (h : some g = combine l r)
      (a : ∀ {u}, some u = l → u.lookup k = none)
      (b : ∀ {v}, some v = r → v.lookup k = none) : g.lookup k = none := by
    cases l <;> cases r <;> cases h
    rw [List.lookup_append,b rfl,a rfl]
    rfl
  generalize eq : some Γ = out at h
  induction h using Pattern.rec
    (motive_2 := fun ps _ _ _ out _ => ∀ {Γ : Context}, some Γ = out →
      (∀ q ∈ ps, k ∉ q.binds) → Γ.lookup k = none) generalizing Γ with
  | refl | wild => cases eq; rfl
  | var =>
    cases eq
    simp [Pat.binds,Pat.bindingSites] at no
    simp [List.lookup_cons,beq_eq_false_iff_ne.mpr no]
  | conv _ _ _ ih => exact ih no eq
  | pair _ _ _ l r =>
    simp only [Pat.binds,Pat.bindingSites,List.map_append,List.mem_append,not_or] at no
    exact both eq (l no.1) (r no.2)
  | con _ _ _ _ _ _ _ ih =>
    apply ih eq
    intro q mem bad
    obtain ⟨z,m,e⟩ := List.mem_map.mp bad
    apply no
    refine List.mem_map.mpr ⟨z,?_,e⟩
    rw [Pat.bindingSites]
    exact List.mem_flatten.mpr ⟨_,List.mem_map.mpr ⟨⟨q,mem⟩,List.mem_attach ..,rfl⟩,m⟩
  | nil => rename_i Γ eq _; cases eq; rfl
  | cons _ _ l r =>
    rename_i Γ eq no
    exact both eq (l (no _ (.head _))) (fun e => r e fun q m => no q (.tail _ m))
  | pairMiss | miss => cases eq
  | missHead => contradiction

end Reread.Judgement

/-- Replace executable uses of z. Skip a scope if it rebinds z or
could capture a reference of the argument. Do not rewrite annotations. -/
def Syn.inlineLocal (z : String) (arg : Syn) : Syn → Syn
  | .name p k [] => if k = z then arg else .name p k []
  | .call p f xs => .call p (Syn.inlineLocal z arg f) (xs.map (Syn.inlineLocal z arg))
  | .lam p ps b => .lam p ps (if ∀ k ∈ z :: arg.refs [], k ∉ ps.map Param.name
      then Syn.inlineLocal z arg b else b)
  | .tuple p (.mk q m k (some a)) b =>
      .tuple p (.mk q m k (some (Syn.inlineLocal z arg a))) (Syn.inlineLocal z arg b)
  | .bind p m pat ty a b => .bind p m pat ty (Syn.inlineLocal z arg a)
      (if ∀ k ∈ z :: arg.refs [], k ∉ pat.binds then Syn.inlineLocal z arg b else b)
  | .cases p a eq arms => .cases p (Syn.inlineLocal z arg a) eq (arms.map fun branch =>
      (branch.1, if ∀ k ∈ z :: arg.refs [], k ∉ boundNames (.pattern branch.1 eq)
        then Syn.inlineLocal z arg branch.2 else branch.2))
  | .rewrite p back proof body => .rewrite p back proof (Syn.inlineLocal z arg body)
  | e@(.tuple _ (.mk _ _ _ none) _) | e@(.name _ _ (_::_)) => e
  | e@(.known ..) | e@(.hole ..) | e@(.same ..) | e@(.arrow ..) => e
decreasing_by
  all_goals first | decreasing_tactic | skip
  rename_i h _
  have lt := List.sizeOf_lt_of_mem h
  cases ‹Pat × Syn›
  simp_all only [Prod.mk.sizeOf_spec,Syn.cases.sizeOf_spec]
  omega

namespace Reread.Judgement
open Yuta.Term
variable {D : Language} {Φ : Equations} {Γ Δ base : Context} {t A u B : Expr}
  {z : String} {arg e : Syn}

private theorem extend {more : Context} (visible : Γ.lookup z = some (u,B))
    (on : On base Γ arg) (fresh : ∀ k ∈ z :: arg.refs [], more.lookup k = none) :
    (more ++ Γ).lookup z = some (u,B) ∧ On base (more ++ Γ) arg := by
  constructor
  · rw [List.lookup_append,fresh z (.head _)]
    exact visible
  intro k used
  unfold Matches
  rw [List.lookup_append,fresh k (.tail _ (covers [] arg k (by simp) used))]
  exact on k used

private theorem armInline {alts name eqs} (h : Arm D Φ t A alts Δ e)
    (eq : Equation D name eqs) (visible : Γ.lookup z = some (u,B)) (on : On base Γ arg) :
    ∃ body, Arm D Φ t A (alts.map fun branch =>
      (branch.1, if ∀ k ∈ z :: arg.refs [], k ∉ boundNames (.pattern branch.1 name)
        then Syn.inlineLocal z arg branch.2 else branch.2)) Δ body ∧
      (body = e ∨ body = Syn.inlineLocal z arg e ∧
        (Δ ++ eqs ++ Γ).lookup z = some (u,B) ∧ On base (Δ ++ eqs ++ Γ) arg) := by
  induction h with
  | hit pat =>
    rw [List.map_cons]
    refine ⟨_,.hit pat,?_⟩
    dsimp only
    split
    · rename_i safe
      refine .inr ⟨rfl,extend visible on ?_⟩
      intro k mem
      have fresh := safe k mem
      simp only [boundNames,List.mem_append,not_or] at fresh
      rw [List.lookup_append,pat.absent fresh.2]
      cases eq with
      | none => rfl
      | named ne _ =>
        simp [ne] at fresh
        simp [List.lookup_cons,beq_eq_false_iff_ne.mpr fresh.1]
    · exact .inl rfl
  | skip pat _ ih =>
    obtain ⟨b,r,s⟩ := ih
    exact ⟨b,.skip pat r,s⟩

private theorem Ordinary.inlineLocal {f xs} (head : Ordinary Γ xs f)
    (on : On base Γ arg) (ordinary : Ordinary base [] arg) :
    Ordinary Γ (xs.map (Syn.inlineLocal z arg)) (Syn.inlineLocal z arg f) := by
  have ok : Ordinary Γ (xs.map (Syn.inlineLocal z arg)) arg := by
    cases ordinary.move on with
    | localName h => exact .localName h
    | name h a b => exact .name h a b
    | other h => exact .other h
  cases head with
  | @localName x ts _ p l =>
    cases ts with
    | nil => rw [Syn.inlineLocal]; split; exact ok; exact .localName l
    | cons => rw [Syn.inlineLocal]; exact .localName l
  | @name x ts p l a b =>
    cases ts with
    | nil => rw [Syn.inlineLocal]; split; exact ok; exact .name l a b
    | cons => rw [Syn.inlineLocal]; exact .name l a b
  | other no =>
    cases f with
    | name => exact (no _ _ _ rfl).elim
    | tuple p a b =>
      obtain ⟨_,_,_,ty⟩ := a
      cases ty <;> rw [Syn.inlineLocal] <;> exact .other (by intros; simp)
    | _ => rw [Syn.inlineLocal]; exact .other (by intros; simp)

private theorem untouched {x ts p} (no : local_ Γ x ts = none)
    (visible : Γ.lookup z = some (u,B)) :
    Syn.inlineLocal z arg (.name p x ts) = .name p x ts := by
  cases ts with
  | cons => rw [Syn.inlineLocal]
  | nil =>
    rw [Syn.inlineLocal,ite_eq_right]
    rintro rfl
    cases visible.symm.trans no

theorem Reads.inlineLocal (h : Reads D Φ Γ e t A)
    (value : ∀ Ψ, Reads D Ψ base arg u B) (ordinary : Ordinary base [] arg)
    (visible : Γ.lookup z = some (u,B)) (on : On base Γ arg) :
    Reads D Φ Γ (Syn.inlineLocal z arg e) t A := by
  induction h using Reads.rec
    (motive_2 := fun Φ Γ f a xs t b _ => Γ.lookup z = some (u,B) → On base Γ arg →
      Args D Φ Γ f a (xs.map (Syn.inlineLocal z arg)) t b)
    (motive_3 := fun Φ Γ es seen bs xs _ => Γ.lookup z = some (u,B) → On base Γ arg →
      Fields D Φ Γ (es.map (Syn.inlineLocal z arg)) seen bs xs)
    (motive_4 := fun _ _ _ _ _ => True)
    (motive_5 := fun _ _ _ _ _ => True)
    (motive_6 := fun _ _ _ _ _ _ _ => True) with
  | @var _ x ts t a p _ l =>
    cases ts with
    | cons => cases l
    | nil =>
      rw [Syn.inlineLocal]
      split
      · subst x
        cases visible.symm.trans l
        exact (value _).move on
      · exact .var l
  | declared l n => rw [untouched l visible]; exact .declared l n
  | refl l m => rw [untouched l visible]; exact .refl l m
  | ctor head mark found tag len size fields ih =>
    cases head with
    | bare q up ne =>
      rw [untouched q visible]
      exact .ctor (.bare q up ne) mark found tag len size fields
    | call q up =>
      rw [Syn.inlineLocal,untouched q visible]
      exact .ctor (.call q up) mark found tag len size (ih visible on)
  | call head _ _ f xs =>
    rw [Syn.inlineLocal]
    exact .call (head.inlineLocal on ordinary) (f visible on) (xs visible on)
  | unitFn _ ih =>
    rw [Syn.inlineLocal,ite_eq_left (by simp)]
    exact .unitFn (ih visible on)
  | @fn X x _ xs _ _ _ _ _ _ _ body ih =>
    rw [Syn.inlineLocal]
    split
    · rename_i safe
      apply Reads.fn
      intro w sh el
      have more := extend (more := [(x.name,w,X)]) visible on (by
        intro k m
        have no := safe k m
        simp only [List.map_cons,List.mem_cons,not_or] at no
        simp [List.lookup_cons,beq_eq_false_iff_ne.mpr no.1])
      have r := ih w sh el more.1 more.2
      cases xs with
      | nil => exact r
      | cons =>
        simp only [Closure.resume,List.isEmpty_cons,Bool.false_eq_true,↓reduceIte,Syn.inlineLocal] at r ⊢
        rw [ite_eq_left (by
          intro k m
          have no := safe k m
          simp only [List.map_cons,List.mem_cons,not_or] at no ⊢
          exact no.2)] at r
        exact r
    · exact .fn body
  | @pair _ _ _ _ _ _ _ _ _ a _ _ _ first _ _ left right =>
    obtain ⟨_,_,_,ty⟩ := a
    simp only [Surface.Param.ty] at first
    subst ty
    rw [Syn.inlineLocal]
    exact .pair rfl (left visible on) (right visible on)
  | bind ann _ pat b _ first body =>
    rw [Syn.inlineLocal]
    refine .bind ann (first visible on) pat ?_
    split
    · rename_i safe
      have m := extend visible on fun k i => pat.absent (safe k i)
      exact body m.1 m.2
    · exact b
  | cases _ arms eq _ first body =>
    rw [Syn.inlineLocal]
    obtain ⟨_,hit,s⟩ := armInline arms eq visible on
    refine .cases (first visible on) hit eq ?_
    rcases s with rfl | ⟨rfl,l,r⟩
    · assumption
    · exact body l r
  | rewrite pr mark _ _ body => rw [Syn.inlineLocal]; exact .rewrite pr mark (body visible on)
  | conv _ eq ih => exact .conv (ih visible on) eq
  | compare _ eq ih => exact .compare (ih visible on) eq
  | split cover _ ih => exact .split cover fun Ψ i => ih Ψ i visible on
  | impossible bad => exact .impossible bad
  | nil => exact .nil
  | cons eq _ mem _ x xs => rename_i l r; exact .cons eq (x l r) mem (xs l r)
  | noFields => exact .noFields
  | field _ _ x xs => rename_i l r; exact .field (x l r) (xs l r)
  | _ => trivial

private theorem Pattern.atFacts {pat out Ψ} (h : Pattern D Φ pat t A out) (ok : TrueAt Φ) :
    Pattern D Ψ pat t A out := by
  induction h using Pattern.rec
    (motive_2 := fun ps xs seen bs out _ => Patterns D Ψ ps xs seen bs out) with
  | refl m n => exact .refl m n
  | wild => exact .wild
  | var => exact .var
  | conv x y _ ih => exact .conv (.compute (x.sound ok)) (.compute (y.sound ok)) ih
  | pair j _ _ l r => exact .pair (fun _ => j ok) l r
  | pairMiss _ ih => exact .pairMiss ih
  | con g row len size no names _ ih => exact .con g row len size no names ih
  | miss no diff => exact .miss no diff
  | nil => exact .nil
  | cons _ _ l r => exact .cons l r
  | missHead _ ih => exact .missHead ih

private theorem Arm.atFacts {alts Ψ} (h : Arm D Φ t A alts Δ e) (ok : TrueAt Φ) :
    Arm D Ψ t A alts Δ e := by
  induction h with
  | hit pat => exact .hit (pat.atFacts ok)
  | skip pat _ ih => exact .skip (pat.atFacts ok) ih

/-- Discharge true facts once. Branch splitting chooses a true branch,
so replaying an argument inside a branch needs no further assumption. -/
theorem Reads.atFacts {Ψ} (h : Reads D Φ Γ e t A) (ok : TrueAt Φ) :
    Reads D Ψ Γ e t A := by
  induction h using Reads.rec
    (motive_2 := fun Φ Γ f a xs t b _ => TrueAt Φ → Args D Ψ Γ f a xs t b)
    (motive_3 := fun Φ Γ es seen bs xs _ => TrueAt Φ → Fields D Ψ Γ es seen bs xs)
    (motive_4 := fun Φ Γ ty a _ => TrueAt Φ → Annotation D Ψ Γ ty a)
    (motive_5 := fun Φ Γ r a _ => TrueAt Φ → Types D Ψ Γ r a)
    (motive_6 := fun Φ Γ xs seen bs ys _ => TrueAt Φ → Indices D Ψ Γ xs seen bs ys) with
  | var h => exact .var h
  | declared h n => exact .declared h n
  | refl h m => exact .refl h m
  | ctor head m g row n l _ ih => exact .ctor head m g row n l (ih ok)
  | call head _ _ f xs => exact .call head (f ok) (xs ok)
  | unitFn _ ih => exact .unitFn (ih ok)
  | fn _ ih => exact .fn fun w sh j => ih w sh j ok
  | pair q _ _ l r => exact .pair q (l ok) (r ok)
  | bind _ _ pat _ ann x b => exact .bind (ann ok) (x ok) (pat.atFacts ok) (b ok)
  | cases _ arm eq _ x b => exact .cases (x ok) (arm.atFacts ok) eq (b ok)
  | rewrite _ m _ pr b => exact .rewrite (pr ok) m (b ok)
  | conv _ q ih => exact .conv (ih ok) (.compute (q.sound ok))
  | compare _ q ih => exact .compare (ih ok) (.ofMeets (q.sound ok))
  | split cover _ ih =>
    obtain ⟨_,i,k⟩ := cover ok
    exact ih _ i k
  | impossible bad => exact (bad ok).elim
  | nil => exact .nil
  | cons q _ j _ x xs =>
    rename_i valid
    exact .cons (.compute (q.sound valid)) (x valid) (fun _ => j valid) (xs valid)
  | noFields => exact .noFields
  | field _ _ x xs => rename_i valid; exact .field (x valid) (xs valid)
  | none => exact .none
  | checked h q k => exact .checked h q k
  | written _ ih => rename_i valid; exact .written (ih valid)
  | reference ref ty => rename_i valid; exact .reference ref (fun _ => ty valid)
  | family i _ ih => rename_i valid; exact .family i (ih valid)
  | same f _ j _ l x y =>
    rename_i valid
    exact .same f (x valid) (fun _ => j valid) (y valid) (fun _ => l valid)
  | empty _ ih => rename_i valid; exact .empty (ih valid)
  | arrow q _ _ a b => rename_i valid; exact .arrow q (a valid) fun w sh j => b w sh j valid
  | product q _ _ a b => rename_i valid; exact .product q (a valid) fun w sh j => b w sh j valid
  | convert _ q ih => rename_i valid; exact .convert (ih valid) (.compute (q.sound valid))
  | noIndices => exact .noIndices
  | index _ j _ x xs => rename_i valid; exact .index (x valid) (fun _ => j valid) (xs valid)

private theorem unchanged {k : String} (h : k ≠ z) :
    Matches ((z,u,B)::Γ) Γ k ∧ Matches Γ ((z,u,B)::Γ) k := by
  simp only [Matches,List.lookup_cons,beq_eq_false_iff_ne.mpr h]
  cases Γ.lookup k with
  | none => exact ⟨.absent,.absent⟩
  | some v => cases v; exact ⟨.hit (.refl _) (.refl _),.hit (.refl _) (.refl _)⟩

/-- The transformation can leave occurrences in skipped scopes or
annotations. Discharge the binder only if no such lookup remains. -/
theorem Reads.eliminateLet (body : Reads D Φ ((z,u,B)::Γ) e t A)
    (value : Reads D Φ Γ arg u B) (ok : TrueAt Φ)
    (ordinary : Ordinary Γ [] arg) (fresh : ¬ Uses z false arg)
    (gone : ¬ Uses z false (Syn.inlineLocal z arg e)) :
    Reads D Φ Γ (Syn.inlineLocal z arg e) t A := by
  have on : On Γ ((z,u,B)::Γ) arg :=
    fun k used => (unchanged (by rintro rfl; exact fresh used)).2
  have sub := body.inlineLocal (z := z) (fun _ => value.atFacts ok) ordinary (by simp) on
  exact sub.move fun k used => (unchanged (by rintro rfl; exact gone used)).1

#print axioms Reads.atFacts
#print axioms Reads.inlineLocal
#print axioms Reads.eliminateLet
end Reread.Judgement

namespace Reread.Reduce
open Yuta.Term Yuta.Metatheory Judgement
variable {D : Language} {Φ : Equations} {Γ : Context} {t A u B : Expr}
    {z : String} {arg e : Syn}

/-- A successful open reading gives the kernel substitution of the
inlined source, for both the result term and its dependent type. -/
theorem readInline {θ : SigMap} {c d : Case} {v : View} {L : String → Prop}
    {a b : Expr} {hs : Hints} {n : Nat} {want : Option Expr} {nx wx dx}
    (decl : _root_.Yuta.Typing.Declared D.sig) (full : D.sig.holes = [])
    (H : Here D.sig D.marks L θ v c) (scope : Resolves D θ v)
    (input : term hs nx arg wx v c = .ok ((u,a),dx)) (w : Wants D.sig (One θ) L wx)
    (q : term hs n e want {v with vars := (z,.global (freshName c.next),a)::v.vars}
      (c.more a) = .ok ((t,b),d))
    (out : Wants D.sig (One (SigMap.set θ (freshName c.next) (θ.act u))) (More L c) want)
    (ordinary : Ordinary (inputs θ v.vars) [] arg)
    (fresh : ¬ Uses z false arg) (gone : ¬ Uses z false (Syn.inlineLocal z arg e)) :
    let plug := fun r => Yuta.Term.subst [θ.act u] (θ.act (replace (.global (freshName c.next)) (.var 0) 0 r))
    Reads D [] (inputs θ v.vars) (Syn.inlineLocal z arg e) (plug t) (plug b) := by
  have a₁ := typedTerm decl full H w input
  have body := readUnder decl full H scope a₁.type q (H.good.shut a₁.live) (a₁.mean θ rfl) out
  exact body.eliminateLet (allTerms decl full arg scope H w input) (by simp [TrueAt]) ordinary fresh gone

#print axioms readInline
end Reread.Reduce
end Surface
