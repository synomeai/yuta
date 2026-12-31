import Yuta.Surface.Judgement

namespace Surface.Syn
def Ordinary : Syn → Prop | .name _ k _ => isUpper k = false ∧ (k == "refl") = false | _ => True
mutual
inductive Edit (R : Syn → Syn → Prop) : Syn → Syn → Prop where
  | atSite : R x y → Edit R x y
  | name : Edit R (.name p x ts) (.name p x ts)
  | named : Args R xs ys → Edit R (.call p (.name q x ts) xs) (.call p (.name q x ts) ys)
  | call : Ordinary f → Ordinary g → Edit R f g → Args R xs ys → Edit R (.call p f xs) (.call p g ys)
  | lam : Edit R x y → Edit R (.lam p ps x) (.lam p ps y)
  | tuple : Edit R x y → Edit R b c →
    Edit R (.tuple p (.mk q u k (some x)) b) (.tuple p (.mk q u k (some y)) c)
  | empty : Edit R (.tuple p (.mk q u k none) b) (.tuple p (.mk q u k none) c)
  | bind : Edit R x y → Edit R b c → Edit R (.bind p m a ty x b) (.bind p m a ty y c)
  | cases : Edit R x y → Arms R bs cs → Edit R (.cases p x eq bs) (.cases p y eq cs)
  | rewrite : Edit R x y → Edit R (.rewrite p back e x) (.rewrite p back e y)
  | known : Edit R (.known a) (.known a)
  | same : Edit R (.same p x y) (.same p x y)
  | arrow : Edit R (.arrow p b ps t) (.arrow p b ps t)
  | hole : Edit R (.hole p x) (.hole p x)
inductive Args (R : Syn → Syn → Prop) : List Syn → List Syn → Prop where
  | nil : Args R [] []
  | cons : Edit R a b → Args R xs ys → Args R (a::xs) (b::ys)
inductive Arms (R : Syn → Syn → Prop) : List (Pat × Syn) → List (Pat × Syn) → Prop where
  | nil : Arms R [] []
  | cons : Edit R a b → Arms R xs ys → Arms R ((p,a)::xs) ((p,b)::ys)
end

/-- Fill every occurrence of a named hole in executable positions.
Binders remain in place, so the inserted expression is read in the local context. -/
def fill (slot : String) (x : Syn) : Syn → Syn
  | .hole p k => if k == slot then x else .hole p k
  | .call p f args => .call p (fill slot x f) (args.map (fill slot x))
  | .lam p ps body => .lam p ps (fill slot x body)
  | .tuple p (.mk q u k (some a)) b =>
      .tuple p (.mk q u k (some (fill slot x a))) (fill slot x b)
  | .bind p m pat ty a b => .bind p m pat ty (fill slot x a) (fill slot x b)
  | .cases p a eq arms =>
      .cases p (fill slot x a) eq (arms.map fun a => (a.1,fill slot x a.2))
  | .rewrite p back proof body => .rewrite p back proof (fill slot x body)
  | e@(.tuple _ (.mk _ _ _ none) _) => e
  | e@(.name ..) | e@(.same ..) | e@(.arrow ..) | e@(.known ..) => e
decreasing_by
  all_goals first | decreasing_tactic | skip
  rename_i h
  have lt := List.sizeOf_lt_of_mem h
  cases ‹Pat × Syn›
  simp_all only [Prod.mk.sizeOf_spec,Syn.cases.sizeOf_spec]
  omega

theorem fillEdit {R : Syn → Syn → Prop} {x y : Syn} (site : R x y)
    (ox : Ordinary x) (oy : Ordinary y) (slot : String) (e : Syn) :
    Edit R (fill slot x e) (fill slot y e) := by
  apply Syn.rec (t := e) (motive_1 := fun t => Edit R (fill slot x t) (fill slot y t))
    (motive_2 := fun a => ∀ t, a.ty = some t → Edit R (fill slot x t) (fill slot y t))
    (motive_3 := fun xs => Args R (xs.map (fill slot x)) (xs.map (fill slot y)))
    (motive_4 := fun _ => True)
    (motive_5 := fun bs => Arms R (bs.map fun a => (a.1,fill slot x a.2))
      (bs.map fun a => (a.1,fill slot y a.2)))
    (motive_6 := fun a => ∀ t, a = some t → Edit R (fill slot x t) (fill slot y t))
    (motive_7 := fun a => Edit R (fill slot x a.2) (fill slot y a.2))
  all_goals intros
  case call p f args ih rest =>
    rw [fill,fill]
    cases f with
    | name => simp only [fill]; exact .named rest
    | hole =>
      apply Edit.call _ _ ih rest <;> simp only [fill] <;> split
      · exact ox
      · trivial
      · exact oy
      · trivial
    | tuple p a b =>
      cases a with
      | mk _ _ _ ty => cases ty <;> apply Edit.call _ _ ih rest <;> rw [fill] <;> trivial
    | _ => apply Edit.call _ _ ih rest <;> rw [fill] <;> trivial
  case tuple p a b l r =>
    cases a with
    | mk q u k ty =>
      cases ty with
      | none => rw [fill,fill]; exact .empty
      | some t => rw [fill,fill]; exact .tuple (l t rfl) r
  case hole => simp only [fill]; split; exact .atSite site; exact .hole
  case lam _ _ _ _ ih => rw [fill,fill]; exact .lam ih
  case cases _ _ _ _ l r => rw [fill,fill]; exact .cases l r
  case bind _ _ _ _ _ _ _ l r => rw [fill,fill]; exact .bind l r
  case rewrite _ _ _ _ _ ih => rw [fill,fill]; exact .rewrite ih

  case none => contradiction
  case some _ ih => simp_all
  all_goals first
    | exact True.intro
    | exact .nil
    | exact .cons (by assumption) (by assumption)
    | assumption
    | apply_assumption; assumption
    | rw [fill,fill]; first | exact .name | exact .known | exact .same | exact .arrow

end Surface.Syn

namespace Surface.Reread.Judgement
variable {D : Language} {Φ Φ₀ : Equations} {Γ Γ₀ : Context} {R : Syn → Syn → Prop}
    {e e' : Syn} {t A : Yuta.Term.Expr}

private theorem Arm.edit {alts alts' Δ}
    (h : Arm D Φ t A alts Δ e) (ed : Syn.Arms R alts alts') :
    ∃ b, Arm D Φ t A alts' Δ b ∧ Syn.Edit R e b := by
  induction h generalizing alts' with
  | hit pat =>
    cases ed with
    | cons head _ => exact ⟨_,.hit pat,head⟩
  | skip pat _ ih =>
    cases ed with
    | cons _ rest =>
      obtain ⟨b,arm,body⟩ := ih rest
      exact ⟨b,.skip pat arm,body⟩

/-- Reuse the original derivation. A site need preserve readings only
in extensions of the initial facts and local context. -/
theorem Reads.edit (h : Reads D Φ Γ e t A) (ed : Syn.Edit R e e')
    (site : ∀ {Ψ Δ a b u B}, Φ₀ <:+ Ψ → Γ₀ <:+ Δ → R a b →
      Reads D Ψ Δ a u B → Reads D Ψ Δ b u B)
    (facts : Φ₀ <:+ Φ) (ctx : Γ₀ <:+ Γ) : Reads D Φ Γ e' t A := by
  induction h using Reads.rec
    (motive_2 := fun Φ Γ f a xs t b _ => ∀ {ys}, Syn.Args R xs ys →
      Φ₀ <:+ Φ → Γ₀ <:+ Γ → Args D Φ Γ f a ys t b)
    (motive_3 := fun Φ Γ es seen bs xs _ => ∀ {fs}, Syn.Args R es fs →
      Φ₀ <:+ Φ → Γ₀ <:+ Γ → Fields D Φ Γ fs seen bs xs)
    (motive_4 := fun _ _ _ _ _ => True)
    (motive_5 := fun _ _ _ _ _ => True)
    (motive_6 := fun _ _ _ _ _ _ _ => True) generalizing e' with
  | var l => cases ed with
    | atSite s => exact site facts ctx s (.var l)
    | name => exact .var l
  | declared l n => cases ed with
    | atSite s => exact site facts ctx s (.declared l n)
    | name => exact .declared l n
  | refl l m => cases ed with
    | atSite s => exact site facts ctx s (.refl l m)
    | name => exact .refl l m
  | ctor head mark found tag len size fields ih =>
    cases head with
    | bare q up ne =>
      cases ed with
      | atSite s => exact site facts ctx s (.ctor (.bare q up ne) mark found tag len size fields)
      | name => exact .ctor (.bare q up ne) mark found tag len size fields
    | call q up =>
      cases ed with
      | atSite s => exact site facts ctx s (.ctor (.call q up) mark found tag len size fields)
      | named args => exact .ctor (.call q up) mark found tag len size (ih args facts ctx)
      | call ordinary _ _ _ => exact (Bool.noConfusion (up.symm.trans ordinary.1))
  | call head fn args f xs =>
    cases ed with
    | atSite s => exact site facts ctx s (.call head fn args)
    | named rest =>
      cases head with
      | localName l => exact .call (.localName l) fn (xs rest facts ctx)
      | name l a b => exact .call (.name l a b) fn (xs rest facts ctx)
      | other no => exact (no _ _ _ rfl).elim
    | @call _ g _ _ _ _ ordinary sub rest =>
      refine .call ?_ (f sub facts ctx) (xs rest facts ctx)
      cases g with
      | name p x ts =>
        cases l : local_ _ x ts with
        | some _ => exact .localName l
        | none => exact .name l ordinary.1 ordinary.2
      | _ => exact .other (by intro _ _ _ h; cases h)
  | unitFn body ih =>
    cases ed with
    | atSite s => exact site facts ctx s (.unitFn body)
    | lam sub => exact .unitFn (ih sub facts ctx)
  | fn body ih =>
    cases ed with
    | atSite s => exact site facts ctx s (.fn body)
    | lam sub =>
      apply Reads.fn
      intro u sh el
      apply ih u sh el _ facts (ctx.trans (List.suffix_cons ..))
      simp only [Closure.resume]
      split
      · exact sub
      · exact .lam sub
  | pair first l r left right =>
    cases ed with
    | atSite s => exact site facts ctx s (.pair first l r)
    | empty => cases first
    | tuple a b =>
      cases first
      exact .pair rfl (left a facts ctx) (right b facts ctx)
  | bind ann x pat b _ first body =>
    cases ed with
    | atSite s => exact site facts ctx s (.bind ann x pat b)
    | bind l r => exact .bind ann (first l facts ctx) pat (body r facts (ctx.trans (List.suffix_append ..)))
  | cases x arms eq b first body =>
    cases ed with
    | atSite s => exact site facts ctx s (.cases x arms eq b)
    | cases l r =>
      obtain ⟨_,arm,sub⟩ := arms.edit r
      exact .cases (first l facts ctx) arm eq (body sub facts (ctx.trans (List.suffix_append ..)))
  | rewrite pr mark b _ body =>
    cases ed with
    | atSite s => exact site facts ctx s (.rewrite pr mark b)
    | rewrite sub => exact .rewrite pr mark (body sub facts ctx)
  | conv _ eq ih => exact .conv (ih ed facts ctx) eq
  | compare _ eq ih => exact .compare (ih ed facts ctx) eq
  | split cover _ ih =>
    exact .split cover fun Ψ p => ih Ψ p ed (facts.trans (List.suffix_append ..)) ctx
  | impossible bad => exact .impossible bad
  | nil => rename_i _ args _ _; cases args; exact .nil
  | cons eq _ mem _ arg tail =>
    rename_i _ args facts ctx
    cases args with
    | cons l r => exact .cons eq (arg l facts ctx) mem (tail r facts ctx)
  | noFields => rename_i _ args _ _; cases args; exact .noFields
  | field _ _ first rest =>
    rename_i _ args facts ctx
    cases args with
    | cons l r => exact .field (first l facts ctx) (rest r facts ctx)
  | _ => trivial

/-- Fill all executable occurrences, including those below binders.
At each reading of x, y may denote a different but Same kernel term. -/
theorem Reads.fill {x y : Syn} {slot : String} {c : Syn}
    (h : Reads D Φ Γ (Syn.fill slot x c) t A)
    (ox : Syn.Ordinary x) (oy : Syn.Ordinary y)
    (replace : ∀ {Ψ Δ u B}, Φ <:+ Ψ → Γ <:+ Δ → Reads D Ψ Δ x u B →
      ∃ v, Reads D Ψ Δ y v B ∧ Same D Ψ B u v) :
    Reads D Φ Γ (Syn.fill slot y c) t A := by
  let rule : Syn → Syn → Prop := fun a b => a = x ∧ b = y
  refine h.edit (Syn.fillEdit (R := rule) ⟨rfl,rfl⟩ ox oy slot c) ?_
    (Φ₀ := Φ) (Γ₀ := Γ) ⟨[],rfl⟩ ⟨[],rfl⟩
  rintro Ψ Δ a b u B facts ctx ⟨rfl,rfl⟩ read
  obtain ⟨v,r,eq⟩ := replace facts ctx read
  exact .compare r eq

/-- No freshness or weakening premise: z scopes only over the returned name.
This tests the site condition even when the context rebinds z. -/
theorem Reads.fillLet {x : Syn} {slot : String} {c : Syn}
    (h : Reads D Φ Γ (Syn.fill slot x c) t A) (ox : Syn.Ordinary x)
    (z : String) (p q r : Pos) :
    Reads D Φ Γ (Syn.fill slot
      (.bind p none (.var q z) none x (.name r z [])) c) t A := by
  refine h.fill ox ?_ ?_
  · trivial
  intro Ψ Δ u B _ _ read
  refine ⟨u,.bind .none read .var (.var ?_),.equal (.compute (.refl _))⟩
  simp [local_]

#print axioms Reads.edit
#print axioms Reads.fill
#print axioms Reads.fillLet
end Surface.Reread.Judgement
