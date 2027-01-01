import Yuta.Surface_Checked

/-! Statements of the simultaneous induction for the second reading. -/
namespace Surface.Reread
open Yuta.Term Yuta.Term.Expr Yuta.Metatheory
open _root_.Yuta.Typing (Sig)
open Yuta.Admission.Moves (El Vals)

variable {s : Sig} {L : String → Prop}

abbrev Wants (s : Sig) (Q : SigMap → Prop) (L : String → Prop) (want : Option Expr) : Prop := ∀ g, want = some g → IsTy s Q L g
theorem Wants.none {Q} : Wants s Q L none := fun _ e => by cases e
theorem IsTy.want {Q g} (h : IsTy s Q L g) : Wants s Q L (some g) := fun _ e => by cases e; exact h
theorem Wants.on {Q Q' L'} {want} (h : Wants s Q L want) (g : Stays L Q L' Q') : Wants s Q' L' want := fun a e => (h a e).on g
theorem Vars.on {Q Q' L'} {vars} (h : Vars s Q L vars) (g : Stays L Q L' Q') : Vars s Q' L' vars := fun x i => (h x i).on g

/-- What a pattern gives. -/
abbrev VarsIs (s : Sig) (P : SigMap → Prop) (L : String → Prop) (v : View) (c : Case) (x : R (Option (List (String × Expr × Expr)))) : Prop :=
  Says s P L v c x (fun L r => ∀ vars, r = some vars → ∀ x ∈ vars, In L 0 x.2.1 ∧ In L 0 x.2.2)
    fun θ r => ∀ vars, r = some vars → ∀ x ∈ vars, El s.fams (θ.act x.2.1) (θ.act x.2.2)

/-- The remaining clauses whose recursive calls must carry the new state. -/
structure ReaderCore (s : Sig) (n : Nat) (H : Hints)
    (start : (SigMap → Prop) → (String → Prop) → View → Case → Prop)
    (values : (SigMap → Prop) → (String → Prop) → View → Case → List Expr → Prop) : Prop where
  written : ∀ {P L v c} e, start P L v c → TypeIs s P L v c (written H n e)
  family_ : ∀ {P L v c} p r xs, start P L v c → TypeIs s P L v c (family_ H n p r xs)
  indices : ∀ {P L v c} p as xs done, start P L v c → values P L v c done → IsTele s (Now s P L v c) L done.reverse (as.map Binder.index) →
    Says s P L v c (indices H n p as xs done) (fun L r => Ins L 0 r)
      fun θ r => ∃ more : List Expr, r = done ++ more ∧ Vals s.fams (done.reverse.map θ.act) ((as.map Binder.index).map θ.binder) (more.map θ.act)
  params : ∀ {P L v c} ps law once out seen, start P L v c → (∀ {P L v c} seen, start P L v c → TypeIs s P L v c (out seen)) →
    TypeIs s P L v c (params H n ps law once out seen)
  term : ∀ {P L v c} e want, start P L v c → Wants s (Now s P L v c) L want → TermIs s P L v c (term H n e want)
  build : ∀ {P L v c} p k xs want, start P L v c → Wants s (Now s P L v c) L want → TermIs s P L v c (build H n p k xs want)
  fields : ∀ {P L v c} k fs xs seen, start P L v c → values P L v c seen → fs.length = xs.length → IsTele s (Now s P L v c) L seen (fs.map (Field.binding k)) →
    Says s P L v c (fields H n k fs xs seen) (fun L r => Ins L 0 r ∧ r.length = seen.length+fs.length)
      fun θ r => ∃ more : List Expr, r = more.reverse ++ seen ∧ Vals s.fams (seen.map θ.act) ((fs.map (Field.binding k)).map θ.binder) (more.map θ.act)
  function : ∀ {P L v c} p x ts xs want, start P L v c → Wants s (Now s P L v c) L want → TermIs s P L v c (function H n p x ts xs want)

structure Readers (s : Sig) (n : Nat) (H : Hints)
    (start : (SigMap → Prop) → (String → Prop) → View → Case → Prop)
    (input : (SigMap → Prop) → (String → Prop) → View → Case → Expr → Expr → Prop)
    (values : (SigMap → Prop) → (String → Prop) → View → Case → List Expr → Prop)
    (pattern : (SigMap → Prop) → (String → Prop) → View → Case → Pat → Expr → Expr → Prop)
    (parts : (SigMap → Prop) → (String → Prop) → View → Case → List Pat → List Expr → List Expr → Prop) : Prop extends ReaderCore s n H start values where
  type : ∀ {P L v c} e, start P L v c → TypeIs s P L v c (type H n e)
  check : ∀ {P L v c} e a, start P L v c → IsTy s (Now s P L v c) L a → ValueIs s P L v c a (check H n e a)
  lambda : ∀ {P L v c} p ps body g, start P L v c → IsTy s (Now s P L v c) L g → AsIs s P L v c g (Hints.lambda H p ps body g (Reread.check H n body))
  apply : ∀ {P L v c} p f a xs, start P L v c → input P L v c f a → TermIs s P L v c (apply H n p f a xs)
  buildIn : ∀ {P L v c} p k xs inst, start P L v c → inst ∈ v.w.insts → TermIs s P L v c (buildIn H n p k xs inst)
  arms : ∀ {P L v c} p same x a split want arms, start P L v c → (∀ u ∈ same, input P L v c u.2.1 u.2.2) → input P L v c x a → Wants s (Now s P L v c) L want →
    TermIs s P L v c (armsOf H n p same x a split want arms)
  bindPat : ∀ {P L v c} q x a, start P L v c → pattern P L v c q x a → VarsIs s P L v c (bindPat H n q x a)
  bindAll : ∀ {P L v c} k qs xs fs seen, start P L v c → parts P L v c qs xs seen → IsTele s (Now s P L v c) L seen (fs.map (Field.binding k)) →
    AreVals s (Now s P L v c) L seen (fs.map (Field.binding k)) xs → VarsIs s P L v c (bindAll H n k qs xs fs seen)

/-- The reader inspects a value only at the type of that value. -/
abbrev Members (s : Sig) (H : Hints) (n : Nat) := Readers s n H
  (fun _ => Made) (fun P L v c => Is s (Now s P L v c) L) (fun _ _ _ _ _ => True)
  (fun P L v c _ => Is s (Now s P L v c) L) (fun _ _ _ _ _ _ _ => True)
end Surface.Reread
