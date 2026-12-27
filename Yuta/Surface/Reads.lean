import Yuta.Surface.Calls

/-! Statements of the simultaneous induction for the second reading. -/
namespace Surface.Reread
open UK2 UK2.Expr UK3
open _root_.Param (Sig)
open OneContext.Moves (El Vals)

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

/-- What every reader says with the bound `n`. -/
structure Reads (s : Sig) (n : Nat) : Prop where
  type : ∀ {P L v c} e, Made L v c → TypeIs s P L v c (type n e)
  written : ∀ {P L v c} e, Made L v c → TypeIs s P L v c (written n e)
  family_ : ∀ {P L v c} p r xs, Made L v c → TypeIs s P L v c (family_ n p r xs)
  indices : ∀ {P L v c} p as xs done, Made L v c → IsTele s (Now s P L v c) L done.reverse (as.map Binder.index) →
    Says s P L v c (indices n p as xs done) (fun L r => Ins L 0 r)
      fun θ r => ∃ more : List Expr, r = done ++ more ∧ Vals s.fams (done.reverse.map θ.act) ((as.map Binder.index).map θ.binder) (more.map θ.act)
  check : ∀ {P L v c} e a, Made L v c → IsTy s (Now s P L v c) L a → ValueIs s P L v c a (check n e a)
  params : ∀ {P L v c} ps law once out seen, Made L v c → (∀ {P L v c} seen, Made L v c → TypeIs s P L v c (out seen)) →
    TypeIs s P L v c (params n ps law once out seen)
  term : ∀ {P L v c} e want, Made L v c → Wants s (Now s P L v c) L want → TermIs s P L v c (term n e want)
  lambda : ∀ {P L v c} p ps body g, Made L v c → IsTy s (Now s P L v c) L g → AsIs s P L v c g (lambda n p ps body g)
  apply : ∀ {P L v c} p f a xs, Made L v c → Is s (Now s P L v c) L f a → TermIs s P L v c (apply n p f a xs)
  build : ∀ {P L v c} p k xs want, Made L v c → Wants s (Now s P L v c) L want → TermIs s P L v c (build n p k xs want)
  buildIn : ∀ {P L v c} p k xs inst, Made L v c → inst ∈ v.w.insts → TermIs s P L v c (buildIn n p k xs inst)
  fields : ∀ {P L v c} k fs xs seen, Made L v c → fs.length = xs.length → IsTele s (Now s P L v c) L seen (fs.map (Field.binding k)) →
    Says s P L v c (fields n k fs xs seen) (fun L r => Ins L 0 r ∧ r.length = seen.length+fs.length)
      fun θ r => ∃ more : List Expr, r = more.reverse ++ seen ∧ Vals s.fams (seen.map θ.act) ((fs.map (Field.binding k)).map θ.binder) (more.map θ.act)
  function : ∀ {P L v c} p x ts xs want, Made L v c → Wants s (Now s P L v c) L want → TermIs s P L v c (function n p x ts xs want)
  arms : ∀ {P L v c} p same x a split want arms, Made L v c → Vars s (Now s P L v c) L same → Is s (Now s P L v c) L x a → Wants s (Now s P L v c) L want →
    TermIs s P L v c (armsOf n p same x a split want arms)
  bindPat : ∀ {P L v c} q x a, Made L v c → Is s (Now s P L v c) L x a → VarsIs s P L v c (bindPat n q x a)
  bindAll : ∀ {P L v c} k qs xs fs seen, Made L v c → IsTele s (Now s P L v c) L seen (fs.map (Field.binding k)) →
    AreVals s (Now s P L v c) L seen (fs.map (Field.binding k)) xs → VarsIs s P L v c (bindAll n k qs xs fs seen)

theorem Reads.zero : Reads s 0 := by
  constructor <;> intros <;> first | (unfold Reread.armsOf; exact .deep) | exact .deep

end Surface.Reread
