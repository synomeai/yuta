import Yuta.Surface.LambdaSays

namespace Surface.Reread
open Yuta.Term Yuta.Metatheory
open _root_.Yuta.Typing (Sig)
open Yuta.Admission.Moves (El Ty Shut)

variable {s : Sig} {P : SigMap → Prop} {L : String → Prop} {v : View} {c d : Case}
  {a r : Expr}

abbrev under (c : Case) (r : Expr) : Expr :=
  replace (.global (freshName c.next)) (.var 0) 0 (Yuta.Term.lift 1 r)
abbrev Below (s : Sig) (P : SigMap → Prop) (L : String → Prop) (v : View) (c : Case)
    (a : Expr) (B : SigMap → Prop) (θ : SigMap) : Prop :=
  P θ ∧ Good L θ s v c ∧ Body s L c a B θ

theorem underIn (k : In (More L c) 0 r) : In L 1 (under c r) := by
  unfold under
  rw [Judgement.unlift k]
  exact boundIn k

theorem underAct {θ η : SigMap} {u} (k : In (More L c) 0 r) (cl : θ.Closed) (sh : Shut u)
    (x : Ext (More L c) (SigMap.set θ (freshName c.next) u) η) :
    Yuta.Term.subst [u] (θ.act (under c r)) = η.act r := by
  unfold under
  rw [Judgement.unlift k,x.act k,← runPlug]
  exact boundAct cl sh k

theorem Quiet.bindIn (k : String) (r : Expr) :
    Quiet (Reread.bindIn (.global k) r) fun _ _ t =>
      t = replace (.global k) (.var 0) 0 (Yuta.Term.lift 1 r) :=
  .pure fun _ _ => by rw [← runShift,runGlobal]

theorem runBelow {x : R Expr} {k : String} :
    below (.global k) x v c =
      match x v c with
      | .ok (y,_) => .ok (y,c)
      | .error (.open_ u b) =>
        match opens (.global k) u b v c with
        | .ok (true,_) => .error (.open_ u b)
        | .ok (false,_) => .error (.wrong "a match in this type cannot be compared")
        | .error e => .error e
      | .error .never => .error (.wrong "a case that cannot happen has no value in a type")
      | .error z => .error z := by
  unfold below
  rw [runCatch]
  unfold leaveBinder
  cases x v c with
  | ok r => cases r; rfl
  | error e =>
    cases e <;> try rfl
    rename_i u b
    change Except.bind (opens (.global k) u b v c) _ = _
    dsimp only
    cases opens (.global k) u b v c with
    | error => rfl
    | ok y => rcases y with ⟨_|_,_⟩ <;> rfl

/-- Open one parameter, keep only the syntactic abstraction and interpret
the result for each closed argument. -/
theorem Says.below {α} {x : Expr → R Expr} {f : Expr → Expr → R α} {A B}
    (m : Made L v c) (ka : In L 0 a)
    (child : Made (More L c) v (c.more a) →
      TypeIs s (Bound s P L v c a) (More L c) v (c.more a) (x (.global (freshName c.next))))
    (next : ∀ r, In (More L c) 0 r → Made L v (c.more a) →
      Says s (Below s P L v c a fun θ => Ty s.fams (θ.act r)) L v (c.more a)
        (f (.global (freshName c.next)) r) A B) :
    Says s P L v c (fresh a >>= fun z => Reread.below z (x z) >>= f z) A B := by
  let z := Expr.global (freshName c.next)
  let y := fresh a >>= fun u => Reread.below u (x u)
  have run : ∀ (v : View) (c : Case), y v c = Reread.below (.global (freshName c.next))
      (x (.global (freshName c.next))) v (c.more a) := fun _ _ => rfl
  have j := child (m.more ka)
  have md := m.back (laterMore c a)
  have g : Grow L c L (c.more a) := ⟨laterMore c a,fun _ h => h,fun _ h => h⟩
  have read : Says s P L v c y (fun _ r => In (More L c) 0 r)
      (fun θ r => Below s P L v c a (fun η => Ty s.fams (η.act r)) θ) := by
    constructor
    · intro r d ok
      rw [run,runBelow] at ok
      split at ok
      · rename_i t e q
        cases ok
        obtain ⟨_,grow,_,k,w⟩ := j.ok _ _ q
        refine ⟨L,g,md,k.mono grow.back,fun θ good p =>
          ⟨θ,.refl _ _,good.back m g.toLater,p,good,fun u sh el => ?_⟩⟩
        obtain ⟨η,ext,valid,ty⟩ := w _ (good.more m ka el sh) ⟨θ,u,p,good,sh,el,rfl⟩
        exact ⟨η,ext,valid.right.names.closed,ty⟩
      · split at ok <;> cases ok
      · cases ok
      · cases ok
    · intro t b err
      rw [run,runBelow] at err
      split at err
      · cases err
      · rename_i u a' ask
        split at err
        · rename_i d op; cases err
          obtain ⟨entry,mem,rfl,ne,src,eq⟩ := ((Quiet.opens _ _ _ _ _).1 _ _ op).2 rfl
          obtain ⟨_,_,grow,_,kt,_,_⟩ := j.opened _ _ ask
          have live : L entry.name := (grow.back _ kt).resolve_right ne
          have kb := settleIn' (fun k t h => (md.known.defs k t h).2.mono md.plain)
            md.prepared.scoped eq (md.typed _ mem src live)
          refine ⟨L,_,g,md,live,kb,fun θ good _ => ?_⟩
          have valid := good.back m g.toLater
          refine ⟨θ,.refl _ _,valid,?_⟩
          rw [SigMap.act]
          exact (valid.typed _ mem src live).conv (settleSame good.fits.names.closed good.fits.defs good.facts eq)
        · cases err
        · rename_i op; cases err
          obtain ⟨_,e⟩ := (Quiet.opens _ _ _ _ _).2 _ op; cases e
      · cases err
      · rename_i z _ _ _; cases err; grind
    · intro err
      rw [run,runBelow] at err
      split at err
      · cases err
      · split at err <;> cases err
        rename_i op
        obtain ⟨_,e⟩ := (Quiet.opens _ _ _ _ _).2 _ op; cases e
      · cases err
      · grind
  have result : Says s P L v c (y >>= f z) A B := by
    refine read.bindWith fun r d q => ?_
    obtain ⟨_,gr,_,kr,w⟩ := read.ok _ _ q
    have eq : d = c.more a := by
      rw [run,runBelow] at q
      split at q
      · cases q; rfl
      · split at q <;> cases q
      · cases q
      · cases q
    subst d
    refine ⟨L,_,g,fun θ good p => ?_,next _ kr md⟩
    obtain ⟨η,e,valid,pr⟩ := w θ good p
    exact ⟨η,e,pr.2.1.back m g.toLater,pr⟩
  exact ⟨result.ok,result.opened,result.never⟩

#print axioms Says.below
end Surface.Reread
