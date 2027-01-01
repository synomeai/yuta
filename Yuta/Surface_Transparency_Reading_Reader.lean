import Yuta.Surface_Spoken
import Yuta.Surface_Selected
import Yuta.Surface_Capture

namespace Surface.Reread.Reduce
open Yuta.Term Yuta.Metatheory Judgement
open _root_.Yuta.Typing (Declared)
open Yuta.Admission.Moves (Ev)

variable {D : Language} {θ : SigMap} {v : View} {L : String → Prop} {hs : Hints}

/-- The child interface concerns only successful reader calls. -/
def Extract (D : Language) (θ : SigMap) (v : View) (L : String → Prop) (hs : Hints) (e : Syn) :=
  ∀ {n c d want t a}, Here D.sig D.marks L θ v c → Wants D.sig (One θ) L want →
    term hs n e want v c = .ok ((t,a),d) →
    Reads D [] (inputs θ v.vars) e (θ.act t) (θ.act a)

variable (decl : Declared D.sig) (full : D.sig.holes = [])

include decl full in
theorem extractArgs {p f a xs t b c d n}
    (H : Here D.sig D.marks L θ v c) (i : Is D.sig (One θ) L f a)
    (q : Reread.apply hs n p f a xs v c = .ok ((t,b),d))
    (child : ∀ e ∈ xs, Extract D θ v L hs e) :
    Args D [] (inputs θ v.vars) (θ.act f) (θ.act a) xs (θ.act t) (θ.act b) := by
  induction n generalizing c f a xs with
  | zero => cases q
  | succ n ih =>
    unfold Reread.apply at q
    split at q
    · cases q; exact .nil
    · rename_i x xs
      obtain ⟨a',ka,ea,q⟩ := settleAt_ H i.type q
      split at q
      · rename_i k u y C
        have i' := i.one ka ea
        obtain ⟨kd,_⟩ := i'.ty.dom H.closed
        obtain ⟨⟨r,b'⟩,e₁,p₁,q⟩ := runBind.mp q
        have H₁ := H.on ((keep hs n).term _ _ _ _ _ _ p₁)
        have ir := typedTerm decl full H kd.want p₁
        dsimp only at q
        obtain ⟨_,_,e₂,q⟩ := settleAt_ H₁ ir.type q
        obtain ⟨_,_,e₃,q⟩ := settleAt_ H₁ kd.live q
        split at q
        · rename_i e'; cases eq_of_beq e'
          have ir' := ir.one kd.live (e₂.trans e₃.symm)
          have tail := ih H₁ (ir'.sub H.closed i') q (fun e he => child e (.tail _ he))
          rw [SigMap.actSub (H.closed θ rfl),SigMap.act.eq_def θ (.app ..)] at tail
          rw [agreeEv,SigMap.act.eq_def θ (.pi ..)] at ea
          exact .cons (.compute ea) (.conv (child x (.head _) H kd.want p₁) (.compute (e₂.trans e₃.symm)))
            (fun _ => ⟨H.good.shut ir.live,ir'.mean θ rfl⟩) tail
        · obtain ⟨_,_,p,_⟩ := runBind.mp q; cases p
      · cases q

theorem lookup {x ts f a} (h : local_ v.vars x ts = some (f,a)) :
    local_ (inputs θ v.vars) x ts = some (θ.act f,θ.act a) := by
  unfold local_ at *
  split at h
  · rw [ite_eq_left ‹_›,lookupInputs,h]; rfl
  · cases h

theorem extractVar {x ts f a p} (h : local_ v.vars x ts = some (f,a)) :
    Extract D θ v L hs (.name p x ts) := by
  intro n c d want t b H _ q
  cases n with
  | zero => cases q
  | succ n =>
    unfold term at q
    dsimp only at q
    have q := readAt q
    rw [h] at q
    cases q
    exact .var (lookup h)

include decl full in
theorem extractLocalCall {x ts f a p p' xs} (h : local_ v.vars x ts = some (f,a))
    (child : ∀ e ∈ xs, Extract D θ v L hs e) :
    Extract D θ v L hs (.call p (.name p' x ts) xs) := by
  intro n c d want t b H _ q
  cases n with
  | zero => cases q
  | succ n =>
    unfold term at q
    dsimp only at q
    have q := readAt q
    rw [h] at q
    have ref : term hs 1 (.name p' x ts) none v c = .ok ((f,a),c) := by
      unfold term; dsimp only; refine runBind.mpr ⟨v,c,rfl,?_⟩; rw [h]; rfl
    have j := typedTerm decl full H (by simp [Wants]) ref
    exact .call (.localName (lookup h)) (.var (lookup h)) (extractArgs decl full H j q child)


theorem extractRefl {p} (no : local_ v.vars "refl" [] = none) :
    Extract D θ v L hs (.name p "refl" []) := by
  intro n c d want t a H w q
  cases n with
  | zero => cases q
  | succ n =>
    unfold term at q
    dsimp only at q
    have q := readAt q
    rw [no] at q
    cases want with
    | none => cases q
    | some g =>
      dsimp only at q
      obtain ⟨⟨k,ix,x,y⟩,p₁,_,q⟩ := looksAt (equationLooks _ _ _) q
      obtain ⟨ek,⟨b,found⟩,_,ag⟩ := equationIs (P := One θ) H.made ((w g rfl).on toNow) p₁
      dsimp only at q
      split at q
      · rename_i eq
        cases eq_of_beq eq
        cases q
        have e := ag θ ⟨rfl,H.good⟩
        simp only [Agree,actFam,List.map_append,List.map_cons,List.map_nil,← List.append_assoc] at e
        rw [actIntro,List.map_append,← List.append_assoc]
        apply Reads.conv _ (.compute e.symm)
        apply Reads.refl _ (H.marked.eq k b ek found).1
        change (inputs θ v.vars).lookup "refl" = none
        rw [lookupInputs,show v.vars.lookup "refl" = none from no]; rfl
      · obtain ⟨_,_,p,_⟩ := runBind.mp q; cases p

#print axioms extractArgs
#print axioms extractLocalCall
#print axioms extractRefl
end Surface.Reread.Reduce
