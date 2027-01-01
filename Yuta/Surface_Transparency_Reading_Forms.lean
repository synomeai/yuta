import Yuta.Surface_Transparency_Reading_Reader
import Yuta.Surface_HintReads

namespace Surface.Reread.Reduce
open Yuta.Term Yuta.Metatheory Judgement
open _root_.Yuta.Typing (Declared)
open Yuta.Admission.Moves (Ev)

variable {D : Language} {θ : SigMap} {v : View} {L : String → Prop} {hs : Hints}

variable (decl : Declared D.sig) (full : D.sig.holes = [])
include decl full

theorem extractCheck {c d n e a t} (child : Extract D θ v L hs e)
    (H : Here D.sig D.marks L θ v c) (k : IsTy D.sig (One θ) L a)
    (q : check hs n e a v c = .ok (t,d)) :
    Reads D [] (inputs θ v.vars) e (θ.act t) (θ.act a) := by
  obtain _|n := n
  · cases q
  unfold Reread.check at q
  obtain ⟨⟨u,b⟩,e₁,p,q⟩ := runBind.mp q
  have H₁ := H.on ((keep hs n).term _ _ _ _ _ _ p)
  have j := child H k.want p
  have i := TermIs.at ((reads decl full hs n).term _ _ H.made (k.want.on toNow)) H p
  dsimp only at q
  split at q
  · rename_i e'; cases eq_of_beq e'; cases q; exact j
  · obtain ⟨b',_,e₂,q⟩ := settleAt_ H₁ i.type q
    obtain ⟨a',_,e₃,q⟩ := settleAt_ H₁ k.live q
    split at q
    · rename_i e'; cases eq_of_beq e'; cases q
      exact j.conv (.compute (e₂.trans e₃.symm))
    · obtain ⟨_,_,p,_⟩ := runBind.mp q; cases p

theorem extractOther {p f xs} (no : ∀ q x ts, f ≠ .name q x ts)
    (head : Extract D θ v L hs f) (child : ∀ e ∈ xs, Extract D θ v L hs e) :
    Extract D θ v L hs (.call p f xs) := by
  intro n c d want t a H _ q
  cases n with
  | zero => cases q
  | succ n =>
    have q : (do let (f,a) ← term hs n f none; Reread.apply hs n p f a xs : R (Expr × Expr)) v c = .ok ((t,a),d) := by
      cases f <;> first | exact (no _ _ _ rfl).elim | (unfold Reread.term at q; exact q)
    obtain ⟨⟨t₁,a₁⟩,e₁,p₁,q₁⟩ := runBind.mp q
    exact .call (.other no) (head H .none p₁) (extractArgs decl full
      (H.on ((keep hs n).term _ _ _ _ _ _ p₁)) (typedTerm decl full H .none p₁) q₁ child)

theorem extractTuple {p b x} {a₀ : Surface.Param} (ax : a₀.ty = some x)
    (first : Extract D θ v L hs x) (second : Extract D θ v L hs b) :
    Extract D θ v L hs (.tuple p a₀ b) := by
  intro n c d want t a H w q
  obtain _|n := n
  · cases q
  unfold Reread.term at q
  dsimp only at q
  rw [ax] at q
  dsimp only at q
  cases want with
  | some g =>
    dsimp only at q
    obtain ⟨g',kg,eg,q⟩ := settleAt_ H (w g rfl).live q
    split at q
    · rename_i b₁ b₂ A B
      obtain ⟨kA,kB⟩ := ((w g rfl).one kg eg).parts H.closed
      obtain ⟨u,e₁,p₁,q₁⟩ := runBind.mp q
      obtain ⟨r,e₂,p₂,q₂⟩ := runBind.mp q₁
      cases q₂
      have H₁ := H.on ((keep hs n).check _ _ _ _ _ _ p₁)
      have j := typedCheck decl full H kA p₁
      have J₁ := extractCheck decl full first H kA p₁
      have J₂ := extractCheck decl full second H₁ (kB _ j) p₂
      refine Reads.conv ?_ (.compute eg.symm)
      rw [SigMap.act.eq_def θ (.pack ..),SigMap.act.eq_def θ (.sigma ..)]
      refine .pair ax J₁ ?_
      rwa [SigMap.actSub (H.closed θ rfl)] at J₂
    · cases q
  | none =>
    dsimp only at q
    have mode : ∀ (w : World) a, Keeps (do return if shareShape w.env.data (← Reread.settle a) then reuse else lin : R YutaUsage.Grant) :=
      fun _ a => (Looks.bind (Quiet.looks (.settle _)) fun _ => .pure _).keeps
    obtain ⟨⟨t₁,a₁⟩,e₁,p₁,q₁⟩ := runBind.mp q
    obtain ⟨⟨t₂,a₂⟩,e₂,p₂,q₂⟩ := runBind.mp q₁
    have H₁ := H.on ((keep hs n).term _ _ _ _ _ _ p₁)
    have J₁ := first H .none p₁
    have J₂ := second H₁ .none p₂
    dsimp only at q₂
    have q₂ := readAt q₂
    obtain ⟨m₁,_,_,q₃⟩ := runBind.mp q₂
    obtain ⟨m₂,_,_,q₄⟩ := runBind.mp q₃
    cases q₄
    rw [SigMap.act.eq_def θ (.pack ..),SigMap.act.eq_def θ (.sigma ..)]
    refine .pair ax J₁ ?_
    rwa [SigMap.actLift (H.closed θ rfl),Yuta.Typing.dropOne]

theorem extractRewrite {p back e b}
    (first : Extract D θ v L hs e) (second : Extract D θ v L hs b) :
    Extract D θ v L hs (.rewrite p back e b) := by
  intro n c d want t a H w q
  obtain _|n := n
  · cases q
  unfold Reread.term at q
  cases want with
  | none => cases q
  | some g =>
    dsimp only at q
    obtain ⟨⟨t₁,a₁⟩,e₁,p₁,q₁⟩ := runBind.mp q
    have H₁ := H.on ((keep hs n).term _ _ _ _ _ _ p₁)
    have j := typedTerm decl full H .none p₁
    obtain ⟨⟨k,ix,x,y⟩,p₂,_,q₂⟩ := looksAt (equationLooks _ _ _) q₁
    obtain ⟨ek,⟨⟨_,_⟩,at_⟩,k',ag⟩ := equationIs (P := One θ) H₁.made (j.ty.on toNow) p₂
    have says := eqSays decl full H₁.made at_ ek ((j.on toNow).conv k'.live ag) θ ⟨rfl,H₁.good⟩
    have lx : In L 0 x ∧ In L 0 y := ⟨Ins.mem k'.live (by simp),Ins.mem k'.live (by simp)⟩
    have step := ag θ ⟨rfl,H₁.good⟩
    simp only [Agree,actFam,List.map_append,List.map_cons,List.map_nil,← List.append_assoc] at step
    have pr := (first H .none p₁).conv (.compute step)
    have mark := (H₁.marked.eq k _ ek at_).1
    have go : ∀ {x y}, In L 0 y → Agree θ x y → (do return (← check hs n b (replace x y 0 (← Reread.settle g)),g) : R (Expr × Expr)) v e₁ = .ok ((t,a),d) →
        Reads D [] (inputs θ v.vars) (.rewrite p back e b) (θ.act t) (θ.act a) := fun {x y} ly eq q => by
      obtain ⟨g',kg,eg,q⟩ := settleAt_ H₁ (w g rfl).live q
      obtain ⟨r,e₂,p₃,q₃⟩ := runBind.mp q
      have e' : Agree θ g' (replace x y 0 g') := replaceSame (H.closed θ rfl) eq g' 0
      cases q₃
      exact .rewrite pr mark (.conv (extractCheck decl full second H₁
        ((w _ rfl).one (replaceIn ly (Nat.le_refl _) kg) (eg.trans e')) p₃)
        (.compute (eg.trans e').symm))
    dsimp only at q₂
    cases back with
    | true => exact go lx.1 says.symm q₂
    | false => exact go lx.2 says q₂

#print axioms extractRewrite
#print axioms extractCheck
#print axioms extractOther
#print axioms extractTuple
end Surface.Reread.Reduce
