import Yuta.Surface.Transparency.Reading.Patterns
import Yuta.Surface.Transparency.Reading.Lambda

namespace Surface.Reread.Reduce
open Yuta.Term Yuta.Metatheory Judgement
open _root_.Yuta.Typing (Declared)
variable {D : Language} {θ : SigMap} {v : View} {L : String → Prop} {hs : Hints}

theorem absent {x ts} (h : local_ v.vars x ts = none) :
    local_ (inputs θ v.vars) x ts = none := by
  unfold local_ at *
  split at h
  · rw [ite_eq_left ‹_›,lookupInputs,h]; rfl
  · rw [ite_eq_right ‹_›]

variable (decl : Declared D.sig) (full : D.sig.holes = [])
include decl full

theorem resolveFunction {n c d p x ts xs want t a}
    (H : Here D.sig D.marks L θ v c)
    (q : function hs n p x ts xs want v c = .ok ((t,a),d))
    (child : ∀ e ∈ xs, Extract D θ v L hs e) :
    ∃ f, Names v x f ∧ Args D [] (inputs θ v.vars) (θ.act (.global f.key))
      (θ.act f.ty) xs (θ.act t) (θ.act a) := by
  obtain _|n := n
  · cases q
  have call : ∀ {f c' e t a}, Names v x f → Here D.sig D.marks L θ v c' →
      Reread.apply hs n p (.global f.key) f.ty xs v c' = .ok ((t,a),e) →
      ∃ f, Names v x f ∧ Args D [] (inputs θ v.vars) (θ.act (.global f.key))
        (θ.act f.ty) xs (θ.act t) (θ.act a) := fun {f c' e t a} nm H' q => by
    obtain ⟨_,_,key,en,_,mi,st,_⟩ := id nm
    obtain ⟨k₁,k₂⟩ := H'.made.known.fns key en f mi st
    refine ⟨f,nm,extractArgs decl full H' ⟨H'.made.plain _ k₁,k₂.mono H'.made.plain,fun _ e => ?_⟩ q child⟩
    cases e; rw [SigMap.act]; exact H'.good.right.fns key en f mi st
  unfold Reread.function at q
  have q := readAt q
  cases ho : ownerOf v x with
  | none => rw [ho] at q; cases q
  | some md =>
    obtain ⟨m₁,d₁⟩ := md
    rw [ho] at q
    dsimp only at q
    split at q
    · rename_i none_
      cases hd : doneOf v (baseOf v m₁ d₁) with
      | none => rw [hd] at q; cases q
      | some f =>
        rw [hd] at q
        obtain ⟨k,e,rfl,mi,st⟩ := doneIn hd
        exact call ⟨m₁,d₁,_,e,ho,mi,st,by rw [ite_eq_left none_]⟩ H q
    · rename_i some_
      have look : Looks (ts.mapM fun t => do
          let some r ← refOf deep t | Reread.wrong t.pos "expected a type"
          return r) := Looks.mapM (fun t => (refOfLooks _ _).bind fun _ => by split; exact .pure _; exact .wrong) _
      obtain ⟨given,_,_,q⟩ := looksAt look q
      obtain ⟨fits,e₁,p₁,q₁⟩ := runBind.mp q
      obtain ⟨rs,p₂,sub,q₂⟩ := looksAt (distinctIn _ _) q₁
      obtain ⟨rfl,rfl⟩ := theOne q₂
      have mr := (sub _ (.head _)).resolve_right (by simp)
      obtain ⟨f,mf,c',d',l,q'⟩ := fittingRun (fun f => by refine Keeps.bind ((keep hs n).apply _ _ _ _) fun _ => ?_; keeps) p₁ _ mr
      obtain ⟨key,mk,hd⟩ := List.mem_filterMap.mp mf
      obtain ⟨⟨k,en⟩,mk,hk⟩ := List.mem_filterMap.mp mk
      obtain ⟨_,e,rfl,mi,st⟩ := doneIn hd
      dsimp only at hk
      split at hk
      · rename_i cond
        cases hk
        have nm : Names v x f := ⟨m₁,d₁,_,e,ho,mi,st,by rw [ite_eq_right some_]; exact (Bool.and_eq_true _ _ ▸ cond).1⟩
        obtain ⟨⟨t',a'⟩,e₂,p₃,q₃⟩ := runBind.mp q'
        have : (t',a') = (t,a) := by
          dsimp only at q₃
          split at q₃
          · obtain ⟨_,_,_,q₄⟩ := runBind.mp q₃
            obtain ⟨_,_,_,q₅⟩ := runBind.mp q₄
            rcases iteRun q₅ with q | q
            · cases q; rfl
            · obtain ⟨_,_,p,_⟩ := runBind.mp q; cases p
          · cases q₃; rfl
        cases this
        exact call nm (H.on l) p₃
      · cases hk

theorem allNames {p x ts} : Broad D hs (.name p x ts) := by
  intro v θ L scope n c d want t a H w q
  cases h : local_ v.vars x ts with
  | some pair =>
    obtain ⟨f,b⟩ := pair
    exact extractVar h H w q
  | none =>
    by_cases isRefl : (x == "refl" && ts.isEmpty) = true
    · simp only [Bool.and_eq_true,beq_iff_eq,List.isEmpty_iff] at isRefl
      obtain ⟨rfl,rfl⟩ := isRefl
      exact extractRefl h H w q
    obtain _|n := n
    · cases q
    unfold term at q
    dsimp only at q
    have q := readAt q
    rw [h] at q
    dsimp only at q
    rw [ite_eq_right isRefl] at q
    split at q
    · rename_i up
      have ne : (x == "refl") = false := by
        by_cases e : x = "refl"
        · subst x; cases up
        · simp [e]
      exact extractBuild decl full H w q (.bare (absent h) up ne) (by simp)
    · obtain ⟨f,nm,args⟩ := resolveFunction decl full H q (by simp)
      generalize θ.act t = termOut, θ.act a = typeOut at args ⊢
      cases args
      exact .declared (absent h) (scope _ _ nm).2

theorem allNamedCalls {p p' x ts xs} (children : ∀ e ∈ xs, Broad D hs e) :
    Broad D hs (.call p (.name p' x ts) xs) := by
  intro v θ L scope n c d want t a H w q
  have child : ∀ e ∈ xs, Extract D θ v L hs e := fun e i => children e i scope
  cases h : local_ v.vars x ts with
  | some pair =>
    obtain ⟨f,b⟩ := pair
    exact extractLocalCall decl full h child H w q
  | none =>
    obtain _|n := n
    · cases q
    unfold term at q
    dsimp only at q
    have q := readAt q
    rw [h] at q
    dsimp only at q
    split at q
    · exact extractBuild decl full H w q (.call (absent h) ‹_›) child
    · rename_i nu
      obtain ⟨f,nm,args⟩ := resolveFunction decl full H q child
      have info := scope _ _ nm
      exact .call (.name (absent h) (Bool.eq_false_iff.mpr nu) info.1)
        (.declared (absent h) info.2) args

#print axioms allNames
#print axioms allNamedCalls
end Surface.Reread.Reduce
