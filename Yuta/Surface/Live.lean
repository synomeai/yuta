import Yuta.Surface.Agreement
import Yuta.Kernel.OneContext.Live

/-! What the second reading does to a term, and the constants that the term has.
Settling a term, and replacing a constant by a new variable (`bindIn`), leave no
constant that was not there. -/
namespace Surface.Reread
open UK2 UK2.Expr UK3

variable {L : String → Prop} {n : Nat}

mutual
theorem replaceIn {x y : Expr} (hy : In L 0 y) : ∀ {e d n}, d ≤ n → In L n e → In L n (replace x y d e)
  | e,d,n,le,h => by
    rw [replace.eq_def]
    split
    · exact (hy.lift d).deeper (by omega)
    · match e,h with
      | .univ _,h | .var _,h | .global _,h => exact h
      | .pi ..,h | .lam ..,h | .sigma ..,h => exact ⟨replaceIn hy le h.1,replaceIn hy (Nat.succ_le_succ le) h.2⟩
      | .app ..,h => exact ⟨replaceIn hy le h.1,replaceIn hy le h.2⟩
      | .pack ..,h => exact ⟨replaceIn hy le h.1,replaceIn hy le h.2.1,replaceIn hy le h.2.2⟩
      | .split ..,h => exact ⟨replaceIn hy le h.1,replaceIn hy (Nat.succ_le_succ le) h.2.1,replaceIn hy (Nat.succ_le_succ (Nat.succ_le_succ le)) h.2.2⟩
      | .fam ..,h | .intro ..,h => exact replaceAllIn hy le h
      | .elim ..,h => exact ⟨replaceIn hy le h.1,replaceAllIn hy le h.2.1,replaceIn hy le h.2.2⟩
theorem replaceAllIn {x y : Expr} (hy : In L 0 y) : ∀ {es d n}, d ≤ n → Ins L n es → Ins L n (replaceAll x y d es)
  | [],_,_,_,_ => by rw [replaceAll]; trivial
  | _::_,_,_,le,h => by rw [replaceAll]; exact ⟨replaceIn hy le h.1,replaceAllIn hy le h.2⟩
end

theorem factsIn {facts : List (Expr × Expr)} (h : ∀ f ∈ facts, In L 0 f.1 ∧ In L 0 f.2) :
    ∀ {t}, In L 0 t → In L 0 (facts.foldl (fun t (x,y) => replace x y 0 t) t) := by
  induction facts with
  | nil => exact id
  | cons f fs ih => intro t k; exact ih (fun g m => h g (.tail _ m)) (replaceIn (h _ (.head _)).2 (Nat.zero_le _) k)

mutual
theorem expandIn {defs : List (String × Expr)} (h : ∀ k t, defs.lookup k = some t → In L 0 t) : ∀ {t n}, In L n t → In L n (expand defs t)
  | .global k,_,e => by
    rw [expand]
    cases q : defs.lookup k with
    | none => exact e
    | some t => exact (h k t q).deeper (Nat.zero_le _)
  | .univ _,_,e | .var _,_,e => by rw [expand] <;> first | exact e | simp
  | .pi ..,_,e | .lam ..,_,e | .sigma ..,_,e | .app ..,_,e => by rw [expand]; exact ⟨expandIn h e.1,expandIn h e.2⟩
  | .pack ..,_,e | .split ..,_,e => by rw [expand]; exact ⟨expandIn h e.1,expandIn h e.2.1,expandIn h e.2.2⟩
  | .fam ..,_,e | .intro ..,_,e => by rw [expand]; exact expandAllIn h e
  | .elim ..,_,e => by rw [expand]; exact ⟨expandIn h e.1,expandAllIn h e.2.1,expandIn h e.2.2⟩
theorem expandAllIn {defs : List (String × Expr)} (h : ∀ k t, defs.lookup k = some t → In L 0 t) : ∀ {es n}, Ins L n es → Ins L n (es.map (expand defs))
  | [],_,_ => trivial
  | _::_,_,e => ⟨expandIn h e.1,expandAllIn h e.2⟩
end

theorem ignoresIn : ∀ {m b t}, ignores m b = some t → In L n b → In L n t
  | 0,_,_,h,k => by cases h; exact k
  | m+1,b,t,h,k => by
    cases b <;> simp only [ignores,reduceCtorEq] at h
    split at h
    · exact ignoresIn h (In.subst (xs := [.univ 0]) k.2 ⟨trivial,trivial⟩)
    · cases h

mutual
theorem unmovedIn : ∀ {t n}, In L n t → In L n (unmoved t)
  | .univ _,_,e | .var _,_,e | .global _,_,e => by unfold unmoved; exact e
  | .pi ..,_,e | .lam ..,_,e | .sigma ..,_,e | .app ..,_,e => by unfold unmoved; exact ⟨unmovedIn e.1,unmovedIn e.2⟩
  | .pack ..,_,e | .split ..,_,e => by unfold unmoved; exact ⟨unmovedIn e.1,unmovedIn e.2.1,unmovedIn e.2.2⟩
  | .fam ..,_,e | .intro ..,_,e => by unfold unmoved; exact unmovedAllIn e
  | .elim k p m bs x,n,e => by
    have whole : In L n (.elim k p (unmoved m) (bs.map unmoved) (unmoved x)) := ⟨unmovedIn e.1,unmovedAllIn e.2.1,unmovedIn e.2.2⟩
    unfold unmoved
    split <;> try contradiction
    · rename_i e'
      cases e'
      split
      · rename_i t q
        split at q
        · exact ignoresIn q whole.2.1.1
        · cases q
      · exact whole
    · rename_i e'; cases e'; exact whole
    · exact e
theorem unmovedAllIn : ∀ {es n}, Ins L n es → Ins L n (es.map unmoved)
  | [],_,_ => trivial
  | _::_,_,e => ⟨unmovedIn e.1,unmovedAllIn e.2⟩
end

theorem computeIn {t u} (q : compute t = .ok u) (h : In L 0 t) : In L 0 u := h.star (Compute.star q)

theorem targetIn {fs : Equations} (f : ∀ p ∈ fs, In L 0 p.1 ∧ In L 0 p.2)
    {t} (h : In L n t) : In L n (target fs t) := by
  unfold target
  cases p : fs.lookup t with
  | none => exact h
  | some u => exact (f _ (lookupEdge p)).2.deeper (Nat.zero_le _)

theorem canonIn {fs : Equations} (f : ∀ p ∈ fs, In L 0 p.1 ∧ In L 0 p.2)
    {t} (h : In L n t) : In L n (canon fs t) := by
  induction t using Expr.rec (motive_2 := fun ts => ∀ {n}, Ins L n ts → Ins L n (ts.map (canon fs))) generalizing n with
  | nil => trivial
  | cons _ _ a b => rename_i n h; exact ⟨a h.1,b h.2⟩
  | var | global | univ => rw [canon_layer]; simp only [layer]; exact targetIn f h
  | pi _ _ _ _ a b | lam _ _ _ _ a b | sigma _ _ _ _ a b | app _ _ a b =>
    rw [canon_layer]; simp only [layer]; exact targetIn f ⟨a h.1,b h.2⟩
  | pack _ _ _ a b c | split _ _ _ a b c | elim _ _ _ _ _ a b c =>
    rw [canon_layer]; simp only [layer]; exact targetIn f ⟨a h.1,b h.2.1,c h.2.2⟩
  | fam _ _ a | intro _ _ _ a => rw [canon_layer]; simp only [layer]; exact targetIn f (a h)

theorem reduceWithIn {fs : Equations} (f : ∀ p ∈ fs, In L 0 p.1 ∧ In L 0 p.2)
    {seen t u} (q : reduceWith fs seen t = .ok u) (h : In L 0 t) : In L 0 u := by
  rw [reduceWith] at q
  dsimp only at q
  split at q
  · cases q; exact h
  · rw [bindOK] at q
    obtain ⟨v,p,q⟩ := q
    have k := computeIn p (canonIn f h)
    split at q
    · cases q; exact canonIn f h
    · split at q
      · exact reduceWithIn f q k
      · split at q
        · exact reduceWithIn f q k
        · cases q; exact canonIn f k
termination_by ((remaining fs seen).length, nodes t)
decreasing_by
  · exact Prod.Lex.right _ (by assumption)
  · exact Prod.Lex.left _ _ (freshMask (by assumption))

theorem settleIn' {defs : List (String × Expr)} {facts : List (Expr × Expr)} (d : ∀ k t, defs.lookup k = some t → In L 0 t)
    (f : ∀ f ∈ facts, In L 0 f.1 ∧ In L 0 f.2) {t u} (q : settleIn defs facts t = .ok u) (h : In L 0 t) : In L 0 u := by
  rw [settleIn,bindOK] at q
  obtain ⟨a,p,q⟩ := q
  rw [bindOK] at q
  obtain ⟨b,r,q⟩ := q
  have k := computeIn r (unmovedIn (computeIn p (expandIn d h)))
  unfold settleAt at q
  split at q
  · cases q; exact k
  · exact reduceWithIn f q k

/-! ### A constant that becomes a variable -/

/-- `θ`, with the value `u` for `k`. -/
def SigMap.set (θ : SigMap) (k : String) (u : Expr) : SigMap := ⟨θ.fam,fun j => if j = k then u else θ.glob j⟩
theorem setHere (θ : SigMap) (k u) : (SigMap.set θ k u).glob k = u := ite_eq_left rfl
theorem setThere {θ : SigMap} {k j u} (h : j ≠ k) : (SigMap.set θ k u).glob j = θ.glob j := ite_eq_right h
theorem setClosed {θ : SigMap} (cl : θ.Closed) {k u} (h : ∀ s, UK3.run s u = u) : (SigMap.set θ k u).Closed := by
  refine ⟨fun j s => ?_,cl.args,cl.types,cl.even,cl.alike⟩
  unfold SigMap.set; dsimp only; split
  · exact h s
  · exact cl.glob j s

theorem raisePlug (u : Expr) (h : ∀ s, UK3.run s u = u) : ∀ d, raises (plug [u]) d d = u
  | 0 => rfl
  | d+1 => by simp only [raises,up,raisePlug u h d,← runShift,h]

variable {k : String}
theorem notHere {e : Expr} {d} (h : ∀ j, e ≠ .global j) : (sameHead e (.global k) && e == UK2.lift d (.global k)) = false := by
  rw [show UK2.lift d (.global k) = .global k from by rw [← runShift,runGlobal]]
  refine Bool.and_eq_false_iff.mpr (.inr ?_)
  exact beq_eq_false_iff_ne.mpr (h k)

mutual
theorem boundIn : ∀ {e d}, In (fun j => L j ∨ j = k) d e → In L (d+1) (replace (.global k) (.var 0) d e)
  | .global j,d,h => by
    rw [replace.eq_def]
    split
    · rw [← runShift,runVar]; show 0+d < d+1; omega
    · rename_i ne
      rcases h with h | rfl
      · exact h
      · exact (ne (by rw [show UK2.lift d (.global j) = .global j from by rw [← runShift,runGlobal]]; simp [sameHead])).elim
  | .univ _,_,h => by rw [replace.eq_def,notHere (by simp)]; exact h
  | .var i,d,h => by rw [replace.eq_def,notHere (by simp)]; exact Nat.lt_succ_of_lt h
  | .pi ..,_,h | .lam ..,_,h | .sigma ..,_,h | .app ..,_,h => by rw [replace.eq_def,notHere (by simp)]; exact ⟨boundIn h.1,boundIn h.2⟩
  | .pack ..,_,h | .split ..,_,h => by rw [replace.eq_def,notHere (by simp)]; exact ⟨boundIn h.1,boundIn h.2.1,boundIn h.2.2⟩
  | .fam ..,_,h | .intro ..,_,h => by rw [replace.eq_def,notHere (by simp)]; exact boundAllIn h
  | .elim ..,_,h => by rw [replace.eq_def,notHere (by simp)]; exact ⟨boundIn h.1,boundAllIn h.2.1,boundIn h.2.2⟩
theorem boundAllIn : ∀ {es d}, Ins (fun j => L j ∨ j = k) d es → Ins L (d+1) (replaceAll (.global k) (.var 0) d es)
  | [],_,_ => by rw [replaceAll]; trivial
  | _::_,_,h => by rw [replaceAll]; exact ⟨boundIn h.1,boundAllIn h.2⟩
end

mutual
theorem boundAct {θ : SigMap} (cl : θ.Closed) {u} (hu : ∀ s, UK3.run s u = u) : ∀ {e d}, In L d e →
    UK3.run (raises (plug [u]) d) (θ.act (replace (.global k) (.var 0) d e)) = (SigMap.set θ k u).act e
  | .global j,d,h => by
    rw [replace.eq_def]
    split
    · rename_i q
      have e := eq_of_beq (Bool.and_eq_true_iff.mp q).2
      rw [show UK2.lift d (.global k) = .global k from by rw [← runShift,runGlobal]] at e
      cases e
      simp only [← runShift,runVar,SigMap.act,Nat.zero_add,raisePlug u hu,setHere]
    · rename_i ne
      have : j ≠ k := by
        rintro rfl
        exact ne (by rw [show UK2.lift d (.global j) = .global j from by rw [← runShift,runGlobal]]; simp [sameHead])
      simp only [SigMap.act,setThere this]; exact cl.glob _ _
  | .univ _,_,h => by rw [replace.eq_def,notHere (by simp)]; simp [SigMap.act]
  | .var i,d,h => by rw [replace.eq_def,notHere (by simp)]; simp only [SigMap.act,Bool.false_eq_true,ite_false]; exact belowVar (L := L) _ h
  | .pi ..,_,h => by
    rw [replace.eq_def,notHere (by simp)]; simp only [SigMap.act,Bool.false_eq_true,ite_false]
    rw [runPi,boundAct cl hu h.1]; exact congrArg _ (boundAct cl hu h.2)
  | .lam ..,_,h => by
    rw [replace.eq_def,notHere (by simp)]; simp only [SigMap.act,Bool.false_eq_true,ite_false]
    rw [runLam,boundAct cl hu h.1]; exact congrArg _ (boundAct cl hu h.2)
  | .sigma ..,_,h => by
    rw [replace.eq_def,notHere (by simp)]; simp only [SigMap.act,Bool.false_eq_true,ite_false]
    rw [runSigma,boundAct cl hu h.1]; exact congrArg _ (boundAct cl hu h.2)
  | .app ..,_,h => by
    rw [replace.eq_def,notHere (by simp)]; simp only [SigMap.act,Bool.false_eq_true,ite_false]
    rw [runApp,boundAct cl hu h.1,boundAct cl hu h.2]
  | .pack ..,_,h => by
    rw [replace.eq_def,notHere (by simp)]; simp only [SigMap.act,Bool.false_eq_true,ite_false]
    rw [runPack,boundAct cl hu h.1,boundAct cl hu h.2.1,boundAct cl hu h.2.2]
  | .split ..,_,h => by
    rw [replace.eq_def,notHere (by simp)]; simp only [SigMap.act,Bool.false_eq_true,ite_false]
    rw [runSplit,boundAct cl hu h.1]; exact congr (congrArg _ (boundAct cl hu h.2.1)) (boundAct cl hu h.2.2)
  | .fam ..,_,h => by
    rw [replace.eq_def,notHere (by simp)]; simp only [SigMap.act,Bool.false_eq_true,ite_false]
    rw [runFam,List.map_append,cl.argsRun,boundAllAct cl hu h]; rfl
  | .intro ..,_,h => by
    rw [replace.eq_def,notHere (by simp)]; simp only [SigMap.act,Bool.false_eq_true,ite_false]
    rw [runIntro,List.map_append,cl.argsRun,boundAllAct cl hu h]; rfl
  | .elim ..,_,h => by
    rw [replace.eq_def,notHere (by simp)]; simp only [SigMap.act,Bool.false_eq_true,ite_false]
    rw [runElim,← cl.idle,cl.idles,boundAct cl hu h.1,boundAllAct cl hu h.2.1,boundAct cl hu h.2.2]; rfl
theorem boundAllAct {θ : SigMap} (cl : θ.Closed) {u} (hu : ∀ s, UK3.run s u = u) : ∀ {es d}, Ins L d es →
    ((replaceAll (.global k) (.var 0) d es).map θ.act).map (UK3.run (raises (plug [u]) d)) = es.map (SigMap.set θ k u).act
  | [],_,_ => by rw [replaceAll]; rfl
  | _::_,_,h => by rw [replaceAll,List.map_cons,List.map_cons,List.map_cons,boundAct cl hu h.1,boundAllAct cl hu h.2]
end
end Surface.Reread
