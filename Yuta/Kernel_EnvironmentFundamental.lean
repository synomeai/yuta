import Yuta.Kernel_FundamentalLemma
import Yuta.Kernel_ReducibleElimination
import Yuta.Kernel_TypedReduction

open Yuta.Typing (TypesWith Listed)
open Yuta.Typing.Ordered (asSig)

-- Every typing rule respects the interpretation, for the whole syntax except
-- global names, which are expanded beforehand.
namespace Yuta.Metatheory
open Yuta.Term Expr

section
variable {M : Model} (good : M.Good)
include good

theorem fundamental {d g t a} (sig : Signature d) (noGlobals : d.globals = [])
    (ad : Adequate d M) (scopes : RowScopes d) (j : TypesWith Listed (asSig d) g t a) :
    ∀ s, Valid M s g → ∃ P, Means M (run s a) P ∧ P (run s t) := by
  have tame : Yuta.Typing.Tame (Means M) :=
    ⟨fun h j => h.join good j,fun h k => h.unique good k,fun h => h.candidate good⟩
  induction j using Yuta.Typing.Types.induct
    (motive_2 := fun g seen bs xs _ => ∀ s, Valid M s g →
      Args (Means M) (seen.map (run s)) (tel (raises s seen.length) bs) (xs.map (run s)))
    (motive_3 := fun g n Ps key ps m cs _ => (n,Ps,ps) = (0,[],[]) → (∀ z ∈ cs, rowClosed z.1.1 = true ∧ scopedTel 0 (z.1.1.fields.map (Field.binding key)) = true) → ∀ s, Valid M s g →
      ∀ z ∈ cs, ∃ sc P, branchScope key z.1.1 z.2.1 (run s m) = .ok sc ∧
        Means M (sc.expected key z.1.2 z.1.1 (run s m)) P ∧ P (run s z.2.2)) with
  | var e => intro s v; rw [runVar]; exact v _ _ e
  | global e => simp [Yuta.Typing.Listed,Yuta.Typing.Ordered.asSig,noGlobals] at e
  | univ =>
    rename_i l
    intro s _
    simp only [runUniv]
    exact ⟨_,.univ trivial,levelIff.mpr ⟨.intro _ fun _ r => (nomatch r),_,.univ (Nat.lt_succ_self l)⟩⟩
  | pi _ _ l r =>
    intro s v
    rw [runUniv,runPi]
    exact ⟨_,.univ trivial,(Logical.formation (Level.means (M := M)) (Means.candidate good) l r v).1 _⟩
  | sigma _ _ l r =>
    intro s v
    rw [runUniv,runSigma]
    exact ⟨_,.univ trivial,(Logical.formation (Level.means (M := M)) (Means.candidate good) l r v).2 _⟩
  | lam _ _ l r => exact Logical.abstraction (Level.means (M := M)) tame l r
  | app _ w _ l r => exact Logical.application tame w l r
  | pack _ w _ l r => exact Logical.pair (Level.means (M := M)) tame w l r
  | split _ w _ _ l r z => exact Logical.unpack (Level.means (M := M)) tame w l r z
  | @fam key _ _ xs h _ ih =>
    obtain ⟨f,found,rfl⟩ := Yuta.Typing.Ordered.sourceFamily h
    intro s v
    obtain ⟨N,F⟩ := ad _ _ found
    have h := ih s v
    simp only [List.map_nil,List.length_nil,raises,Yuta.Typing.Ordered.decl,sig.indices _ _ found] at h
    have i := F.args good h F.tel
    rw [← F.index] at i
    simp only [runUniv,runFam]
    exact ⟨_,.univ trivial,levelIff.mpr ⟨.family (h.strong fun _ _ h => h.candidate good) _,_,.fam F.known i⟩⟩
  | @intro key _ j row g xs h tag args ih =>
    obtain ⟨f,found,rfl⟩ := Yuta.Typing.Ordered.sourceFamily h
    intro s v
    obtain ⟨N,F⟩ := ad _ _ found
    have mem := List.mem_of_getElem? tag
    have loc := sig.rows _ _ found _ mem
    have h := ih s v
    simp only [List.map_nil,List.length_nil,raises,show tel s (row.fields.map (Field.binding key)) = _ from fixedTel loc.2 s] at h
    obtain ⟨fields,i⟩ := F.fields good h (F.rows _ mem)
    rw [List.append_nil] at i
    have len : xs.reverse.length = row.fields.length := by simpa using Yuta.Typing.instLength args
    have eq : (row.result.map (Yuta.Term.subst xs.reverse)).map (run s) =
        row.result.map (Yuta.Term.subst (xs.map (run s)).reverse) := by
      rw [List.map_map]
      apply List.map_congr_left
      intro a ha
      rw [Function.comp_apply,runSub,len,fixedRun (n := row.fields.length) (List.all_eq_true.mp loc.1 _ ha),List.map_reverse]
    rw [runFam,runIntro,eq]
    refine ⟨_,.fam trivial i,?_⟩
    rw [F.data] at fields ⊢
    exact Data.intro (smallTame F.good) tag fields (.constructor (h.strong fun _ _ h => h.candidate good) _ _)
  | @elim key _ g x ty ix m lv p bs h routes arms _ w _ _ _ _ r l z =>
    obtain ⟨f,found,rfl⟩ := Yuta.Typing.Ordered.sourceFamily h
    rw [Yuta.Typing.Ordered.motiveZero] at l
    simp only [Yuta.Typing.Ordered.decl] at routes arms
    intro s v
    obtain ⟨N,F⟩ := ad _ _ found
    obtain ⟨T,tm,hm⟩ := l s v
    rw [sig.motive _ _ found] at tm
    obtain ⟨P,px,hx⟩ := r s v
    have px' := px.join good (w.runBoth s)
    rw [runFam] at px'
    obtain ⟨rfl,_,ys,st,iy⟩ := px'.ofFam good
    have cs := z rfl (rowsZip (sig.rows _ _ found) _ _) s v
    have A : Arms M key f p (run s m) (bs.map (run s)) := by
      refine ⟨?_,?_⟩
      · intro b hb
        obtain ⟨b,inside,rfl⟩ := List.mem_map.mp hb
        obtain ⟨c,hc,rfl⟩ := caseOfArm routes arms inside
        obtain ⟨_,_,_,q,n⟩ := cs c hc
        exact (q.candidate good).strong n
      · intro j row b bits h k n
        rw [List.getElem?_map] at k
        obtain ⟨b,found,rfl⟩ := Option.map_eq_some_iff.mp k
        exact cs _ (caseMember h found n)
    have e : M.data key (ix.map (run s)) = M.data key ys := good.stable st.join
    obtain ⟨Q,q⟩ := motiveAt good F tm hm iy (e ▸ hx)
    have q' : Means M (apps (run s m) (ix.map (run s) ++ [run s x])) Q := by
      refine q.join good ?_
      unfold apps; rw [List.foldl_append,List.foldl_append]
      exact ((Yuta.Typing.Meet.of st.join.symm).2.apps _).app (.refl _)
    rw [runApps,List.map_append,runElim]
    exact ⟨Q,q',eliminate good F (scopes _ _ found) tm hm A hx _ q'⟩
  | conv _ c ih =>
    intro s v
    obtain ⟨P,p,m⟩ := ih s v
    exact ⟨P,p.join good (c.runBoth s),m⟩
  | nil => exact .nil
  | cons _ _ i k =>
    rename_i s v
    obtain ⟨P,p,m⟩ := i s v
    rw [runSub] at p
    exact .cons p m (k s v)
  | empty => rename_i h; cases h
  | branch raw _ _ _ i k =>
    rename_i zeroParams loc s v z h
    cases zeroParams
    have scope := Yuta.Typing.Ordered.scopeZero.mpr raw
    cases h with
    | head =>
      obtain ⟨sc,ok,eq⟩ := runBranch (loc _ (List.mem_cons_self ..)) scope s _
      obtain ⟨P,p,m⟩ := i s v
      simp only [Yuta.Typing.given] at p
      rw [eq] at p
      exact ⟨sc,P,ok,p,m⟩
    | tail _ h => exact k rfl (fun x hx => loc x (List.mem_cons_of_mem _ hx)) s v z h

end
end Yuta.Metatheory
