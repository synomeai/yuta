import Yuta.Surface.Here

namespace Surface.Reread
open Yuta.Term Yuta.Term.Expr Yuta.Metatheory
open _root_.Yuta.Typing (Sig Declared Decl)
open Yuta.Admission.Many (erase)
open Yuta.Admission.Moves (Even El Ty Vals Shut Ev Tells)

variable {hs : Hints} {s : Sig} {M : Marks} {all : List Spec} {home : String} {L : String → Prop} {θ θ' : SigMap} {v : View} {c d : Case}
variable (D : Declared s) (full : s.holes = []) {n : Nat}

theorem iteRun {α} {b : Prop} [Decidable b] {x y : R α} {r} (q : (if b then x else y) v c = r) : x v c = r ∨ y v c = r := by
  split at q
  · exact .inl q
  · exact .inr q
theorem openNot {α} {t a : Expr} {r} (q : (openUp t a : R α) v c = .ok r) : False := by
  cases q
theorem actHead (cl : θ.Closed) (seen : List Expr) (b : Binder) : θ.act (Yuta.Term.subst seen b.ty) = Yuta.Term.subst (seen.map θ.act) (θ.binder b).ty := SigMap.actSub cl ..

include D full in
/-- The constructor of a value belongs to the type of the value. -/
theorem tagInfo {k k' ix i xs inst b f} (H : Here s M L θ v c) (j : Is s (One θ) L (.intro k' i xs) (.fam k ix)) (hi : v.w.instOf k ix = some inst)
    (shown : ¬ Hidden v k) (at_ : c.env.families.lookup k = some (b,f)) :
    (θ.fam k').name = (θ.fam k).name ∧ ∃ x, (x,i) ∈ inst.ctors := by
  obtain ⟨G,S⟩ := H.good.right.tables k b f at_
  have w := j.mean θ rfl
  rw [actFam] at w
  obtain ⟨t,row',xs',tag,sx,st,args,land⟩ := w.dataAt D full S.found (S.first shown) (H.good.shut j.live) fun x i => by
    obtain ⟨x,i',rfl⟩ := List.mem_map.mp i; exact H.good.shut (Ins.mem j.type i')
  rw [actIntro] at st
  obtain ⟨key,rfl,_⟩ := st.ofIntro
  refine ⟨key,?_⟩
  obtain ⟨row,tag,_,re⟩ := S.row shown tag
  have land := Ev.back re land
  cases b' : inst.ctors.any (·.2 == i) with
  | true =>
    obtain ⟨⟨x,t⟩,m,e⟩ := List.any_eq_true.mp b'
    cases eq_of_beq e; exact ⟨x,m⟩
  | false =>
    exfalso
    obtain ⟨p,l,a,l',b,h1,h2,ne⟩ := H.made.known.sorted k b f ix inst i row at_ hi tag b'
    have := land.get (i := p) (by simp [h1]; rfl) (by simp [h2]; rfl)
    simp only [Yuta.Admission.Moves.Ev,SigMap.act,List.map_nil,Yuta.Term.subst,mapVars,erase] at this
    exact ne (Yuta.Admission.Moves.Even.ofIntro this).2.1

/-- What fits was made in some case. -/
theorem fittingRun {α β : Type} {f : α → R β} (kf : ∀ x, Keeps (f x)) : ∀ {xs : List α} {c rs d}, fitting xs f v c = .ok (rs,d) →
    ∀ r ∈ rs, ∃ x ∈ xs, ∃ c' d', Later c c' ∧ f x v c' = .ok (r,d')
  | [],c,rs,d,q,r,i => by unfold Reread.fitting at q; cases q; cases i
  | x::xs,c,rs,d,q,r,i => by
    unfold Reread.fitting at q
    obtain ⟨o,e,p,q₁⟩ := runBind.mp q
    obtain ⟨rs',e',p',q₂⟩ := runBind.mp q₁
    have l := (kf x).attempt _ _ _ _ p
    cases q₂
    rcases List.mem_append.mp i with i | i
    · rw [runAttempt] at p
      split at p
      · rename_i q'
        cases p
        simp only [Option.toList_some,List.mem_singleton] at i
        subst i
        exact ⟨x,.head _,_,_,.refl _,q'⟩
      · cases p; cases i
      · cases p
    · obtain ⟨y,m,c',d',l',w⟩ := fittingRun kf p' r i
      exact ⟨y,.tail _ m,c',d',l.trans l',w⟩

theorem theOne {p : Pos} {m₁ m₂ : String} {rs : List (Expr × Expr)} {r} (q : (match rs with | [r] => pure r | [] => Reread.wrong p m₁ | _ => Reread.wrong p m₂ : R (Expr × Expr)) v c = .ok (r,d)) :
    rs = [r] ∧ d = c := by
  split at q
  · cases q; exact ⟨rfl,rfl⟩
  · cases q
  · cases q


end Surface.Reread
