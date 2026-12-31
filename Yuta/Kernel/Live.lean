import Yuta.Kernel.Moves
import Yuta.Kernel.Weaving

/-! Which constants and variables a term has. `In L n t` says that every
constant of `t` is in `L` and that its variables are below `n`. Computing and
replacing keep this, and two choices of values that agree on `L` give such a
term one meaning (`In.act`). -/
namespace Yuta.Metatheory
open Yuta.Term Yuta.Term.Expr

mutual
@[reducible] def In (L : String → Prop) : Nat → Expr → Prop
  | _,.univ _ => True
  | n,.var i => i < n
  | _,.global k => L k
  | n,.pi _ _ a t | n,.lam _ _ a t | n,.sigma _ _ a t => In L n a ∧ In L (n+1) t
  | n,.app f x => In L n f ∧ In L n x
  | n,.pack s x y => In L n s ∧ In L n x ∧ In L n y
  | n,.split x m t => In L n x ∧ In L (n+1) m ∧ In L (n+2) t
  | n,.fam _ xs | n,.intro _ _ xs => Ins L n xs
  | n,.elim _ _ m bs x => In L n m ∧ Ins L n bs ∧ In L n x
@[reducible] def Ins (L : String → Prop) : Nat → List Expr → Prop
  | _,[] => True
  | n,x::xs => In L n x ∧ Ins L n xs
end

variable {L M : String → Prop} {n m : Nat} {t u : Expr} {xs ys : List Expr}

theorem insAll : ∀ {xs}, Ins L n xs ↔ ∀ x ∈ xs, In L n x
  | [] => ⟨fun _ _ m => (by cases m),fun _ => trivial⟩
  | x::xs => ⟨fun h y m => by
      cases m with
      | head => exact h.1
      | tail _ m => exact insAll.mp h.2 y m,fun h => ⟨h x (.head _),insAll.mpr fun y m => h y (.tail _ m)⟩⟩
theorem Ins.of (h : ∀ x ∈ xs, In L n x) : Ins L n xs := insAll.mpr h
theorem Ins.mem (h : Ins L n xs) {x} (m : x ∈ xs) : In L n x := insAll.mp h x m
theorem Ins.append (h : Ins L n xs) (k : Ins L n ys) : Ins L n (xs ++ ys) := .of fun _ m => (List.mem_append.mp m).elim h.mem k.mem
theorem Ins.reverse (h : Ins L n xs) : Ins L n xs.reverse := .of fun _ m => h.mem (List.mem_reverse.mp m)
theorem Ins.sub (h : Ins L n xs) (w : ∀ x ∈ ys, x ∈ xs) : Ins L n ys := .of fun _ m => h.mem (w _ m)

mutual
theorem In.mono (h : ∀ k, L k → M k) : ∀ {t n}, In L n t → In M n t
  | .univ _,_,_ => trivial
  | .var _,_,k => k
  | .global _,_,k => h _ k
  | .pi .. ,_,k | .lam ..,_,k | .sigma ..,_,k | .app ..,_,k => ⟨In.mono h k.1,In.mono h k.2⟩
  | .pack ..,_,k | .split ..,_,k => ⟨In.mono h k.1,In.mono h k.2.1,In.mono h k.2.2⟩
  | .fam ..,_,k | .intro ..,_,k => Ins.mono h k
  | .elim ..,_,k => ⟨In.mono h k.1,Ins.mono h k.2.1,In.mono h k.2.2⟩
theorem Ins.mono (h : ∀ k, L k → M k) : ∀ {xs n}, Ins L n xs → Ins M n xs
  | [],_,_ => trivial
  | _::_,_,k => ⟨In.mono h k.1,Ins.mono h k.2⟩
end

mutual
theorem In.and : ∀ {t n}, In L n t → In M n t → In (fun k => L k ∧ M k) n t
  | .univ _,_,_,_ => trivial
  | .var _,_,k,_ => k
  | .global _,_,k,l => ⟨k,l⟩
  | .pi .. ,_,k,l | .lam ..,_,k,l | .sigma ..,_,k,l | .app ..,_,k,l => ⟨In.and k.1 l.1,In.and k.2 l.2⟩
  | .pack ..,_,k,l | .split ..,_,k,l => ⟨In.and k.1 l.1,In.and k.2.1 l.2.1,In.and k.2.2 l.2.2⟩
  | .fam ..,_,k,l | .intro ..,_,k,l => Ins.and k l
  | .elim ..,_,k,l => ⟨In.and k.1 l.1,Ins.and k.2.1 l.2.1,In.and k.2.2 l.2.2⟩
theorem Ins.and : ∀ {xs n}, Ins L n xs → Ins M n xs → Ins (fun k => L k ∧ M k) n xs
  | [],_,_,_ => trivial
  | _::_,_,k,l => ⟨In.and k.1 l.1,Ins.and k.2 l.2⟩
end

mutual
/-- Without the constants that `p` tells. -/
theorem In.without {p : String → Bool} : ∀ {t n}, mentions p t = false → In L n t → In (fun k => L k ∧ p k = false) n t
  | .univ _,_,_,_ => trivial
  | .var _,_,_,k => k
  | .global _,_,q,k => ⟨k,by rwa [mentions] at q⟩
  | .pi .. ,_,q,k | .lam ..,_,q,k | .sigma ..,_,q,k | .app ..,_,q,k => by
    simp only [mentions,Bool.or_eq_false_iff] at q
    exact ⟨In.without q.1 k.1,In.without q.2 k.2⟩
  | .pack ..,_,q,k | .split ..,_,q,k => by
    simp only [mentions,Bool.or_eq_false_iff] at q
    exact ⟨In.without q.1.1 k.1,In.without q.1.2 k.2.1,In.without q.2 k.2.2⟩
  | .fam ..,_,q,k | .intro ..,_,q,k => by rw [mentions] at q; exact Ins.without q k
  | .elim ..,_,q,k => by
    simp only [mentions,Bool.or_eq_false_iff] at q
    exact ⟨In.without q.1.1 k.1,Ins.without q.1.2 k.2.1,In.without q.2 k.2.2⟩
theorem Ins.without {p : String → Bool} : ∀ {xs n}, (xs.map (mentions p)).any id = false → Ins L n xs → Ins (fun k => L k ∧ p k = false) n xs
  | [],_,_,_ => trivial
  | _::_,_,q,k =>
    have q := Bool.or_eq_false_iff.mp q
    ⟨In.without q.1 k.1,Ins.without q.2 k.2⟩
end

mutual
theorem In.renamed : ∀ {t : Expr} {n m} {s : Sub}, (∀ i, i < n → ∃ j, j < m ∧ s i = .var j) → In L n t → In L m (run s t)
  | .univ _,_,_,_,_,_ => by rw [runUniv]; trivial
  | .var _,_,_,_,w,h => by obtain ⟨j,l,e⟩ := w _ h; rw [runVar,e]; exact l
  | .global _,_,_,_,_,h => by rw [runGlobal]; exact h
  | .pi ..,_,_,_,w,h => by rw [runPi]; exact ⟨In.renamed w h.1,In.renamed (renamedUp w) h.2⟩
  | .lam ..,_,_,_,w,h => by rw [runLam]; exact ⟨In.renamed w h.1,In.renamed (renamedUp w) h.2⟩
  | .sigma ..,_,_,_,w,h => by rw [runSigma]; exact ⟨In.renamed w h.1,In.renamed (renamedUp w) h.2⟩
  | .app ..,_,_,_,w,h => by rw [runApp]; exact ⟨In.renamed w h.1,In.renamed w h.2⟩
  | .pack ..,_,_,_,w,h => by rw [runPack]; exact ⟨In.renamed w h.1,In.renamed w h.2.1,In.renamed w h.2.2⟩
  | .split ..,_,_,_,w,h => by rw [runSplit]; exact ⟨In.renamed w h.1,In.renamed (renamedUp w) h.2.1,In.renamed (renamedUp (renamedUp w)) h.2.2⟩
  | .fam ..,_,_,_,w,h => by rw [runFam]; exact Ins.renamed w h
  | .intro ..,_,_,_,w,h => by rw [runIntro]; exact Ins.renamed w h
  | .elim ..,_,_,_,w,h => by rw [runElim]; exact ⟨In.renamed w h.1,Ins.renamed w h.2.1,In.renamed w h.2.2⟩
theorem Ins.renamed : ∀ {xs : List Expr} {n m} {s : Sub}, (∀ i, i < n → ∃ j, j < m ∧ s i = .var j) → Ins L n xs → Ins L m (xs.map (run s))
  | [],_,_,_,_,_ => trivial
  | _::_,_,_,_,w,h => ⟨In.renamed w h.1,Ins.renamed w h.2⟩
theorem renamedUp {n m} {s : Sub} (w : ∀ i, i < n → ∃ j, j < m ∧ s i = .var j) : ∀ i, i < n+1 → ∃ j, j < m+1 ∧ up s i = .var j
  | 0,_ => ⟨0,Nat.succ_pos _,rfl⟩
  | i+1,l => by
    obtain ⟨j,l,e⟩ := w i (Nat.lt_of_succ_lt_succ l)
    exact ⟨j+1,Nat.succ_lt_succ l,by simp only [up,e,← runShift,runVar]⟩
end

theorem In.lift (h : In L n t) (k : Nat) : In L (n+k) (Yuta.Term.lift k t) := by
  rw [← runShift]; exact h.renamed fun i l => ⟨i+k,Nat.add_lt_add_right l k,rfl⟩
theorem In.deeper (h : In L n t) (le : n ≤ m) : In L m t := by
  have := h.renamed (s := .var) (m := m) fun i l => ⟨i,Nat.lt_of_lt_of_le l le,rfl⟩
  rwa [idRun] at this
theorem Ins.deeper (h : Ins L n xs) (le : n ≤ m) : Ins L m xs := .of fun _ i => (h.mem i).deeper le

theorem inUp {s : Sub} (w : ∀ i, i < n → In L m (s i)) : ∀ i, i < n+1 → In L (m+1) (up s i)
  | 0,_ => Nat.succ_pos _
  | i+1,l => (w i (Nat.lt_of_succ_lt_succ l)).lift 1
mutual
theorem In.run : ∀ {t : Expr} {n m} {s : Sub}, (∀ i, i < n → In L m (s i)) → In L n t → In L m (Yuta.Metatheory.run s t)
  | .univ _,_,_,_,_,_ => by rw [runUniv]; trivial
  | .var _,_,_,_,w,h => by rw [runVar]; exact w _ h
  | .global _,_,_,_,_,h => by rw [runGlobal]; exact h
  | .pi ..,_,_,_,w,h => by rw [runPi]; exact ⟨In.run w h.1,In.run (inUp w) h.2⟩
  | .lam ..,_,_,_,w,h => by rw [runLam]; exact ⟨In.run w h.1,In.run (inUp w) h.2⟩
  | .sigma ..,_,_,_,w,h => by rw [runSigma]; exact ⟨In.run w h.1,In.run (inUp w) h.2⟩
  | .app ..,_,_,_,w,h => by rw [runApp]; exact ⟨In.run w h.1,In.run w h.2⟩
  | .pack ..,_,_,_,w,h => by rw [runPack]; exact ⟨In.run w h.1,In.run w h.2.1,In.run w h.2.2⟩
  | .split ..,_,_,_,w,h => by rw [runSplit]; exact ⟨In.run w h.1,In.run (inUp w) h.2.1,In.run (inUp (inUp w)) h.2.2⟩
  | .fam ..,_,_,_,w,h => by rw [runFam]; exact Ins.run w h
  | .intro ..,_,_,_,w,h => by rw [runIntro]; exact Ins.run w h
  | .elim ..,_,_,_,w,h => by rw [runElim]; exact ⟨In.run w h.1,Ins.run w h.2.1,In.run w h.2.2⟩
theorem Ins.run : ∀ {xs : List Expr} {n m} {s : Sub}, (∀ i, i < n → In L m (s i)) → Ins L n xs → Ins L m (xs.map (Yuta.Metatheory.run s))
  | [],_,_,_,_,_ => trivial
  | _::_,_,_,_,w,h => ⟨In.run w h.1,Ins.run w h.2⟩
end

theorem In.subst (h : In L (n+xs.length) t) (k : Ins L n xs) : In L n (Yuta.Term.subst xs t) := by
  rw [← runPlug]
  refine h.run fun i l => ?_
  unfold plug
  cases q : xs[i]? with
  | none => have := List.getElem?_eq_none_iff.mp q; show i - xs.length < n; omega
  | some x => exact k.mem (List.mem_of_getElem? q)

mutual
/-- With closed values for the constants, such a term is not changed by a
substitution above its variables. -/
theorem In.acted {θ : SigMap} (cl : θ.Closed) (s : Sub) : ∀ {t n}, In L n t → Yuta.Metatheory.run (raises s n) (θ.act t) = θ.act t
  | .univ _,_,_ => by simp [SigMap.act]
  | .var i,n,h => by rw [SigMap.act]; exact belowVar s h
  | .global k,_,_ => by simp only [SigMap.act]; exact cl k _
  | .pi ..,n,h => by simp only [SigMap.act]; rw [runPi,In.acted cl s h.1]; exact congrArg _ (In.acted cl s h.2)
  | .lam ..,n,h => by simp only [SigMap.act]; rw [runLam,In.acted cl s h.1]; exact congrArg _ (In.acted cl s h.2)
  | .sigma ..,n,h => by simp only [SigMap.act]; rw [runSigma,In.acted cl s h.1]; exact congrArg _ (In.acted cl s h.2)
  | .app ..,_,h => by simp only [SigMap.act]; rw [runApp,In.acted cl s h.1,In.acted cl s h.2]
  | .pack ..,_,h => by simp only [SigMap.act]; rw [runPack,In.acted cl s h.1,In.acted cl s h.2.1,In.acted cl s h.2.2]
  | .split ..,n,h => by
    simp only [SigMap.act]; rw [runSplit,In.acted cl s h.1]
    exact congr (congrArg _ (In.acted cl s h.2.1)) (In.acted cl s h.2.2)
  | .fam ..,_,h => by simp only [SigMap.act]; rw [runFam,Ins.acted cl s h]
  | .intro ..,_,h => by simp only [SigMap.act]; rw [runIntro,Ins.acted cl s h]
  | .elim ..,_,h => by simp only [SigMap.act]; rw [runElim,In.acted cl s h.1,Ins.acted cl s h.2.1,In.acted cl s h.2.2]
theorem Ins.acted {θ : SigMap} (cl : θ.Closed) (s : Sub) : ∀ {xs n}, Ins L n xs → (xs.map θ.act).map (Yuta.Metatheory.run (raises s n)) = xs.map θ.act
  | [],_,_ => rfl
  | _::_,_,h => by rw [List.map_cons,List.map_cons,In.acted cl s h.1,Ins.acted cl s h.2]
theorem belowVar (s : Sub) : ∀ {n i}, i < n → Yuta.Metatheory.run (raises s n) (.var i) = .var i
  | 0,_,h => absurd h (Nat.not_lt_zero _)
  | n+1,0,_ => by rw [runVar]; rfl
  | n+1,i+1,h => by
    have   := belowVar s (Nat.lt_of_succ_lt_succ h)
    rw [runVar] at this ⊢
    simp only [raises,up,this,← runShift,runVar]
end

mutual
/-- **Two choices of values that agree on the constants of a term.** -/
theorem In.act {θ η : SigMap} (f : η.fam = θ.fam) (g : ∀ k, L k → η.glob k = θ.glob k) : ∀ {t n}, In L n t → η.act t = θ.act t
  | .univ _,_,_ | .var _,_,_ => by simp only [SigMap.act]
  | .global k,_,h => by simp only [SigMap.act]; exact g k h
  | .pi ..,_,h | .lam ..,_,h | .sigma ..,_,h | .app ..,_,h => by simp only [SigMap.act,In.act f g h.1,In.act f g h.2]
  | .pack ..,_,h | .split ..,_,h => by simp only [SigMap.act,In.act f g h.1,In.act f g h.2.1,In.act f g h.2.2]
  | .fam ..,_,h | .intro ..,_,h => by simp only [SigMap.act,f]; rw [Ins.act f g h]
  | .elim ..,_,h => by simp only [SigMap.act,f,In.act f g h.1,In.act f g h.2.2]; rw [Ins.act f g h.2.1]
theorem Ins.act {θ η : SigMap} (f : η.fam = θ.fam) (g : ∀ k, L k → η.glob k = θ.glob k) : ∀ {xs n}, Ins L n xs → xs.map η.act = xs.map θ.act
  | [],_,_ => rfl
  | _::_,_,h => by rw [List.map_cons,List.map_cons,In.act f g h.1,Ins.act f g h.2]
end

theorem In.apps : ∀ {xs t}, In L n t → Ins L n xs → In L n (Yuta.Term.apps t xs)
  | [],_,h,_ => h
  | x::xs,t,h,k => In.apps (xs := xs) (t := .app t x) ⟨h,k.1⟩ k.2

mutual
theorem In.par : ∀ {t u n}, Par t u → In L n t → In L n u
  | _,_,_,.univ,h | _,_,_,.var,h | _,_,_,.global,h => h
  | _,_,_,.pi a b,h | _,_,_,.sigma a b,h | _,_,_,.lam a b,h | _,_,_,.app a b,h => ⟨In.par a h.1,In.par b h.2⟩
  | _,_,_,.pack a b c,h | _,_,_,.split a b c,h => ⟨In.par a h.1,In.par b h.2.1,In.par c h.2.2⟩
  | _,_,_,.fam a,h | _,_,_,.intro a,h => Ins.par a h
  | _,_,_,.elim a b c,h => ⟨In.par a h.1,Ins.par b h.2.1,In.par c h.2.2⟩
  | _,_,_,.beta a b,h => (In.par a h.1.2).subst ⟨In.par b h.2,trivial⟩
  | _,_,_,.pair a b c,h => (In.par a h.2.2).subst ⟨In.par c h.1.2.2,In.par b h.1.2.1,trivial⟩
  | _,_,_,.iota a b c arm _ _,h => by
    refine ((Ins.par b h.2.1).mem (List.mem_of_getElem? arm)).apps (.of fun x m => ?_)
    simp only [inputs,List.mem_flatMap] at m
    obtain ⟨⟨y,r⟩,q,m⟩ := m
    have hy := (Ins.par c h.2.2).mem (List.of_mem_zip q).1
    split at m
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with rfl | rfl
      · exact hy
      · exact ⟨In.par a h.1,Ins.par b h.2.1,hy⟩
    · cases List.mem_singleton.mp m; exact hy
theorem Ins.par : ∀ {xs ys n}, Pars xs ys → Ins L n xs → Ins L n ys
  | _,_,_,.nil,_ => trivial
  | _,_,_,.cons a b,h => ⟨In.par a h.1,Ins.par b h.2⟩
end
theorem In.star {t u} (p : Star t u) (h : In L n t) : In L n u := by
  induction p with
  | refl => exact h
  | cons p _ ih => exact ih (h.par p)
end Yuta.Metatheory
