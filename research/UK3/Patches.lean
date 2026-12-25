import research.UK3.MorphismLaws

/-! Several people fill holes of one open signature. Each filler is checked
against the common signature, where every other hole is still unknown. The
fillers can then be merged in any order, and nothing is checked again. -/
namespace UK3
open UK2
open YutaUsage (D Q Mode Fits Rig rank)

variable {d e : Env} {abs : String → Bool} {θ : SigMap}

/-! Filling one hole after another -/

def fill (k : String) (x : Expr) : SigMap := {glob := fun j => if j = k then x else .global j}

/-- The hole `k` does not occur. -/
def misses (k : String) : Expr → Bool
  | .univ _ | .var _ => true
  | .global j => j != k
  | .pi _ _ a t | .lam _ _ a t | .sigma _ _ a t => misses k a && misses k t
  | .app f x => misses k f && misses k x
  | .pack s x y | .split s x y => misses k s && misses k x && misses k y
  | .fam _ xs | .intro _ _ xs => (xs.map (misses k)).all id
  | .elim _ _ m bs x => misses k m && (bs.map (misses k)).all id && misses k x

theorem fillMisses {k : String} {t : Expr} (x : Expr) (h : misses k t = true) :
    (fill k x).act t = t := by
  induction t using Expr.rec
    (motive_2 := fun xs => (xs.map (misses k)).all id = true → xs.map (fill k x).act = xs) with
  | _ => simp_all [SigMap.act,misses,fill]

theorem missesFill {j k : String} {x t : Expr} (hx : misses j x = true)
    (ht : misses j t = true) : misses j ((fill k x).act t) = true := by
  induction t using Expr.rec
    (motive_2 := fun xs => (xs.map (misses j)).all id = true →
      ((xs.map (fill k x).act).map (misses j)).all id = true) with
  | global i => simp only [SigMap.act,fill]; split <;> simp_all
  | _ => simp_all [SigMap.act,misses,fill]

/-- Two holes, where the first filler may not mention the second hole. The
second filler may mention the first hole; it is then filled there as well. -/
theorem exchange {a b : String} {x : Expr} (y t : Expr) (ne : a ≠ b)
    (free : misses b x = true) :
    (fill a x).act ((fill b y).act t) = (fill b ((fill a x).act y)).act ((fill a x).act t) := by
  rw [← SigMap.actComp,← SigMap.actComp]
  congr 1
  simp only [SigMap.comp,fill,SigMap.mk.injEq,Function.comp_def,true_and]
  funext k
  by_cases kb : k = b
  · subst kb
    simp [ne.symm,SigMap.act]
  · by_cases ka : k = a
    · subst ka
      have := fillMisses ((fill k x).act y) free
      simp only [fill] at this
      simp [kb,SigMap.act,this]
    · simp [ka,kb,SigMap.act]

abbrev Fillers := List (String × Expr)

/-- Apply the fillers in the given order. What is put in is also put into the
fillers that are still waiting. -/
def apply : Nat → Fillers → Expr → Expr
  | n+1,(k,x)::ps,t => apply n (ps.map fun p => (p.1,(fill k x).act p.2)) ((fill k x).act t)
  | _,_,t => t

/-- Holes have different names, and there is a rank such that a filler only
mentions holes of lower rank. Nothing else is asked. -/
structure Acyclic (r : String → Nat) (ps : Fillers) : Prop where
  names : (ps.map Prod.fst).Nodup
  lower : ∀ p ∈ ps, ∀ q ∈ ps, r p.1 ≤ r q.1 → misses q.1 p.2 = true

theorem Acyclic.perm {r ps qs} (h : Acyclic r ps) (p : ps.Perm qs) : Acyclic r qs :=
  ⟨(p.map _).nodup_iff.mp h.names,fun a ha b hb => h.lower a (p.mem_iff.mpr ha) b (p.mem_iff.mpr hb)⟩

theorem Acyclic.next {r k x ps} (h : Acyclic r ((k,x)::ps)) :
    Acyclic r (ps.map fun p => (p.1,(fill k x).act p.2)) := by
  refine ⟨?_,?_⟩
  · have := (List.nodup_cons.mp h.names).2
    simpa [List.map_map,Function.comp_def] using this
  · intro p hp q hq le
    obtain ⟨p,mp,rfl⟩ := List.mem_map.mp hp
    obtain ⟨q,mq,rfl⟩ := List.mem_map.mp hq
    have own := h.lower p (List.mem_cons_of_mem _ mp) q (List.mem_cons_of_mem _ mq) le
    by_cases c : r p.1 ≤ r k
    · rw [show (fill k x).act p.2 = p.2 from
        fillMisses x (h.lower p (List.mem_cons_of_mem _ mp) (k,x) (List.mem_cons_self ..) c)]
      exact own
    · exact missesFill (h.lower (k,x) (List.mem_cons_self ..) q (List.mem_cons_of_mem _ mq)
        (by simp only at le ⊢; omega)) own

/-- Every order gives the same term. -/
theorem anyOrder {r : String → Nat} {ps qs : Fillers} (p : ps.Perm qs) (h : Acyclic r ps) (t : Expr) :
    apply ps.length ps t = apply qs.length qs t := by
  suffices ∀ n (ps qs : Fillers), ps.length = n → ps.Perm qs → Acyclic r ps → ∀ t,
      apply n ps t = apply n qs t from p.length_eq ▸ this _ ps qs rfl p h t
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro ps qs len p
    induction p with
    | nil => intros; rfl
    | @cons a l m p _ =>
      intro h t
      obtain ⟨k,x⟩ := a
      cases n with
      | zero => simp at len
      | succ n => exact ih n (by omega) _ _ (by simpa using len) (p.map _) h.next _
    | swap a b l =>
      intro h t
      obtain ⟨i,x⟩ := a
      obtain ⟨j,y⟩ := b
      match n,len with
      | n+2,_ =>
        have ne : j ≠ i := by
          have := h.names
          simp at this
          exact this.1.1
        simp only [apply,List.map_cons,List.map_map,Function.comp_def]
        have m1 : (j,y) ∈ (j,y)::(i,x)::l := by simp
        have m2 : (i,x) ∈ (j,y)::(i,x)::l := by simp
        rcases Nat.le_total (r j) (r i) with le | le
        · have f := h.lower _ m1 _ m2 le
          have same : (fill i x).act y = y := fillMisses x f
          simp only [same,exchange x _ ne f]
        · have f := h.lower _ m2 _ m1 le
          have same : (fill j y).act x = x := fillMisses y f
          simp only [same,exchange y _ ne.symm f]
    | trans p q a b =>
      intro h t
      rw [a len h t]
      exact b (p.length_eq ▸ len) (h.perm p) t

/-! Merging fillers that were checked apart -/

/-- One telescope, one filler for each entry. `theirs` is the work of someone
who saw only the common signature: all older entries are unknown there.
`target` is an entry that is not filled, or that is filled in the target. -/
inductive Merged (d e : Env) (abs : String → Bool) :
    List Entry → SigMap → List Uses → Prop where
  | nil : Families d e abs φ → Merged d e abs [] ⟨φ,.global⟩ []
  | theirs {es : List Entry} {θ : SigMap} {vs : List Uses} {a : Entry} {x : Expr} {u : Uses} :
      Merged d e abs es θ vs → Delta.Fresh es a.name →
      (∃ s, Judges {d with globals := es} [] a.binding.ty s) →
      Judges {d with globals := es} [] x a.binding.ty →
      avoids abs x = true →
      Spends {d with globals := es} [] x u →
      Usage.Upper (resources {d with globals := es} []) u →
      (a.binding.mode.weight.get 0 = .many → Capture (resources {d with globals := es} []) u) →
      Merged d e abs (a::es) ⟨θ.fam,fun k => if k = a.name then θ.act x else θ.glob k⟩ (wire vs u::vs)
  | target {es : List Entry} {θ : SigMap} {vs : List Uses} {a : Entry} {x : Expr} {v : Uses} :
      Merged d e abs es θ vs → Delta.Fresh es a.name →
      (∃ s, Judges {d with globals := es} [] a.binding.ty s) →
      Judges e [] x (θ.act a.binding.ty) →
      (a.binding.mode.consumes = true → Spends e [] x v) →
      (a.binding.mode.weight.get 0 = .many → Capture (resources e []) v) →
      Merged d e abs (a::es) ⟨θ.fam,fun k => if k = a.name then x else θ.glob k⟩ (v::vs)

/-- Work checked apart is a filling of the whole, with nothing checked again.
The types of the holes may depend on each other. -/
theorem Merged.filled {es : List Entry} {vs : List Uses} (sig : Signature e)
    (m : Merged d e abs es θ vs) : Filled d e abs es θ vs := by
  induction m with
  | nil h => exact .nil h
  | theirs _ fresh ty j ok use hi kept ih =>
    have f := ih.closedFlow
    exact .cons ih fresh ty (ih.morphism.typed sig j ok)
      (fun _ => ih.morphism.spends sig use ok f hi) (fun many => f.capture _ (kept many))
  | target _ fresh ty j use kept ih => exact .cons ih fresh ty j use kept

/-- The unfinished program stays typed after the merge, and its usage is the
weighted sum. Only the budget of single-use globals is left to compare. -/
theorem Merged.accepted {vs : List Uses} (sig : Signature e)
    (m : Merged d e abs d.globals θ vs) {g : Ctx} {t a u}
    (j : Judges d g t a) (use : Spends d g t u) (ok : avoids abs t = true)
    (hi : Usage.Upper (resources d g) u) :
    Judges e (g.map θ.binder) (θ.act t) (θ.act a) ∧
      Spends e (g.map θ.binder) (θ.act t) (besides (wire vs) g.length u) :=
  (m.filled sig).preserves sig j use ok hi

/-- Single-use values of the program itself keep their usage exactly. -/
theorem localsKept (vs : List Uses) (n : Nat) (u : Uses) {i : Nat} (lt : i < n) :
    besides (wire vs) n u i = u i := by rw [besidesAt,ite_eq_left lt]

/-- The map of the theorem is the one that fills the newest hole first. -/
theorem mergeStep (θ : SigMap) (k : String) (x : Expr) :
    (⟨θ.fam,fun j => if j = k then θ.act x else θ.glob j⟩ : SigMap) = θ.comp (fill k x) := by
  simp only [SigMap.comp,fill,SigMap.mk.injEq,Function.comp_def]
  refine ⟨rfl,funext fun j => ?_⟩
  split <;> simp_all [SigMap.act]

def stack (φ : String → String) : Fillers → SigMap
  | [] => ⟨φ,.global⟩
  | (k,x)::ps => (stack φ ps).comp (fill k x)

/-- Newest hole first, and no filler mentions a newer hole or its own. Then
every order of filling ends in the term that the merge theorem speaks of. -/
theorem stackOrder {φ : String → String} {r : String → Nat} {ps qs : Fillers}
    (p : ps.Perm qs) (h : Acyclic r ps)
    (tel : ps.Pairwise fun a b => misses a.1 b.2 = true) (t : Expr) :
    (stack φ ps).act t = (stack φ []).act (apply qs.length qs t) := by
  rw [← anyOrder p h]
  clear p h
  induction ps generalizing t with
  | nil => rfl
  | cons a ps ih =>
    obtain ⟨k,x⟩ := a
    obtain ⟨hd,tl⟩ := List.pairwise_cons.mp tel
    have same : (ps.map fun p => (p.1,(fill k x).act p.2)) = ps := by
      conv => rhs; rw [← List.map_id ps]
      exact List.map_congr_left fun p m => by simp [fillMisses x (hd p m)]
    simp only [stack,List.length_cons,apply,same,SigMap.actComp]
    exact ih tl _

/-- Where every resource is reusable, as the holes of `yuta` are, no budget is
left to compare after a merge. -/
theorem reusableOnly {g : Ctx} {u : Uses} (all : ∀ b ∈ g, b.mode = .pass .reuse) : InBudget g u := by
  intro i
  rw [all _ (List.get_mem ..)]
  intro c
  match c with
  | 0 | 1 => cases (u i.val).get _ <;> decide

#print axioms exchange
#print axioms anyOrder
#print axioms stackOrder
#print axioms Merged.filled
#print axioms Merged.accepted
end UK3
