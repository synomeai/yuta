import ResultComposition
import ContextClosure

-- See check-result-contexts.sh for the two kernel versions.
namespace ResultContexts
open UK2 UK3 Yuta.Memory ReadSub ResultComposition ContextClosure

private theorem member {xs : List Expr} {x : Expr} {i : Nat} (h : x ∈ xs)
    (e : (footprint x).testBit i = true) : (footprint.all xs).testBit i = true := by
  induction xs with
  | nil => cases h
  | cons y ys ih =>
    rw [footprint.all,Nat.testBit_or,Bool.or_eq_true]
    rcases List.mem_cons.mp h with rfl|t
    · exact .inl e
    · exact .inr (ih t)

-- Erasure can only remove roots. For methods first recover membership
-- in the original branch list through both zips.
theorem source {d g t z} (h : TreeAt d g t z) :
    ∀ i, z.reads i = true → (footprint t).testBit i = true := by
  induction h using TreeAt.rec
    (motive_2 := fun _ _ xs es _ => ∀ i, es.reads i = true →
      (footprint.all xs).testBit i = true)
    (motive_3 := fun _ _ cs ms _ => ∀ i, ms.reads i = true →
      ∃ c ∈ cs, (footprint c.2.2).testBit i = true) with
  | var => intro i e; simp [Tree.reads] at e; subst i; simp [footprint,Nat.shiftLeft_eq]
  | univ | fam | pi | sigma => intro i e; cases e
  | nil _ e | empty _ e => cases e
  | lam _ ih =>
    intro i e
    simp [footprint,Nat.testBit_or,Nat.testBit_shiftRight,Nat.add_comm,ih (i+1) (by simpa [Tree.reads] using e)]
  | app _ _ _ _ f x =>
    intro i e
    simp only [Tree.reads,Bool.or_eq_true] at e
    rw [footprint,Nat.testBit_or,Bool.or_eq_true]
    exact e.imp (f i) (fun a => by simpa [footprint.all] using x i a)
  | pack _ _ ih =>
    intro i e
    rw [Tree.reads] at e
    have a := ih i e
    simp [footprint.all,Nat.testBit_or] at a
    simp [footprint,Nat.testBit_or]
    exact a.imp Or.inr id
  | split _ _ _ _ x t =>
    intro i e
    simp only [Tree.reads,Bool.or_eq_true] at e
    rw [footprint,Nat.testBit_or,Bool.or_eq_true]
    exact e.imp (fun a => by simp [Nat.testBit_or,x i a])
      (fun a => by simpa [Nat.testBit_shiftRight,Nat.add_comm] using t (i+2) a)
  | intro _ _ _ ih => simpa only [Tree.reads,footprint] using ih
  | elim _ _ _ _ _ x arms =>
    intro i e
    simp only [Tree.reads,Bool.or_eq_true] at e
    rw [footprint,Nat.testBit_or,Bool.or_eq_true]
    rcases e with a|a
    · exact .inr (x i a)
    · obtain ⟨⟨c,b,t⟩,m,r⟩ := arms i a
      exact .inl (by rw [Nat.testBit_or,Bool.or_eq_true]
                     exact .inr (member (List.of_mem_zip (List.of_mem_zip m).2).2 r))
  | skip _ _ ih =>
    rename_i i a
    simp [footprint.all,Nat.testBit_or,ih i a]
  | keep _ _ _ x xs =>
    rename_i i a
    simp only [Trees.reads,Bool.or_eq_true] at a
    rw [footprint.all,Nat.testBit_or,Bool.or_eq_true]
    exact a.imp (x i) (xs i)
  | cons _ _ x xs =>
    rename_i i a
    simp only [Methods.reads,Bool.or_eq_true] at a
    rcases a with a|a
    · exact ⟨_,List.mem_cons_self ..,x i a⟩
    · obtain ⟨c,m,r⟩ := xs i a
      exact ⟨c,List.mem_cons_of_mem _ m,r⟩

theorem phases {d g t z u} (p : Paid d g t z u) (a : Expr) :
    close g ((need z).ask true) ⊆ close g z.reads ∧
    close g z.reads ⊆ Param.dependencies g (footprint t ||| footprint a) := by
  apply stages g a _ (source p.tree)
  intro i e
  rw [← ReadSub.usage]
  exact (valid z i).2 e

def eager (x q : Need) := both x.use (bind q.use 1)

-- The head is supplied by the argument, not by a new external slot.
-- Include the argument even when the body ignores it.
theorem application {d g a t p z w u binder} (arg : Paid d g a p w)
    (body : Paid d (binder::g) t z u) (k : YutaUsage.Calls) (A : Expr)
    (b : Bool) (xs : Route) :
    let x := need p
    let q := need z
    let n := plug x q
    close g (n.ask b) ⊆ close g n.use ∧
    close g n.use ⊆ close g (eager x q) ∧
    close g (eager x q) ⊆ Param.dependencies g
      (footprint (.app (.lam k binder.mode binder.ty t) a) ||| footprint A) ∧
    UseSplit.Part (UK3.Usage.replaceTop w u) (n.ask b) ∧
    query b n xs = query b q (pass x xs) := by
  refine ⟨mono g ?_,mono g ?_,into ?_,paid arg body b,query_plug (valid p) (valid z) b xs⟩
  · intro i h
    have c := (valid p).plugged (valid z) i
    cases b <;> grind
  · intro i
    simp only [ResultComposition.plug,eager,both,ReadSub.bind]
    grind
  · intro i _ h
    simp only [eager,both,ReadSub.bind,ReadSub.usage,Bool.or_eq_true] at h
    simp only [footprint,Nat.testBit_or,Nat.testBit_shiftRight,Bool.or_eq_true]
    rcases h with h|h
    · exact .inl (.inr (source arg.tree i h))
    · exact .inl (.inl (.inr (by simpa [Nat.add_comm] using source body.tree (i+1) h)))

-- Exact distribution through the binder, including the interior case.
theorem returned (g : Ctx) (x q : Need) (b : Bool) (i : Nat) :
    i ∈ close g ((plug x q).ask b) ↔
    (q.ask b 0 = true ∧ i ∈ close g (x.ask true)) ∨
    i ∈ close g (bind (q.ask b) 1) ∨
    (q.use 0 = true ∧ i ∈ close g (x.ask false)) := by
  have empty : i ∉ close g zero := by
    intro h
    exact (least ..).mp h (fun _ => False)
      ⟨fun j _ e => Bool.noConfusion ((bit ..).mp e).2,fun _ _ _ e => e.elim⟩
  unfold ResultComposition.plug
  simp only [union]
  unfold ReadSub.bind
  unfold ReadSub.zero at empty
  cases q.ask b 0 <;> cases q.use 0 <;>
    simp [empty,or_assoc]

-- Every interior path needs the use row, even when ask omits the root.
theorem routeMiss {g : Ctx} {n : Need} {xs : Route} {b : Bool}
    (h : ∀ j c, (j,c) ∈ xs → j < g.length ∧
      j ∉ close g (if c then n.use else n.ask b)) : query b n xs = false := by
  apply Bool.eq_false_iff.mpr
  intro hit
  obtain ⟨⟨j,c⟩,m,r⟩ := List.any_eq_true.mp hit
  obtain ⟨l,f⟩ := h j c m
  apply f
  apply (Param.dependencies_cover ..).1 j l
  apply (bit ..).mpr
  exact ⟨l,by cases c <;> exact r⟩

open Arena
theorem safeAfter {sh t a z xs i h w r o v m body final out y rest} (g : Ctx)
    (ev : Eval sh h (selectEnv (Tree.reads t) r) t w o v)
    (frame : ReadSub.Frame r rest)
    (ev' : Eval sh w (selectEnv (Tree.reads body) (some ⟨m,v⟩::rest)) body final out y)
    (p : a <+: z) (ord : Ordered a) (fit : Fits ⟨z,i⟩ w)
    (post : Fits ⟨z,i⟩ final) (lt : i < h.length)
    (low : Below (r.filterMap id) a.length)
    (cov : ReadSub.Covers a r i xs)
    (bound : Below (Lifetime.inputs body.reads (some ⟨m,v⟩::r)) z.length)
    (b : Bool) (miss : ∀ j c, (j,c) ∈ xs → j < g.length ∧
      j ∉ close g (if c then (plug (need t) (need body)).use
                    else (plug (need t) (need body)).ask b)) :
    safe ⟨z,i⟩ b y :=
  resultSafe ev frame ev' p ord fit post lt low cov bound b (routeMiss miss)

-- Only ordinary graded operations after the two observations are given.
open ResultSub (supp unitUses)
theorem bySubstitution (g : Ctx) (x q : Need) (b : Bool) :
    close g ((plug x q).ask b) =
    close g (supp (plus
      (UK3.Usage.replaceTop (unitUses (x.ask true)) (unitUses (q.ask b)))
      (times (unitUses q.use 0) (unitUses (x.ask false))))) := by
  rw [graded x q b _ _ _ _ (ResultSub.sectionSupp _) (ResultSub.sectionSupp _)
    (ResultSub.sectionSupp _) (ResultSub.sectionSupp _)]

-- An eager argument reads slot 1, but substitution leaves only slot 0.
private def two : Ctx := [⟨.pass .reuse,.univ 0⟩,⟨.pass .reuse,.univ 0⟩]
theorem unusedArgument (d : Param.Column) :
    let x := need (.var 1)
    let q := need (.var 1)
    Paid d two (.var 1) (.var 1) (delta 1) ∧
    Paid d (⟨.pass .reuse,.univ 0⟩::two) (.var 1) (.var 1) (delta 1) ∧
    UK2.subst [.var 1] (.var 1) = .var 0 ∧
    close two (eager x q) = [0,1] ∧
    close two (plug x q).use = [0] ∧
    Param.dependencies two (footprint (UK2.subst [.var 1] (.var 1))) = [0] :=
  by
    have e : UK2.subst [.var 1] (.var 1) = .var 0 := by rw [UK2.subst,UK2.mapVars]; rfl
    exact ⟨.var rfl,.var rfl,e,rfl,rfl,by rw [e]; rfl⟩

-- Equal closed use and full return sets still do not determine composition.
-- A mask-level witness, not two interchangeable terms of a common type.
theorem closedAmbiguity :
    let x := need (.var 0)
    let y := need (.pair linear .index (.cons (.var 0) .nil))
    let q := need (.split linear .index (.var 0) (.var 1))
    close two x.use = close two y.use ∧
    close two (x.ask true) = close two (y.ask true) ∧
    close two ((plug x q).ask true) = [] ∧
    close two ((plug y q).ask true) = [0] :=
  ⟨rfl,rfl,rfl,rfl⟩

-- Looking only at the full result row is unsound as a query criterion.
theorem interior :
    let q := need (.split linear .index (.var 0) (.var 1))
    close two (q.ask true) = [] ∧ query true q [(0,true)] = true :=
  ⟨rfl,rfl⟩

-- The projected type context can be strictly larger than the read context.
theorem erasedDomain (d : Param.Column) :
    let t := Expr.pi .once .index (.var 0) (.univ 0)
    Paid d two t .imm UK3.zero ∧
    Param.dependencies two (footprint t ||| footprint (.univ 1)) = [0] ∧
    close two Tree.imm.reads = [] :=
  ⟨.imm .pi,rfl,rfl⟩

-- Even with the consumer fixed, there is no composition on just the two
-- closed lists for arbitrary erased trees. No claim about a refined type index.
theorem noTwoLists :
    ¬ ∃ f : List Nat → List Nat → List Nat, ∀ t : Tree,
      f (close two (need t).use) (close two ((need t).ask true)) =
        close two ((plug (need t) (need (.split linear .index (.var 0) (.var 1)))).ask true) := by
  rintro ⟨f,h⟩
  have a := h (.var 0)
  have b := h (.pair linear .index (.cons (.var 0) .nil))
  obtain ⟨u,v,p,q⟩ := closedAmbiguity
  rw [p,u,v] at a
  rw [q] at b
  have bad := a.symm.trans b
  cases bad

#print axioms phases
#print axioms application
#print axioms returned
#print axioms safeAfter
#print axioms bySubstitution
#print axioms noTwoLists
end ResultContexts
