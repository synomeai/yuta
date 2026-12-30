import Lifetime

/-! The least surviving prefix of an immutable allocation history.
Composition is max, so an alias never adds an ownership ticket. -/
namespace Arena.Boundary
open UK2 UK3 OneContext Yuta.Memory Yuta.Memory.Model Arena.Pop Arena.Live
variable {a : History} {xs ys : Stack} {k i : Nat} {c d : Config} {s : Store}

noncomputable def endOf : Stack → Nat
  | [] => 0
  | x::xs => max (limit x.val) (endOf xs)

theorem join (xs ys : Stack) : endOf (xs ++ ys) = max (endOf xs) (endOf ys) := by
  induction xs <;> simp [endOf, *,Nat.max_assoc]

theorem bound : endOf xs ≤ k ↔ Arena.Below xs k := by
  induction xs with
  | nil => simp [endOf,Arena.Below,vals]
  | cons x xs ih =>
    rw [endOf,Nat.max_le,ih]
    cases e : x.val <;> simp [limit,Arena.Below,vals,e,or_imp,forall_and,Nat.succ_le_iff]

theorem exactPrefix (ord : Ordered a) :
    endOf xs ≤ k ↔ ∀ i, Flow.ReadsAt a xs i → i < k := by
  rw [bound]
  constructor
  · intro roots i h
    induction h with
    | root m => exact roots _ m
    | field _ hit m ih => exact Nat.lt_trans (ord _ _ _ hit _ m) (ih roots)
  · exact fun h j m => h _ (.root m)

def trim (s : Store) (k : Nat) : Store := ⟨s.next,pop k s.rows⟩

theorem kept (ord : Sorted s.next s.rows) :
    Has (trim s k) i ↔ i < k ∧ Has s i := by
  constructor
  · rintro ⟨x,h⟩
    have lt := (ord.cut k).bound h
    exact ⟨lt,x,(low lt).symm.trans h⟩
  · rintro ⟨lt,x,get⟩
    exact ⟨x,(low lt).trans get⟩

-- Every smaller prefix loses a readable cell, even in the presence
-- of holes left by earlier releases. No traversal of fields at runtime.
theorem trimIff (ok : Sound c s) (ord : Ordered c.history) :
    Sound c (trim s k) ↔ endOf c.stack ≤ k := by
  rw [exactPrefix ord]
  constructor
  · intro after i read
    obtain ⟨x,get,_⟩ := (exactGuard after).lookup i read
    exact ((exactGuard ok).sorted.cut k).bound get
  · intro low
    exact ⟨_,clipped (exactGuard ok) ord k,fun _ m => ⟨.root m,low _ (.root m)⟩⟩

theorem surrender (ok : Sound c s) (valid : Valid c) (own : OwnedStore s) :
    let t := trim s (endOf c.stack)
    Sound c t ∧ OwnedStore t ∧
    ∀ i, Has t i ↔ i < endOf c.stack ∧ Has s i := by
  exact ⟨(trimIff ok valid.1).mpr (Nat.le_refl _),
    returnRegion own (fun _ m => ((kept (exactGuard ok).sorted).mp m).2),
    fun _ => kept (exactGuard ok).sorted⟩

-- Associate a numeric boundary to a substituted context, in Prop only.
theorem fromContext {sig b g σ r u l} (q : Stock sig b g σ r u l)
    (ord : Ordered a) :
    endOf (Lifetime.inputs l r ++ xs) ≤ k ↔
      endOf xs ≤ k ∧ ∀ j i, Lifetime.Via a b σ r l j i → i < k := by
  rw [join,Nat.max_le,and_comm,exactPrefix (xs := Lifetime.inputs l r) ord]
  simp only [Lifetime.roots q]
  exact and_congr_right fun _ => ⟨fun f j i via => f i ⟨j,via⟩,
    fun f i via => by obtain ⟨j,h⟩ := via; exact f j i h⟩

theorem origins {sig b g σ r u col t tr} (paid : Paid col g t tr u)
    (q : Stock sig b g σ r u tr.reads) (ord : Ordered a)
    (keep : ∀ j x, r[j]? = some (some x) → (u j).get 1 ≠ 0 → limit x.val ≤ k) :
    endOf (Lifetime.inputs tr.reads r) ≤ k := by
  rw [exactPrefix ord]
  intro i read
  obtain ⟨j,used,x,get,_,path⟩ := (Lifetime.roots q).mp read
  have ne : (u j).get 1 ≠ 0 := fun zero =>
    Bool.false_ne_true (((paid.tracks j).1 zero).symm.trans used)
  exact (exactPrefix ord).mp (by simpa [endOf] using keep j x get ne) i path


-- Keep the boundary when changing the order/number of identical loans.
theorem reuseIdem (x : Slot) (xs : Stack) :
    endOf (⟨linear,x.val⟩::x::xs) = endOf (x::xs) := by
  simp [endOf,← Nat.max_assoc]

-- The existing application simulation restores the entire caller stack.
-- This contract quantifies over that stack, block layout and continuation.
theorem invoke {D : Fams} {b fn args t} (app : Applied D b fn args t) :
    ∃ b' v w, Ext b b' ∧ SoundBook D.sig b' ∧ Star t w ∧ Points b' v w ∧
    ∀ (p : Program) a xs ops, Corresponds (shareAt D.sig b.ty) p b.objs a →
      Ordered a → Arena.Below xs a.length → SlotsOK (shareAt D.sig b.ty) xs →
      ∃ z, Corresponds (shareAt D.sig b'.ty) p b'.objs z ∧
        Path (shareAt D.sig b'.ty) p.blocks
          ⟨a,⟨linear,fn⟩::(temps args ++ xs),.app::ops⟩ ⟨z,⟨linear,v⟩::xs,ops⟩ ∧
        (limit v ≤ a.length → endOf (⟨linear,v⟩::xs) ≤ a.length) := by
  obtain ⟨b',v,w,ext,book,red,pt,ev⟩ := app
  refine ⟨b',v,w,ext,book,red,pt,?_⟩
  have run : Invoke (shareAt D.sig b'.ty) b.objs fn args b'.objs v := by
    cases ev _ _ (.refl _) with
    | call get len safe ex allow body clear =>
      exact simApply get len safe ex allow body.simulate clear
  intro p a xs ops rel ord low safe
  have slots : SlotsOK (shareAt D.sig b'.ty) xs := by
    intro y m sh n ptr
    have lt := low _ (List.mem_map.mpr ⟨y,m,ptr⟩)
    unfold shareAt
    rw [(ext.2 n (rel.size ▸ lt)).2]
    exact safe y m sh n ptr
  obtain ⟨z,corr,path⟩ := run p a xs ops (Lifetime.extend rel ord ext) slots
  exact ⟨z,corr,path,fun old => Nat.max_le.mpr ⟨old,bound.mpr low⟩⟩

-- Returning a pre-existing value (including a captured loan) or an
-- immediate value returns the entire fresh segment, under arbitrary frames.
theorem noEscape {v : Value} {ops : List Op} (caller : Arena.Below xs k)
    (old : limit v ≤ k) (cov : Sound ⟨a,⟨linear,v⟩::xs,ops⟩ s) :
    ∀ i, k ≤ i → ¬ Has (trim s (endOf (⟨linear,v⟩::xs))) i := by
  intro i late mem
  have lt := ((kept (exactGuard cov).sorted).mp mem).1
  exact (Nat.not_lt_of_ge late) (Nat.lt_of_lt_of_le lt (Nat.max_le.mpr ⟨old,bound.mpr caller⟩))


-- The last conjunct of Lifetime.result suffices. In particular, if the
-- returned root is old, the body can use temporary slots above k internally.
theorem returned {sig b g σ r u col t tr z v ops}
    (paid : Paid col g t tr u) (q : Stock sig b g σ r u tr.reads)
    (ord : Ordered a)
    (dep : ∀ i, i < a.length → Flow.ReadsAt z [⟨linear,v⟩] i →
      ∃ j, Lifetime.Via a b σ r tr.reads j i)
    (keep : ∀ j x, r[j]? = some (some x) → (u j).get 1 ≠ 0 → limit x.val ≤ k)
    (caller : Arena.Below xs k) (old : limit v ≤ a.length)
    (ok : Sound ⟨z,⟨linear,v⟩::xs,ops⟩ s) (valid : Ordered z) :
    Sound ⟨z,⟨linear,v⟩::xs,ops⟩ (trim s k) ∧
    ∀ i, k ≤ i → ¬ Has (trim s (endOf (⟨linear,v⟩::xs))) i := by
  have small : endOf [⟨linear,v⟩] ≤ k := by
    apply (exactPrefix valid).mpr
    intro i read
    have lt := (exactPrefix valid).mp (by simpa [endOf] using old) i read
    exact (exactPrefix ord).mp (origins paid q ord keep) i
      ((Lifetime.roots q).mpr (dep i lt read))
  have cap : limit v ≤ k := by simpa [endOf] using small
  exact ⟨(trimIff ok valid).mpr (Nat.max_le.mpr ⟨cap,bound.mpr caller⟩),
    noEscape caller cap ok⟩

theorem exitIff {v : Value} {ops : List Op} (caller : Arena.Below xs k)
    (ok : Sound ⟨a,⟨linear,v⟩::xs,ops⟩ s) (ord : Ordered a) :
    Sound ⟨a,⟨linear,v⟩::xs,ops⟩ (trim s k) ↔ limit v ≤ k := by
  rw [trimIff ok ord]
  exact ⟨fun h => (Nat.max_le.mp h).1, fun h => Nat.max_le.mpr ⟨h,bound.mpr caller⟩⟩

#print axioms returned
#print axioms exitIff
#print axioms trimIff
#print axioms origins
#print axioms invoke
#print axioms noEscape
end Arena.Boundary
