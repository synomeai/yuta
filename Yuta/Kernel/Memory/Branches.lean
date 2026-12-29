import Yuta.Kernel.Memory.Open
namespace Yuta.Memory
open Frag Model
open YutaUsage (Mode)
abbrev BranchTable := List (Nat × Nat)
abbrev Picks := List (Nat × Mode)

theorem compact_shift (g : Env) (f : Nat → Bool) (n : Nat) :
    compact (shift n g) f = compact g f := by
  induction g generalizing f with
  | nil => rfl
  | cons u g ih =>
    rw [shift,List.map_cons]
    change compact (_ :: shift n g) _ = _
    rw [compact_cons,compact_cons,ih]
    cases u <;> rfl

theorem compact_twice (g : Env) (f : Nat → Bool) :
    compact (compact g f) f = compact g f := by
  induction g generalizing f with
  | nil => rfl
  | cons u g ih =>
    rw [compact_cons,compact_cons,compact_shift,ih]
    cases h : f 0 <;> cases u <;> rfl

theorem compact_size (g : Env) (f : Nat → Bool) :
    (sites (compact g f)).length = (captures g f).length := by
  induction g generalizing f with
  | nil => rfl
  | cons u g ih =>
    rw [compact_cons,captures_cons]
    cases h : f 0 <;> cases u <;> simp [sites_shift,ih]

def Branches (p : Program) (k : String) (arms : Methods) (env : Env) (table : BranchTable) :=
  compact env arms.reads = env ∧
  ∀ j ms bits t, arms.atTag j = some (ms,bits,t) →
    ∃ idx before, let arm : Arm := ⟨ms,bits,t.lower⟩
                  let b := t.lower.code (shift (arity arm) env) before
                  table[j]? = some (idx,arity arm) ∧ Window p before b.2 ∧
                    p.blocks[idx]? = some (b.1 ++ feed k table (captures env arms.reads) arm ++
                      cleanup (arity arm + (sites env).length))

theorem Methods.entry {arms : Methods} {j ms bits t}
    (z : arms.atTag j = some (ms,bits,t)) : arms.lower[j]? = some ⟨ms,bits,t.lower⟩ := by
  induction j generalizing arms with
  | zero =>
    cases arms with
    | nil => contradiction
    | cons => simp [Methods.atTag] at z; obtain ⟨rfl,rfl,rfl⟩ := z; rfl
  | succ j ih =>
    cases arms with
    | nil => contradiction
    | cons => exact ih z

theorem Methods.extendsAll (arms : Methods) : ∀ a ∈ arms.lower, Extends a.method := by
  induction arms using Methods.rec (motive_1 := fun _ => True) (motive_2 := fun _ => True)
  all_goals intros; first | trivial | simp [Methods.lower] at *; done |
    (rename_i arm rest _ ih a h; rw [Methods.lower,List.mem_cons] at h
     rcases h with rfl | h
     · exact arm.extendsCode
     · exact ih a h)

variable {k : String} {base : Nat} {table : BranchTable} {env : Env} {cs : Picks}
  {use : Nat → Bool} {xs : List (Arm × Nat)} {start : Blocks}

theorem install_keeps (good : ∀ x ∈ xs, Extends x.1.method) (start : Blocks) :
    let stop := (install k base table env cs use xs start).2
    start.length ≤ stop.length ∧ ∀ j < start.length, (∀ x ∈ xs, base+x.2 ≠ j) →
      stop[j]? = start[j]? := by
  induction xs generalizing start with
  | nil => exact ⟨Nat.le_refl _,fun _ _ _ => rfl⟩
  | cons x xs ih =>
    obtain ⟨a,i⟩ := x
    let b := a.method.code (shift (arity a) env) start
    let block := b.1 ++ feed k table (captures env use) a ++ cleanup (arity a+cs.length)
    let next := b.2.set (base+i) block
    have pre : start <+: b.2 := good (a,i) (.head _) _ _
    have le : start.length ≤ next.length := by simpa [next] using pre.length_le
    obtain ⟨sz,keep⟩ := ih (fun x m => good x (.tail _ m)) next
    refine ⟨Nat.le_trans le sz,?_⟩
    intro j lt dis
    refine (keep j (Nat.lt_of_lt_of_le lt le) (fun x m => dis x (.tail _ m))).trans ?_
    unfold next
    rw [List.getElem?_set_ne (dis (a,i) (.head _))]
    obtain ⟨tail,eq⟩ := pre
    rw [← eq,List.getElem?_append_left lt]

theorem installed {arms : List Arm} {off j : Nat} {a : Arm}
    (good : ∀ x ∈ arms, Extends x.method)
    (space : base + off + arms.length ≤ start.length) (hit : arms[j]? = some a)
    (k table env cs use) :
    let stop := (install k base table env cs use (arms.zipIdx off) start).2
    ∃ before, let b := a.method.code (shift (arity a) env) before
              start.length ≤ before.length ∧ b.2.length ≤ stop.length ∧
                Window ⟨[],stop⟩ before b.2 ∧
                stop[base+(off+j)]? = some (b.1 ++ feed k table (captures env use) a ++
                  cleanup (arity a+cs.length)) := by
  induction arms generalizing off start j with
  | nil => simp at hit
  | cons x xs ih =>
    let b := x.method.code (shift (arity x) env) start
    let block := b.1 ++ feed k table (captures env use) x ++ cleanup (arity x+cs.length)
    let next := b.2.set (base+off) block
    let stop := (install k base table env cs use (xs.zipIdx (off+1)) next).2
    have pre : start <+: b.2 := good x (.head _) _ _
    have le := pre.length_le
    have sz : next.length = b.2.length := List.length_set
    rw [List.length_cons] at space
    rw [List.zipIdx_cons]
    cases j with
    | succ j =>
      obtain ⟨before,l,w,q,f⟩ := ih (start := next) (off := off+1)
        (fun y m => good _ (.tail _ m)) (by omega) (j := j) hit
      rw [show off + (j+1) = off+1+j by omega]
      exact ⟨before,Nat.le_trans (by omega) l,w,q,f⟩
    | zero =>
      simp at hit
      subst a
      have keep : next.length ≤ stop.length ∧ ∀ i < next.length,
          (∀ z ∈ xs.zipIdx (off+1), base+z.2 ≠ i) → stop[i]? = next[i]? :=
        install_keeps (fun z m => good z.1 (List.mem_cons_of_mem _ (by simpa using List.mem_map_of_mem (f := Prod.fst) m))) next
      have bounds : ∀ z ∈ xs.zipIdx (off+1), base+off < base+z.2 ∧ base+z.2 < start.length := by
        intro z mem
        obtain ⟨i,l,rfl⟩ := List.getElem_of_mem mem
        have h : i < xs.length := by simpa using l
        simp only [List.getElem_zipIdx]
        omega
      refine ⟨start,Nat.le_refl _,show b.2.length ≤ stop.length by rw [← sz]; exact keep.1,?_,?_⟩
      · intro i lo hi
        change i < b.2.length at hi
        change stop[i]? = b.2[i]?
        rw [keep.2 i (by omega) (fun z m => by have := bounds z m; omega)]
        exact List.getElem?_set_ne (by omega)
      · change stop[base+off]? = some block
        rw [keep.2 _ (by omega) (fun z m => by have := bounds z m; omega)]
        simp [next,show base+off < b.2.length by omega]

def jumpTable (base : Nat) (arms : Methods) : BranchTable :=
  arms.lower.zipIdx.map fun (a,i) => (base+i,arity a)

def reserved (bs : Blocks) (arms : Methods) :=
  bs ++ List.replicate arms.lower.length ([] : List Op)

def armBlocks (k : String) (arms : Methods) (g : Env) (bs : Blocks) :=
  (install k bs.length (jumpTable bs.length arms) (compact g arms.reads)
    (captures g arms.reads) arms.reads arms.lower.zipIdx (reserved bs arms)).2

theorem reserved_le (bs : Blocks) (arms : Methods) (g : Env) (k : String) :
    (reserved bs arms).length ≤ (armBlocks k arms g bs).length :=
  (install_keeps (k := k) (base := bs.length) (table := jumpTable bs.length arms)
    (env := compact g arms.reads) (cs := captures g arms.reads) (use := arms.reads)
    (xs := arms.lower.zipIdx) (fun z m => arms.extendsAll _ (by
      simpa using List.mem_map_of_mem (f := Prod.fst) m)) (reserved bs arms)).1

theorem installedBranches {p g bs arms} (win : Window p bs (armBlocks k arms g bs)) :
    Branches p k arms (compact g arms.reads) (jumpTable bs.length arms) := by
  refine ⟨compact_twice _ _,?_⟩
  intro j ms bits t atTag
  have e := Methods.entry atTag
  have lt := (List.getElem?_eq_some_iff.mp e).choose
  obtain ⟨before,l,w,q,f⟩ := installed (base := bs.length) (off := 0) (start := reserved bs arms)
    arms.extendsAll (by simp [reserved]) e k (jumpTable bs.length arms) (compact g arms.reads)
    (captures g arms.reads) arms.reads
  have size := reserved_le bs arms g k
  have start : bs.length ≤ (reserved bs arms).length := by simp [reserved]
  refine ⟨bs.length+j,before,?_,?_,?_⟩
  · simp [jumpTable,List.getElem?_zipIdx,e]
  · intro i lo hi
    exact (win i (Nat.le_trans start (Nat.le_trans l lo)) (Nat.lt_of_lt_of_le hi w)).trans
      (q i lo hi)
  · rw [win _ (by omega) (by simp [reserved] at size; omega),compact_size]
    simpa [armBlocks] using f

end Yuta.Memory
