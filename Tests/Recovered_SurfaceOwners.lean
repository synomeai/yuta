import Yuta.Surface_Resolve

/-! 旧構築子照合の候補集合モデル。現在の名前解決の仕様とは区別する。 -/
open Surface
namespace Recovered.Owners
abbrev Key := String × String

/-- 同名の構築子が既知の提供元を一つでも共有するという旧条件。 -/
def agrees (known : String → Bool) (c : String) (ks ls : List Key) : Bool :=
  isNumeral c && (ks.isEmpty || ls.isEmpty) ||
    ks.any fun k => known k.1 && known k.2 && ls.contains k

theorem unique [BEq α] [LawfulBEq α] (xs : List α) : xs.eraseDups.Nodup := by
  match xs with
  | [] => simp
  | a :: xs =>
    rw [List.eraseDups_cons, List.nodup_cons]
    exact ⟨by simp [List.mem_eraseDups], unique _⟩
termination_by xs.length
decreasing_by
  simp only [List.length_cons]
  exact Nat.lt_succ_of_le (List.length_filter_le ..)

theorem canonical [BEq α] [LawfulBEq α] (le : α → α → Bool)
    (trans : ∀ a b c, le a b → le b c → le a c)
    (total : ∀ a b, (le a b || le b a) = true)
    (anti : ∀ a b, le a b → le b a → a = b)
    {xs ys : List α} (same : ∀ a, a ∈ xs ↔ a ∈ ys) :
    xs.eraseDups.mergeSort le = ys.eraseDups.mergeSort le := by
  have p : xs.eraseDups.Perm ys.eraseDups :=
    (List.perm_ext_iff_of_nodup (unique xs) (unique ys)).mpr fun a => by
      simpa only [List.mem_eraseDups] using same a
  exact List.Perm.eq_of_pairwise (le := fun a b => le a b = true)
    (fun a b _ _ => anti a b)
    (List.pairwise_mergeSort trans total _) (List.pairwise_mergeSort trans total _)
    ((List.mergeSort_perm _ _).trans (p.trans (List.mergeSort_perm _ _).symm))

theorem decls {xs ys : List String} (x : String) (h : ∀ a, a ∈ xs ↔ a ∈ ys) :
    Name.decls xs x = Name.decls ys x := by
  unfold Name.decls candidates
  congr 1
  apply canonical _ _ _ _ h
  · simp only [decide_eq_true_eq]
    exact fun _ _ _ => Std.le_trans
  · simp only [Bool.or_eq_true, decide_eq_true_eq]
    exact fun _ _ => Std.le_total
  · simp only [decide_eq_true_eq]
    exact fun _ _ => Std.le_antisymm

theorem ctors {xs ys : List (String × String)} (x : String) (h : ∀ a, a ∈ xs ↔ a ∈ ys) :
    Name.ctors xs x = Name.ctors ys x := by
  unfold Name.ctors
  congr 1
  apply canonical _ _ _ _ h
  · rintro ⟨a,i⟩ ⟨b,j⟩ ⟨c,k⟩
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    rintro (ab | ⟨rfl,ij⟩) (bc | ⟨rfl,jk⟩)
    · exact .inl (Std.lt_trans ab bc)
    · exact .inl ab
    · exact .inl bc
    · exact .inr ⟨rfl,Std.le_trans ij jk⟩
  · rintro ⟨a,i⟩ ⟨b,j⟩
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    by_cases ab : a < b
    · exact .inl (.inl ab)
    by_cases ba : b < a
    · exact .inr (.inl ba)
    have e := Std.le_antisymm (Std.not_lt.mp ba) (Std.not_lt.mp ab)
    exact (Std.le_total (a := i) (b := j)).elim (fun p => .inl (.inr ⟨e,p⟩))
      fun p => .inr (.inr ⟨e.symm,p⟩)
  · rintro ⟨a,i⟩ ⟨b,j⟩
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    rintro (ab | ⟨rfl,ij⟩) (ba | ⟨e,ji⟩)
    · exact (Std.lt_irrefl (Std.lt_trans ab ba)).elim
    · subst b; exact (Std.lt_irrefl ab).elim
    · exact (Std.lt_irrefl ba).elim
    · rw [Std.le_antisymm ij ji]

#print axioms ctors
#print axioms decls

/-- Owner selection only, before type arguments, fields and indices are checked.
The expectation is already resolved, including its provider. -/
inductive Reads (c : String) (ks : List Key) : Option Key → Key → Prop where
  | check (k) : isNumeral c ∨ k ∈ ks → Reads c ks (some k) k
  | infer (k) : isNumeral c = false → ks = [k] → Reads c ks none k

def probe (c : String) (ks : List Key) : Option Key :=
  if isNumeral c then none else match ks with | [k] => some k | _ => none

theorem probe_iff {c ks k} : probe c ks = some k ↔ Reads c ks none k := by
  constructor
  · unfold probe
    split
    · simp
    · rename_i h
      split
      · rintro e
        cases e
        exact .infer _ (by simpa using h) rfl
      · simp
  · intro h
    cases h with
    | infer _ hn hs => simp [probe, hn, hs]

theorem synchronized {c ks ls want i j known}
    (a : Reads c ks want i) (b : Reads c ls want j)
    (h : agrees known c ks ls) : i = j := by
  cases a with
  | check => cases b; rfl
  | infer _ hn hs =>
    cases b with
    | infer _ _ ht =>
      subst ks ls
      simp [agrees, hn] at h
      grind

/-- Exact extra requirement on owner probes when failures also affect control flow. -/
theorem probes {c ks ls known}
    (h : agrees known c ks ls) :
    probe c ks = probe c ls ↔ (probe c ks).isSome = (probe c ls).isSome := by
  refine ⟨congrArg Option.isSome, ?_⟩
  cases a : probe c ks <;> cases b : probe c ls <;> simp
  exact synchronized (probe_iff.mp a) (probe_iff.mp b) h

/-- A sequence of adaptive queries, with both failure and success continuations. -/
inductive Plan (α : Type) where
  | done (x : α)
  | ask (site : Nat) (next : Option Key → Plan α)

def execute (env : Nat → List Key) (name : Nat → String) : Plan α → α
  | .done x => x
  | .ask i next => execute env name (next (probe (name i) (env i)))

theorem replay {env env' : Nat → List Key} {name : Nat → String} {known}
    (h : ∀ i, agrees known (name i) (env i) (env' i))
    (status : ∀ i, (probe (name i) (env i)).isSome = (probe (name i) (env' i)).isSome)
    (p : Plan α) : execute env name p = execute env' name p := by
  induction p with
  | done => rfl
  | ask i next ih =>
    rw [execute,execute,(probes (h i)).mpr (status i)]
    apply ih

/-- In a speculative check, even failure to find an expected owner may be
observable. Here the candidates are canonical (no duplicate entries). -/
def query (c : String) (ks : List Key) : Option Key → Option Key
  | none => probe c ks
  | some k => if isNumeral c || ks.contains k then some k else none

theorem query_iff {c ks want k} : query c ks want = some k ↔ Reads c ks want k := by
  cases want with
  | none => exact probe_iff
  | some i =>
    constructor
    · simp [query]
      intro h e
      subst k
      exact .check _ h
    · intro h
      cases h with
      | check _ e => simp [query, e]

theorem all_queries {c : String} (hn : isNumeral c = false) (ks ls : List Key)
    (nk : ks.Nodup) (nl : ls.Nodup) :
    (∀ want, query c ks want = query c ls want) ↔ ∀ k, k ∈ ks ↔ k ∈ ls := by
  constructor
  · intro h k
    have e := congrArg Option.isSome (h (some k))
    by_cases a : k ∈ ks <;> by_cases b : k ∈ ls <;> simp_all [query]
  · intro h w
    cases w with
    | some i => simp [query,h]
    | none =>
      have perm := (List.perm_ext_iff_of_nodup nk nl).mpr h
      have len := perm.length_eq
      cases ks with
      | nil => cases ls <;> simp_all [query,probe]
      | cons k ks =>
        cases ls with
        | nil => simp at len
        | cons l ls =>
          cases ks <;> cases ls <;> simp_all [query,probe]

/-- Equality of the actual constructor names corresponds exactly to equal
answers for all expected owners and the inference query, on deduplicated inputs. -/
theorem ctors_iff_queries {c : String} (hn : isNumeral c = false) (ks ls : List Key)
    (nk : ks.Nodup) (nl : ls.Nodup) :
    Name.ctors ks c = Name.ctors ls c ↔ ∀ want, query c ks want = query c ls want := by
  rw [all_queries hn ks ls nk nl]
  refine ⟨fun h k => ?_, ctors c⟩
  unfold Name.ctors at h
  have he := (Name.ctor.inj h).1
  have e := congrArg (fun xs => k ∈ xs) he
  simpa only [List.mem_mergeSort, List.mem_eraseDups] using Iff.of_eq e

#print axioms ctors_iff_queries

/-- Two nullary constructors in an equation. Try the left first. -/
def equation (a b : List Key) : Option Key :=
  match probe "K" a with
  | some x => if b.contains x then some x else none
  | none => (probe "K" b).filter a.contains

def u : Key := ("A.U","A.U")
def v : Key := ("C.V","C.V")
def known : String → Bool := ["A.U","C.V"].contains

/-- Removing duplicate candidates preserves the name but can enable inference. -/
example : Name.ctors [u, u] "K" = Name.ctors [u] "K" ∧
    query "K" [u, u] none ≠ query "K" [u] none :=
  ⟨ctors _ (by simp), by decide⟩

/-- Numerals use the expected type even when it is absent from the candidates. -/
example : Name.ctors [u] "0" ≠ Name.ctors [] "0" ∧
    ∀ want, query "0" [u] want = query "0" [] want := by
  refine ⟨fun h => ?_, fun want => by cases want <;> rfl⟩
  unfold Name.ctors at h
  have e := congrArg (fun xs => u ∈ xs) (Name.ctor.inj h).1
  simp [List.mem_mergeSort, List.mem_eraseDups] at e

theorem switched :
    agrees known "K" [u] [u,v] ∧
    agrees known "K" [u,v] [v] ∧
    equation [u] [u,v] = some u ∧ equation [u,v] [v] = some v ∧ u ≠ v := by
  decide

/-- Inference can change hands even when all selected owners are known. -/
theorem crossed :
    Reads "K" [u] none u ∧ Reads "K" [u,v] (some u) u ∧
    Reads "K" [u,v] (some v) v ∧ Reads "K" [v] none v := by
  exact ⟨.infer _ (by decide) rfl, .check _ (.inr (by simp)),
    .check _ (.inr (by simp)), .infer _ (by decide) rfl⟩


#print axioms replay
#print axioms all_queries
#print axioms switched
#print axioms crossed
end Recovered.Owners
