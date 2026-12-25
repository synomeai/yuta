import YutaRun.Handoff

/-! B2.5a. Generate typed rebuilds, then certify the exact emitted VM
spine against a declaration-derived layout, independently of the generator. -/
namespace GeneratedRows
open YutaCore YutaUsage YutaRun YutaRun.Direct YutaRun.Direct.Elim Meaning
variable {d : Decl} {ds : List Decl}

abbrev Param (d : Decl) (ds : List Decl) := Term (width (d::ds))

def task (d : Decl) (ds : List Decl) (k : Kind) (a : Param d ds) : Task d ds :=
  .constant k a ((top d ds).ty a)

-- The partial constructor in Local.parent is for types and mentions
-- original children. Computationally fold must use the result slot.
def fill (k : Kind) (g : Local) (f : Term g.n) :
    (bs : List Field) → Term (bs.foldl (extend k) g).n
  | [] => f
  | b::bs => by
    cases k <;> cases b
    · exact fill .inspect _ (.app (wk f) (.var (0 : Fin (g.n+1)))) bs
    · exact fill .inspect _ (.app (wk f) (.var (0 : Fin (g.n+1)))) bs
    · exact fill .fold _ (.app (wk f) (.var (0 : Fin (g.n+1)))) bs
    · exact fill .fold _ (.app (wk (wk f)) (.var (0 : Fin (g.n+2)))) bs

def source (t : Task d ds) : Source t :=
  fun j => fill t.kind (initial t j) (initial t j).parent (row d j)

def gap : Kind → Field → Nat
  | .fold,.child => 2
  | _,_ => 1

def size (k : Kind) : List Field → Nat
  | [] => 0
  | b::bs => size k bs + gap k b

def slots (k : Kind) : List Field → List Code
  | [] => []
  | _::bs => .slot (size k bs) :: slots k bs

def expected (k : Kind) (j : Tag d) :=
  (slots k (row d j)).foldl Code.app
    (.app (.slot (size k (row d j) + j.val)) .absent)

-- Even when adjacent values coincide the addresses are strictly decreasing.
theorem ordered (k : Kind) (bs : List Field) :
    (slots k bs).Pairwise (fun a b => headSlot b < headSlot a) ∧
    ∀ c ∈ slots k bs, headSlot c < size k bs := by
  induction bs with
  | nil => simp [slots]
  | cons b bs ih =>
    have h : 0 < gap k b := by cases k <;> cases b <;> decide
    rw [slots,List.pairwise_cons]
    refine ⟨⟨ih.2,ih.1⟩,?_⟩
    intro c hc
    rw [size]
    rcases List.mem_cons.mp hc with rfl|mem
    · simp [headSlot,h]
    · have := ih.2 c mem; omega

private theorem saved {g out : List Value} {bs : List Field} {xs : List Value} {k}
    (len : xs.length = bs.length)
    (arr : Arrange k Eq (bs.zip xs) g out)
    (on : ∀ b x, (b,x) ∈ bs.zip xs → live x = true) :
    Arguments out (slots k bs) xs ∧ ∀ i, out[size k bs + i]? = g[i]? := by
  induction bs generalizing xs g with
  | nil =>
    simp at len
    subst xs
    cases arr
    exact ⟨.nil,by simp [size]⟩
  | cons b bs ih =>
    cases xs with
    | nil => simp at len
    | cons x xs =>
      have lv := on b x (by simp)
      have next := fun {g' : List Value} (h : Arrange k Eq (bs.zip xs) g' out) =>
        ih (Nat.succ.inj len) h (fun _ _ mem => on _ _ (.tail _ mem))
      rw [slots,size]
      rw [List.zip_cons_cons] at arr
      cases arr with
      | pass legal tail =>
        have step : gap k b = 1 := by cases k <;> cases b <;> first | rfl | simp at legal
        obtain ⟨args,idx⟩ := next tail
        refine ⟨.cons (.slot (idx 0) lv) lv args,fun i => ?_⟩
        rw [step,Nat.add_assoc,idx,Nat.add_comm 1]; rfl
      | child hk eq tail =>
        cases eq
        subst k
        obtain ⟨args,idx⟩ := next tail
        refine ⟨.cons (.slot (idx 0) lv) lv args,fun i => ?_⟩
        rw [gap,Nat.add_assoc,idx,Nat.add_comm 2]; rfl

def Matches {t : Task d ds} (tab : Table t) :=
  ∀ j, (tab j).code = expected t.kind j

instance {t : Task d ds} (tab : Table t) : Decidable (Matches tab) := by
  unfold Matches; infer_instance

-- This VM-level generator is total, without a checker-success premise.
theorem computes (k : Kind) (j : Tag d) (xs out : List Value) {P}
    (built : Built d P (node d j xs))
    (arr : Arrange k Eq ((row d j).zip xs) (frame (d::ds)) out) :
    Runs out (expected k j) (node d j xs) := by
  have facts : xs.length = (row d j).length ∧
      ∀ b x, (b,x) ∈ (row d j).zip xs → live x = true := by
    generalize eq : node d j xs = v at built
    cases built with
    | make i ys len pay kids =>
      obtain ⟨rfl,rfl⟩ := injective eq
      refine ⟨len,?_⟩
      intro b x h
      cases b with
      | param => exact (pay x h).2
      | child => exact (kids x h).liveValue
  obtain ⟨args,idx⟩ := saved facts.1 arr facts.2
  refine construct (j := j) (f := .slot (size k (row d j) + j.val))
    ?_ args facts.1
  have found := installed d ds j
  cases found with
  | slot eq l => exact .slot ((idx j.val).trans eq) l

-- The type checker is allowed to fail. Every matched table gets a
-- proof for all interpretations of the parameter, with no branch axioms.
theorem localProof {t : Task d ds} {tab : Table t} (ok : Matches tab)
    (P : Value → Prop) : LocalLaw tab P Eq := by
  intro j xs out built arr
  rw [ok]
  exact ⟨_,computes _ j xs out built arr,rfl⟩

structure Generated (t : Task d ds) where
  table : Table t
  matchesCode : Matches table

def generate (fuel : Nat) (d : Decl) (ds : List Decl) (k : Kind) (a : Param d ds) :
    E (Generated (task d ds k a)) := do
  let t := task d ds k a
  let tab ← prepare fuel t (source t)
  if h : Matches tab then return ⟨tab,h⟩
  throw "emitted branches do not implement the declared reconstruction"

def Generated.cert {t : Task d ds} (b : Generated t) (P : Value → Prop) : Certified t P Eq :=
  ⟨b.table,localProof b.matchesCode P⟩

theorem roundtrip {t : Task d ds} {P} (b : Generated t) (p : Producer t P) :
    Eventually (pipeline p b.table) p.value := by
  obtain ⟨_,rfl,h⟩ := handoff p (b.cert P)
  exact h

end GeneratedRows
