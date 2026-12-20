import research.Strategy
import research.ReuseBoundary

/-! Which distinctions can the present binder checks observe? -/
namespace Yuta.K2.Conv.Principles
open K1 Mixed Strategy
variable {n : Nat}

def bit : Q → Q | .none => 0 | _ => 1

-- A representative, not a replacement for exact runtime summaries.
def cut (d : D) : D :=
  pair (d.get 0) (bit (d.get 1)) (by
    have h := d.ordered 0 1 (by decide)
    generalize d.get 1 = r at *
    cases r <;> simp [bit,rank] at * <;> omega)

theorem first (d : D) : (cut d).get 0 = d.get 0 := rfl

theorem splitD (d : D) :
    d = 0 ∨ d = hi .erased ∨ d = 1 ∨ d = hi .ghostReuse ∨
    d = pair .many 1 (by decide) ∨ d = hi .reuse := by
  rw [← pairEta d]
  have aux (l r : Q) (h : rank r ≤ rank l) :
      pair l r h = 0 ∨ pair l r h = hi .erased ∨ pair l r h = 1 ∨
      pair l r h = hi .ghostReuse ∨ pair l r h = pair .many 1 (by decide) ∨
      pair l r h = hi .reuse := by
    cases l <;> cases r <;> solve
    | contradiction
    | left; exact (pairEta 0)
    | right; left; rfl
    | right; right; left; exact (pairEta 1)
    | right; right; right; left; rfl
    | right; right; right; right; left; rfl
    | right; right; right; right; right; rfl
  exact aux _ _ _

theorem five (d : D) :
    cut d ∈ [0, hi .erased, 1, hi .ghostReuse, pair .many 1 (by decide)] := by
  rcases splitD d with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [List.mem_cons,List.not_mem_nil,or_false] <;> solve
    | left; exact (pairEta 0)
    | right; left; rfl
    | right; right; left; exact (pairEta 1)
    | right; right; right; left; rfl
    | right; right; right; right; rfl

theorem plus (a b : D) : cut (cut a + cut b) = cut (a + b) := by
  apply Grade.ext
  intro i
  rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
  · rfl
  change bit (bit (a.get 1) + bit (b.get 1)) = bit (a.get 1 + b.get 1)
  cases a.get 1 <;> cases b.get 1 <;> rfl

theorem times (a b : D) : cut (a * cut b) = cut (a * b) := by
  apply Grade.ext
  intro i
  rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
  · rfl
  change bit (a.get 1 * bit (b.get 1)) = bit (a.get 1 * b.get 1)
  cases a.get 1 <;> cases b.get 1 <;> rfl

theorem fits (b : Mode) (d : D) : Within b (cut d) ↔ Within b d := by
  rcases splitD d with rfl|rfl|rfl|rfl|rfl|rfl <;> cases b <;> decide

def probes (d : D) :=
  (decide (Within .linear (d+1)), decide (Within .linear d),
   decide (Within .erased d), decide (Within .ghostReuse d))

theorem minimal (a b : D) :
    cut a = cut b ↔ ∀ x m, Within m (a+x) ↔ Within m (b+x) := by
  constructor
  · intro h x m
    rw [← fits m (a+x), ← fits m (b+x), ← plus, ← plus b x, h]
  · intro h
    have same : probes a = probes b := by
      have z (m) : Within m a ↔ Within m b := by
        simpa only [Rig.ac _ (0 : D),Rig.za] using h 0 m
      simp only [probes, h 1 .linear, z]
    have keep (d : D) : probes (cut d) = probes d := by
      have k : Within .linear (cut d+1) ↔ Within .linear (d+1) := by
        rw [← fits .linear (cut d+1), ← fits .linear (d+1), ← plus d 1]
        rw [show cut 1 = 1 from pairEta 1]
      simp only [probes,k,fits]
    rw [← keep a, ← keep b] at same
    generalize ha : cut a = u at *
    generalize hb : cut b = v at *
    have A := ha ▸ five a
    have B := hb ▸ five b
    simp only [List.mem_cons,List.not_mem_nil,or_false] at A B
    rcases A with rfl|rfl|rfl|rfl|rfl <;> rcases B with rfl|rfl|rfl|rfl|rfl <;>
      first | rfl | exact absurd same (by decide)

def trim (v : Demand n) : Demand n := cut ∘ v

def compact {n : Nat} (G : Env n) : Tree n → Option (Demand n × Plan n)
  | .missing => none
  | .ty => some (trim (fun _ => 0), .typeOnly)
  | .var i => some (trim (basis i), .var i)
  | .bind k b t =>
    match compact (extendEnv b G) t with
    | none => none
    | some (v,p) =>
      if Within b (v 0) ∧ (k = .many → Dup G (outer v)) then
        some (outer v,.bind (live b) p)
      else none
  | .app b f x =>
    match compact G f, compact G x with
    | some (u,p), some (v,q) => some (trim (combine b u v),applyPlan b p q)
    | _, _ => none

theorem combined (b : Mode) (u v : Demand n) :
    trim (combine b (trim u) (trim v)) = trim (combine b u v) := by
  funext i
  change cut (cut (u i) + hi b * cut (v i)) = cut (u i + hi b * v i)
  rw [← plus (u i) (hi b * v i), ← times (hi b) (v i)]
  have idem (d : D) : cut (cut d) = cut d := by
    simpa only [Rig.om] using times 1 d
  rw [← plus (cut (u i)) (hi b * cut (v i)), idem]

theorem compactAudit (G : Env n) (t : Tree n) :
    compact G t = (audit G t).map (fun z => (trim z.1,z.2)) := by
  induction t with
  | missing | ty | var => rfl
  | bind k b t ih =>
    rw [compact,audit,ih]
    cases audit (extendEnv b G) t with
    | none => rfl
    | some z =>
      obtain ⟨v,p⟩ := z
      simp only [Option.map_some,show trim v 0 = cut (v 0) from rfl, fits,
        show Dup G (outer (trim v)) = Dup G (outer v) from rfl]
      split <;> rfl
  | app b f x l r =>
    rw [compact,audit,l,r]
    cases audit G f <;> cases audit G x <;> simp [combined]

theorem budgets (G : Env n) (v : Demand n) : OK G (trim v) ↔ OK G v := by
  have point (w : Demand n) : OK G w ↔ ∀ i, Within (G i) (w i) :=
    ⟨fun h i c => ⟨h.1 i c,h.2 i c⟩,fun h => ⟨fun i c => (h i c).1,fun i c => (h i c).2⟩⟩
  simp only [point,trim,Function.comp_apply,fits]

def small (fuel : Nat) (g : Ctx n) (t : Term n) : Option (Term n × Plan n) := do
  guard (formed fuel g)
  let A ← infer fuel g t
  let (v,p) ← compact (modes g) (mark fuel g t)
  guard (OK (modes g) v)
  return (A,p)

theorem sameCheck (fuel : Nat) (g : Ctx n) (t : Term n) :
    small fuel g t = Conv.check fuel g t := by
  rw [← splitCheck]
  unfold small separate
  rw [compactAudit]
  cases audit (modes g) (mark fuel g t) with
  | none => rfl
  | some z =>
    obtain ⟨v,p⟩ := z
    simp [guard,budgets, Bind.bind, Option.bind]

theorem loss : ∃ a b : D, cut a = cut b ∧ runtime a ≠ runtime b :=
  ⟨pair .many 1 (by decide),hi .reuse,rfl,by decide⟩

open ReuseBoundary

theorem modeData (b : Mode) :
    lo b = (if (hi b).get 0 = 1 then hi b else 0) ∧
    live b = decide (runtime (hi b) ≠ 0) := by
  cases b <;> exact ⟨rfl,rfl⟩

theorem modeUnique (a b : Mode) (h : hi a = hi b) : a = b := by
  have e := congrArg (fun d : D => (d.get 0,d.get 1)) h
  cases a <;> cases b <;> first | rfl | contradiction

theorem permission (b : Mode) (A : Term n) :
    Allows b A ↔ ((hi b).get 0 = .many → Share A) := by
  cases b with
  | linear | erased => exact ⟨fun _ h => by contradiction,fun _ => ⟨_,.refl,rfl⟩⟩
  | reuse | ghostReuse => exact ⟨fun h _ => h,fun h => h rfl⟩

theorem functionShare (k : Calls) (b : Mode) (A : Term n) (B : Term (n+1)) :
    Share (.pi k b A B) ↔ k = .many := by
  cases k with
  | once => exact ⟨fun h => False.elim (onceDenied h),fun h => by contradiction⟩
  | many => exact ⟨fun _ => rfl, fun _ => ⟨_,.refl,rfl⟩⟩

end Yuta.K2.Conv.Principles
