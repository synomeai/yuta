import PaidRights
namespace Arena.SharedLifetime
open UK2 UK3 Yuta.Memory Yuta.Memory.Model Flow Live Pop
open scoped Classical
variable {sh : Nat → Prop} {a : History} {c : Config} {s : Store}
  {p : Program} {w : World} {i : Nat} {f : Nat → List Nat}

variable {ids : List Nat}
def ClosedIn (sh : Nat → Prop) (a : History) (ids : List Nat) : Prop :=
  ∀ j k fs, a[j]? = some (k,fs) → sh j → ∀ i ∈ ids, Value.ptr i ∈ vals fs → j ∈ ids

def Clear (xs : Stack) (ids : List Nat) :=
  ∀ i ∈ ids, Value.ptr i ∉ vals xs

def NoEdge (a : History) (xs : List Nat) (ids : List Nat) :=
  ∀ j ∈ xs, ∀ k fs, a[j]? = some (k,fs) → Clear fs ids

theorem boundary (law : Law sh c.history f) (ok : Valid c)
    (cov : Live.Sound c s) (closed : ClosedIn sh c.history ids) :
    Live.Sound c (ids.foldl Live.release s) ↔
      Clear c.stack ids ∧ NoEdge c.history (held f c.stack) ids := by
  rw [Uniqueness.region ids cov]
  constructor
  · intro off
    exact ⟨fun i mem m => off i mem (.root m),
      fun j h k fs e i mem m => off i mem
        (.field (Flow.visible law ok (List.prefix_refl _) h) e m)⟩
  · rintro ⟨roots,edges⟩ i mem read
    unfold Visible at read
    generalize eq : c.stack = xs at read
    induction read with
    | root h => rw [← eq] at h; exact roots _ mem h
    | @field j i xs fs k r e m ih =>
      subst xs
      by_cases sj : sh j
      · exact ih (closed j k fs e sj i mem m) rfl
      · have live : ∀ n, Visible c n → n < c.history.length := by
          intro n seen
          obtain ⟨_,_,hit,_⟩ := (Live.exactGuard cov).lookup _ seen
          exact (List.getElem?_eq_some_iff.mp hit).choose
        exact edges j (Flow.carried law r sj live) k fs e i mem m

theorem entry {sig : Param.Sig} {b : Book} {g : Ctx} {σ : Sub}
    {r : Rho} {u : Uses} {l : Yuta.Memory.ReadsAt} {rest : Stack}
    (stock : Stock sig b g σ r u l) (mask : Mask u l)
    (rec : Records (shareAt sig b.ty) p w c.history)
    (layout : c.stack = Lifetime.inputs l r ++ rest)
    (ok : Valid c) (cov : Live.Sound c s)
    (closed : ClosedIn (shareAt sig b.ty) c.history ids) :
    ∃ f, Law (shareAt sig b.ty) c.history f ∧
      (Live.Sound c (ids.foldl Live.release s) ↔
        Clear (Lifetime.inputs l r ++ rest) ids ∧
        NoEdge c.history (Conserve.due f u r ++ held f rest) ids) := by
  obtain ⟨f,law⟩ := Flow.derive ok.1 rec
  refine ⟨f,law,?_⟩
  have cost : held f (Lifetime.inputs l r) = Conserve.due f u r :=
    (Conserve.ofStock mask stock law.shared).1
  rw [boundary law ok cov closed,layout,Flow.heldAppend,cost]

theorem forever {d : Config} {bs : Blocks} (cov : Live.Sound c s)
    (free : Live.Sound c (ids.foldl Live.release s))
    (old : i < c.history.length) (mem : i ∈ ids) (tr : Trace bs c d) :
    ¬ Visible d i :=
  Uniqueness.lifetime cov old ((Uniqueness.region ids cov).mp free i mem) tr
#print axioms entry
#print axioms forever

theorem allShared (all : ∀ j, j < a.length → sh j → j ∈ ids) :
    ClosedIn sh a ids :=
  fun j _ _ e h _ _ _ => all j (List.getElem?_eq_some_iff.mp e).choose h

def roots : Stack := [⟨reuse,.ptr 1⟩]
def fs : Stack := [⟨linear,.ptr 0⟩]
def hist : History := [(.node "K" 0,[]),(.pair,fs)]
theorem hidden :
    Grant (fun _ => True) 1 (.pair linear .index fs) ∧
    SlotsOK (fun _ => True) roots ∧
    Clear roots [0] ∧ NoEdge hist (held (fun _ => []) roots) [0] ∧
    Flow.ReadsAt hist roots 0 ∧ ¬ClosedIn (fun _ => True) hist [0] := by
  refine ⟨fun _ _ _ _ _ => trivial,fun _ _ _ _ _ => trivial,?_,?_,?_,?_⟩
  · simp [Clear,roots,vals]
  · simp [NoEdge,held,roots,vals,part]
  · exact .field (i := 1) (fs := fs) (k := .pair) (.root (by simp [roots,vals]))
      rfl (by simp [fs,vals])
  · intro cl
    have e := cl 1 .pair fs rfl trivial 0 (by simp) (by simp [fs,vals])
    simp at e
#print axioms hidden

end Arena.SharedLifetime
