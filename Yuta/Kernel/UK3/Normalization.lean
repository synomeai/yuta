import Yuta.Kernel.UK3.ComputeEnds
import Yuta.Kernel.UK3.Registered
import Yuta.Kernel.UK3.Canonical

-- Strong normalization of every checked term, and consistency.
namespace UK3
open UK2 Expr

-- Every type in the context is itself typed over the older entries.
inductive Formed (d : Env) : Ctx → Prop where
  | nil : Formed d []
  | cons : Formed d g → Judges d g b.ty (.univ l) → Formed d (b::g)

theorem runIdentity (t : Expr) : run (fun i => .var i) t = t := by
  have h := congrFun (runShift 0) t
  simpa [lift_zero] using h

section
variable {d : Env} {M : Model} (good : M.Good) (sig : Signature d) (noGlobals : d.globals = [])
  (ad : Adequate d M) (scopes : RowScopes d)
include good sig noGlobals ad scopes

theorem Formed.valid {g} (h : Formed d g) : ∀ k, Valid M (fun i => .var (i+k)) g := by
  induction h with
  | nil => intro _ i _ e; simp at e
  | @cons g _ b _ j ih =>
    intro k
    have v := ih (k+1)
    obtain ⟨_,p,m⟩ := fundamental good sig noGlobals ad scopes j _ v
    rw [runUniv] at p
    cases p.ofUniv.1
    obtain ⟨_,P,q,_⟩ := m.means
    have e := v.snoc (b := b.mode) q ((q.candidate good).var k)
    have eq : snoc (fun i => .var (i+(k+1))) (.var k) = fun i => .var (i+k) := by
      funext i
      cases i with
      | zero => simp [snoc]
      | succ i => simp only [snoc]; congr 1; omega
    rw [eq] at e
    exact e

theorem strongOver {g t a} (w : Formed d g) (j : Judges d g t a) : SN t := by
  obtain ⟨P,p,m⟩ := fundamental good sig noGlobals ad scopes j _ (w.valid good sig noGlobals ad scopes 0)
  have h := (p.candidate good).strong m
  rwa [show (fun i => Expr.var (i+0)) = fun i => .var i from rfl,runIdentity] at h
end

-- Any term typed over an audited environment, once definitions are expanded.
theorem strongNormalization {d : Env} {g t a} (ok : d.audit true = .ok ())
    (w : Formed {d with globals := []} g) (j : Judges {d with globals := []} g t a) : SN t := by
  have sc : Env.scoped {d with globals := []} = true := by
    simpa only [Env.scoped,List.all_nil,Bool.true_and] using (Bool.and_eq_true _ _ |>.mp (Env.auditScoped ok)).2
  exact strongOver (modelGood _) (signature sc) rfl (auditAdequate ok) (rowScopes sc) w j

theorem Formed.expand {d : Env} {g} (ok : d.audit true = .ok ()) (w : Formed d g) :
    Formed {d with globals := []} (g.map (Delta.onBinding (definitions d))) := by
  induction w with
  | nil => exact .nil
  | cons _ j ih =>
    have h := Delta.auditedExpansion ok j
    simp only [expanded,UK2.expand] at h
    exact .cons ih h

private theorem formLoop {d : Env} {fn : Binder → Ctx → E (ForInStep Ctx)}
    (step : ∀ b g r, fn b g = .ok r → (∃ l, Judges d g b.ty (.univ l)) ∧ r = .yield (b::g))
    {bs g out : Ctx} (old : Formed d g) (ok : forIn bs g fn = .ok out) :
    Formed d (bs.reverse ++ g) := by
  induction bs generalizing g with
  | nil => exact old
  | cons b bs ih =>
    rw [List.forIn_cons,bindOK] at ok
    obtain ⟨r,x,tail⟩ := ok
    obtain ⟨⟨_,p⟩,rfl⟩ := step b g r x
    simpa using ih (.cons old p) tail

theorem checkedForm {q : Request} {d t} (h : q.check d t = .ok ()) :
    d.audit true = .ok () ∧ Formed d q.ctx := by
  have form := (accepted h).1
  unfold Request.form at form
  simp only [bindOK] at form
  obtain ⟨_,ok,_,loop,_⟩ := form
  refine ⟨ok,?_⟩
  have := formLoop (d := d) (bs := q.ctx.reverse) ?_ .nil loop
  · simpa using this
  · intro b g r z
    simp only [bindOK,pureOK,discardOK] at z
    obtain ⟨_,i,_,⟨_,s⟩,_,_,rfl⟩ := z
    exact ⟨⟨_,.conv (sound d _ i) (level s)⟩,rfl⟩

-- Expanding definitions never removes a reduction step.
theorem Red.expand {ds : Delta.Table} (cl : Delta.Closed ds) {t u} (h : Red t u) :
    Red (UK2.expand ds t) (UK2.expand ds u) := by
  induction h with
  | beta => rw [Delta.expandSub cl]; simp only [UK2.expand]; exact .beta
  | pair => rw [Delta.expandSub cl]; simp only [UK2.expand]; exact .pair
  | iota a b c =>
    rw [Delta.expandApps,Delta.expandInputs]
    simp only [UK2.expand]
    exact .iota (by simp [a]) b (by simpa using c)
  | fam _ ih => simp only [UK2.expand,List.map_append,List.map_cons]; exact .fam ih
  | intro _ ih => simp only [UK2.expand,List.map_append,List.map_cons]; exact .intro ih
  | elimB _ ih => simp only [UK2.expand,List.map_append,List.map_cons]; exact .elimB ih
  | _ => simp only [UK2.expand]; constructor; assumption

-- Every accepted term, open or closed, before and after expansion.
theorem checkedStrong {q : Request} {d t} (h : q.check d t = .ok ()) :
    SN t ∧ SN (expanded d t) := by
  obtain ⟨ok,w⟩ := checkedForm h
  have s := strongNormalization ok (w.expand ok) (Delta.checkedExpansion h)
  exact ⟨s.reflect _ (Red.expand (Delta.checkedClosed h)),s⟩

theorem checkedHalts {q : Request} {d t} (h : q.check d t = .ok ()) :
    ∃ b u, normal u = true ∧ ∀ n ≥ b, computeAt n (expanded d t) = .ok u := by
  obtain ⟨b,u,p⟩ := Compute.ends (checkedStrong h).2
  exact ⟨b,u,checkedNormal h (p b (Nat.le_refl _)),p⟩

-- The checker compares types with `computeAt`. It answers on every accepted
-- term, open or closed, once its bound is large enough.
theorem checkedComputes {q : Request} {d t} (h : q.check d t = .ok ()) :
    ∃ b u, Star t u ∧ Compute.settled u = true ∧ ∀ n ≥ b, computeAt n t = .ok u := by
  obtain ⟨b,u,p⟩ := Compute.ends (checkedStrong h).1
  obtain ⟨s,n⟩ := Compute.correct (p b (Nat.le_refl _))
  exact ⟨b,u,s,n,p⟩

-- Every closed accepted term computes to a value of the shape of its type.
theorem canonicity {q : Request} {d t} (closed : q.ctx = []) (h : q.check d t = .ok ()) :
    ∃ b u, Canonical.Value {d with globals := []} (expanded d q.expected) u ∧
      ∀ n ≥ b, computeAt n (expanded d t) = .ok u := by
  obtain ⟨b,u,_,p⟩ := checkedHalts h
  exact ⟨b,u,Canonical.checkedValue closed h (p b (Nat.le_refl _)),p⟩

-- No closed term is accepted at a family without constructors.
theorem consistency {d : Env} {key ix t} {f : Family} (found : family d key = .ok f)
    (empty : f.rows = []) : Request.check ⟨[],.fam key ix⟩ d t ≠ .ok () := by
  intro h
  obtain ⟨b,_,_,p⟩ := checkedHalts h
  exact Canonical.emptyDiverges found empty h b (p b (Nat.le_refl _))

#print axioms strongNormalization
#print axioms checkedStrong
#print axioms checkedHalts
#print axioms checkedComputes
#print axioms canonicity
#print axioms consistency
end UK3
