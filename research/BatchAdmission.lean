import research.AdmissionPreservation

namespace Yuta.Decision.Total
open Yuta.Term Yuta.Metatheory
variable {d : Env} {g : Ctx} {as ts : List Expr} {u : Uses}

-- The left side contains no checker and no simultaneous derivation.
theorem reconstruct {q : Request} {t : Expr} :
    (Built d ∧ ∃ u, Factor d q.ctx q.expected t u ∧ InBudget (resources d q.ctx) u) ↔
    (Built d ∧ ValidEnv d ∧ Foundation d ∧ Ready d ∧ Schema d ∧
     Admits d q t ∧ ∃ u, Joint d q.ctx q.ctx true t q.expected u ∧
       Account d q.ctx t q.expected u ∧ SN t ∧ SN (expanded d t)) := by
  constructor
  · rintro ⟨v,u,p,b⟩
    obtain ⟨_,_,_,_,j⟩ := factor_joint.mp p
    have ok := (accepts_iff d q t).mpr ⟨v,u,p,b⟩
    obtain ⟨sn,expandedSN,_⟩ := sound ok
    have ready := v.foundation.ready
    exact ⟨v,v.valid,v.foundation,ready,ready.schema,
      ((accepts_admits ..).mp ok).2,u,j,initial j b,sn,expandedSN⟩
  · rintro ⟨v,_,_,_,_,h,_⟩
    exact ⟨v,h.2⟩

theorem uniqueBill {t} (v : Built d) {g a u w}
    (x : Factor d g a t u) (y : Factor d g a t w) : u = w :=
  (uniqueOutputs v (factor_joint.mp x).2.2.2.2 (factor_joint.mp y).2.2.2.2).2

-- Lockstep lists force exactly one submission per position. The empty
-- derivation is the internal unit of concatenation, not a public request.
inductive Factors (d : Env) (g : Ctx) : List Expr → List Expr → Uses → Prop where
  | nil : Factors d g [] [] Yuta.Metatheory.zero
  | cons : Factor d g a t v → Factors d g xs ys w →
      Factors d g (a::xs) (t::ys) (plus v w)

def BatchOK (d : Env) (g : Ctx) (as ts : List Expr) :=
  Built d ∧ as ≠ [] ∧ ∃ u, Factors d g as ts u ∧ InBudget (resources d g) u

theorem Factors.length (p : Factors d g as ts u) : as.length = ts.length := by
  induction p with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih

theorem factors_cons {a t} :
    Factors d g (a::as) (t::ts) u ↔
    ∃ v, Factor d g a t v ∧ ∃ w, Factors d g as ts w ∧ plus v w = u := by
  constructor
  · intro p; cases p with | cons x xs => exact ⟨_,x,_,xs,rfl⟩
  · rintro ⟨_,x,_,xs,rfl⟩; exact .cons x xs

private def collectR (g : Ctx) (one : ∀ a t, Real (Factor d g a t)) (as ts : List Expr) :
    Real (Factors d g as ts) := by
  cases as with
  | nil =>
    cases ts with
    | nil =>
      refine ⟨some Yuta.Metatheory.zero,fun u => ?_⟩
      simp only [Option.map, id, Option.some.injEq]
      exact ⟨fun e => e ▸ Factors.nil,fun p => by cases p; rfl⟩
    | cons => exact Real.impossible fun _ p => by cases p
  | cons a xs =>
    cases ts with
    | nil => exact Real.impossible fun _ p => by cases p
    | cons t ys =>
      let r := Real.seq (one a t) fun x =>
        Real.seq (collectR g one xs ys) fun y => Real.done (plus x y)
      exact ⟨r.run,fun u => (r.iff_run u).trans factors_cons.symm⟩
termination_by as.length

def factorsR (v : Ready d) (g : Ctx) :=
  collectR g (factorR v g)

def decideOutputs (v : Ready d) (g : Ctx) (as ts : List Expr) :
    Decidable (as ≠ [] ∧ ∃ u, Factors d g as ts u ∧ InBudget (resources d g) u) :=
  both (by cases as <;> simp <;> infer_instance) fun _ =>
    Real.satisfies (factorsR v g as ts) (budgetR (resources d g))

def checkBatch (d : Env) (g : Ctx) (as ts : List Expr) :=
  @decide _ (both (build d) fun h => decideOutputs h.foundation.ready g as ts)

theorem checkBatch_iff : checkBatch d g as ts = true ↔ BatchOK d g as ts :=
  @decide_eq_true_iff _ (both (build d) fun h => decideOutputs h.foundation.ready g as ts)

def checkBatchIn (p : Checked) (g : Ctx) (as ts : List Expr) :=
  @decide _ (decideOutputs p.property.foundation.ready g as ts)

theorem checkBatchIn_eq (p : Checked) :
    checkBatchIn p g as ts = checkBatch p.val g as ts := by
  apply Bool.eq_iff_iff.mpr
  rw [checkBatch_iff,BatchOK,and_iff_right p.property]
  exact @decide_eq_true_iff _ (decideOutputs p.property.foundation.ready g as ts)

theorem singleton_eq (d : Env) (g : Ctx) (a t : Expr) :
    checkBatch d g [a] [t] = accepts d ⟨g,a⟩ t := by
  apply Bool.eq_iff_iff.mpr
  rw [checkBatch_iff,BatchOK,accepts_iff,RequestOK]
  constructor
  · rintro ⟨v,_,_,p,b⟩
    cases p with
    | cons x xs => cases xs; rw [plusZero] at b; exact ⟨v,_,x,b⟩
  · rintro ⟨v,_,x,b⟩
    exact ⟨v,by simp,_,.cons x .nil,by rw [plusZero]; exact b⟩

theorem Factors.unique (v : Built d) {w} (p : Factors d g as ts u)
    (q : Factors d g as ts w) : u = w :=
  (factorsR v.foundation.ready g as ts).one p q

theorem Factors.append {bs rs w} (p : Factors d g as ts u) (q : Factors d g bs rs w) :
    Factors d g (as ++ bs) (ts ++ rs) (plus u w) := by
  induction p with
  | nil => rw [zeroPlus]; exact q
  | cons x _ ih => rw [plusAssoc]; exact .cons x ih

-- Recover the two demands at any aligned cut. Neither side has to close
-- the entire context by itself.
theorem factors_append {bs rs : List Expr} (eq : as.length = ts.length) :
    Factors d g (as ++ bs) (ts ++ rs) u ↔
      ∃ x y, Factors d g as ts x ∧ Factors d g bs rs y ∧ plus x y = u := by
  constructor
  · induction as generalizing ts u with
    | nil =>
      cases ts with
      | nil => exact fun f => ⟨_,_,.nil,f,zeroPlus _⟩
      | cons => simp at eq
    | cons a xs ih =>
      cases ts with
      | nil => simp at eq
      | cons t ys =>
        intro p
        cases p with
        | cons z rest =>
          obtain ⟨x,y,l,r,e⟩ := ih (Nat.succ.inj eq) rest
          exact ⟨_,_,.cons z l,r,by rw [plusAssoc,e]⟩
  · rintro ⟨_,_,l,r,rfl⟩; exact l.append r

theorem append_iff {bs rs w} (v : Built d) (p : Factors d g as ts u)
    (q : Factors d g bs rs w) (ne : as ++ bs ≠ []) :
    checkBatch d g (as ++ bs) (ts ++ rs) = true ↔ InBudget (resources d g) (plus u w) := by
  rw [checkBatch_iff]
  constructor
  · rintro ⟨_,_,_,f,b⟩; rw [(p.append q).unique v f]; exact b
  · exact fun b => ⟨v,ne,_,p.append q,b⟩


-- Labels are fixed by the receiver. Identical terms at different labels
-- remain legal if the combined budget permits them.
abbrev Slots := List (String × Expr)
def NamedBatchOK (d : Env) (g : Ctx) (goals answers : Slots) :=
  (goals.map Prod.fst).Nodup ∧ goals.map Prod.fst = answers.map Prod.fst ∧
  BatchOK d g (goals.map Prod.snd) (answers.map Prod.snd)

def checkNamed (d : Env) (g : Ctx) (goals answers : Slots) : Bool :=
  decide (goals.map Prod.fst).Nodup && decide (goals.map Prod.fst = answers.map Prod.fst) &&
    checkBatch d g (goals.map Prod.snd) (answers.map Prod.snd)

theorem checkNamed_iff {xs ys} : checkNamed d g xs ys = true ↔ NamedBatchOK d g xs ys := by
  simp only [checkNamed,NamedBatchOK,Bool.and_eq_true,decide_eq_true_eq,checkBatch_iff,and_assoc]

inductive OutputSteps : List Expr → List Expr → Prop where
  | nil : OutputSteps [] []
  | keep : OutputSteps xs ys → OutputSteps (t::xs) (t::ys)
  | step : Star t r → OutputSteps xs ys → OutputSteps (t::xs) (r::ys)

theorem Factors.reduce {rs extra} (v : Built d) (p : Factors d g as ts u)
    (s : OutputSteps ts rs) (b : InBudget (resources d g) (plus u extra)) :
    ∃ w, Factors d g as rs w ∧ Within w u := by
  induction p generalizing rs extra with
  | nil => cases s; exact ⟨_,.nil,Usage.self _⟩
  | @cons a t x xs ys y head _ ih =>
    have rest : InBudget (resources d g) (plus y (plus x extra)) := by
      rw [← plusAssoc,plusComm y x]; exact b
    cases s with
    | keep more =>
      obtain ⟨_,q,k⟩ := ih more rest
      exact ⟨_,.cons head q,Usage.add (Usage.self _) k⟩
    | step red more =>
      obtain ⟨f,ty,frame,goal,j⟩ := factor_joint.mp head
      rw [plusAssoc] at b
      obtain ⟨_,z,h,_⟩ := contextualReduction v f j b red
      obtain ⟨_,q,k⟩ := ih more rest
      exact ⟨_,.cons (factor_joint.mpr ⟨f,ty,frame,goal,z⟩) q,
        Usage.add (within_iff_clients.mpr h) k⟩

theorem batch_readmission {rs} (ok : checkBatch d g as ts = true) (s : OutputSteps ts rs) :
    checkBatch d g as rs = true := by
  obtain ⟨v,ne,u,p,b⟩ := checkBatch_iff.mp ok
  obtain ⟨_,q,k⟩ := p.reduce (extra := Yuta.Metatheory.zero) v s (by rw [plusZero]; exact b)
  exact checkBatch_iff.mpr ⟨v,ne,_,q,k.budget b⟩

-- After local checking, equality of bills does suffice for all fixed
-- A10 siblings. The only shared decision is the final budget.
theorem afterFactor {d : Env} {g : Ctx} {a x y u as ts w}
    (v : Built d) (sx : Factor d g a x u) (sy : Factor d g a y u)
    (siblings : Factors d g as ts w) :
    checkBatch d g (a::as) (x::ts) = checkBatch d g (a::as) (y::ts) := by
  have left : Factors d g [a] [x] u := by simpa using Factors.cons sx .nil
  have right : Factors d g [a] [y] u := by simpa using Factors.cons sy .nil
  apply Bool.eq_iff_iff.mpr
  exact (append_iff v left siblings (by simp)).trans (append_iff v right siblings (by simp)).symm

#print axioms reconstruct
#print axioms uniqueBill
#print axioms afterFactor
#print axioms factor_joint
#print axioms factors_append
#print axioms checkBatch_iff
#print axioms checkBatchIn_eq
#print axioms singleton_eq
#print axioms append_iff
#print axioms checkNamed_iff
#print axioms batch_readmission
end Yuta.Decision.Total
