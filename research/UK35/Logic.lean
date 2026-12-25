import research.UK35.Batch
import research.UK3.TotalPrograms

namespace UK35.Logic
open UK2 UK3 UK3.Termination

-- A unary logical relation for normal forms. The predicate
-- can inspect the normal argument, e.g. to choose a dependent result family.
structure Eval (t v : Expr) : Prop where
  stable : normal v = true
  reached : Star t v

def Realizes (P : Expr → Prop) (t : Expr) := ∃ v, Eval t v ∧ P v

variable {t u v f x a b : Expr} {P : Expr → Prop} {Q : Expr → Expr → Prop}

theorem Eval.total (e : Eval t v) : Total t := ⟨v,e.stable,e.reached⟩

theorem Eval.value (n : normal v = true) : Eval v v := ⟨n,.refl⟩

theorem Eval.head (s : step t = some u) (e : Eval u v) : Eval t v :=
  ⟨e.stable,.cons (headPar s) e.reached⟩

def Body (P : Expr → Prop) (Q : Expr → Expr → Prop) (b : Expr) :=
  ∀ {x v}, Eval x v → P v → Realizes (Q v) (UK2.subst [x] b)

structure Function (P : Expr → Prop) (Q : Expr → Expr → Prop) (f : Expr) : Prop where
  direct : ∀ {k m a b}, f = .lam k m a b → Body P Q b
  computed : ∃ k m a b, Eval f (.lam k m a b) ∧ Body P Q b

theorem Function.lam {k m} (n : normal (.lam k m a b) = true) (r : Body P Q b) :
    Function P Q (.lam k m a b) :=
  ⟨by intro _ _ _ _ e; cases e; exact r,_,_,_,_,.value n,r⟩

theorem Function.delay (s : step t = some f) (r : Function P Q f) : Function P Q t := by
  obtain ⟨k,m,a,b,e,h⟩ := r.computed
  refine ⟨?_,k,m,a,b,.head s e,h⟩
  intro _ _ _ _ eq
  subst t
  contradiction

theorem Function.apply (fn : Function P Q f) (e : Eval x v) (p : P v) :
    Realizes (Q v) (.app f x) := by
  by_cases exposed : ∃ k m a b, f = .lam k m a b
  · obtain ⟨k,m,a,b,h⟩ := exposed
    obtain ⟨w,r,q⟩ := fn.direct h e p
    subst f
    exact ⟨w,.head rfl r,q⟩
  obtain ⟨k,m,a,b,h,g⟩ := fn.computed
  obtain ⟨w,r,q⟩ := g (.value e.stable) p
  exact ⟨w,⟨r.stable,(Compute.starApp h.reached e.reached).trans
    (.cons (.beta (.same _) (.same _)) r.reached)⟩,q⟩

theorem identity {k m} (n : normal a = true) (P : Expr → Prop) :
    Function P (fun y z => z = y) (.lam k m a (.var 0)) := by
  apply Function.lam (by simp [normal,n])
  intro x v e _
  rw [← runPlug,runVar]
  exact ⟨v,e,rfl⟩

variable {key : String} {p : Routes} {bs : List Expr} {m : Expr}

-- Lift recursiveTotal from a literal constructor tree to computed subjects.
theorem computedFold (motive : Total m) (methods : AllTotal bs)
    (accept : ∀ cs, Compute.Stars bs cs → (cs.map normal).all id = true → Arms p cs ∧
      Realizes (Tree key p cs) t) : Total (.elim key p m bs t) := by
  obtain ⟨m',_,mi⟩ := motive
  obtain ⟨cs,n,cj⟩ := methods.uniform
  obtain ⟨arms,x,e,tree⟩ := accept cs cj n
  obtain ⟨w,f,r⟩ := (recursiveTotal m' arms tree).2
  exact ⟨w,f,(Compute.starElim mi cj e.reached).trans r⟩

private theorem unchanged {bs cs : List Expr}
    (h : ∀ b ∈ bs, normal b = true) (e : Compute.Stars bs cs) : cs = bs := by
  induction e with
  | nil => rfl
  | cons p _ ih =>
    rw [← p.stable (h _ (by simp)),ih (fun t ht => h t (by simp [ht]))]

theorem applyFold {key p bs m f x v P Q}
    (fn : Function P Q f) (arg : Eval x v) (input : P v)
    (layout : ∀ u, Q v u → Tree key p bs u) (motive : Total m)
    (values : ∀ b ∈ bs, normal b = true) (arms : Arms p bs) :
    Total (.elim key p m bs (.app f x)) := by
  apply computedFold motive (fun b mem => Total.ofNormal (values b mem))
  intro cs h _
  rw [unchanged values h]
  obtain ⟨u,e,q⟩ := fn.apply arg input
  exact ⟨arms,u,e,layout u q⟩

-- Connect the semantic criterion to the same relative certificate used by
-- synthesis. Discharge the budget before using subject reduction.
theorem checkedTotal {d g a t} (c : Checked d g ⟨a,t⟩)
    (fit : InBudget (resources d g) c.demand) (h : Total t) :
    ∃ u n, normal u = true ∧ Judges d g u a ∧ ∀ k ≥ n, computeAt k t = .ok u := by
  obtain ⟨u,n,r,e⟩ := h.computes (c.solo.mpr fit)
  exact ⟨u,n,r,checkedNorm (c.solo.mpr fit) (e n (Nat.le_refl _)),e⟩

-- A higher-order producer (id id) is itself an application. Neither this
-- function position nor the enclosing elimination is covered by direct.
def twice (a : Expr) : Expr := .app (.lam .once lin (.pi .once lin a a) (.var 0))
  (.lam .once lin a (.var 0))

theorem twiceFold {key p bs m a x v} (arg : Eval x v) (tree : Tree key p bs v)
    (na : normal a = true) (motive : Total m) (values : ∀ b ∈ bs, normal b = true)
    (arms : Arms p bs) : Total (.elim key p m bs (.app (twice a) x)) := by
  have e : step (twice a) = some (.lam .once lin a (.var 0)) := by
    rw [twice,step,← runPlug,runVar]; rfl
  exact applyFold (Function.delay e (identity na (Tree key p bs))) arg tree
    (fun u eq => eq.symm ▸ tree) motive values arms

#print axioms Function.apply
#print axioms computedFold
#print axioms checkedTotal
#print axioms twiceFold
end UK35.Logic

namespace UK35.Synthesis
open UK2 UK3

-- Implementation and proof obligations both follow this path. This is the
-- standalone boundary. Open parts can be sent directly to Segment instead.
structure Selected (d : Env) (q : Request) where
  term : Expr
  cert : Checked d q.ctx ⟨q.expected,term⟩
  fit : InBudget (resources d q.ctx) cert.demand

variable {d : Env} {q : Request}

def Selected.solution (s : Selected d q) : Solution d q :=
  ⟨s.term,s.cert.solo.mpr s.fit⟩

theorem Selected.sound (s : Selected d q) :
    d.audit true = .ok () ∧ Judges d q.ctx s.term q.expected ∧
    Spends d q.ctx s.term s.cert.demand ∧ InBudget (resources d q.ctx) s.cert.demand :=
  ⟨s.cert.sound.1,s.cert.sound.2.1,s.cert.sound.2.2,s.fit⟩

inductive Failure where
  | invalidRequest (message : String)
  | unknown (message : String)
  | invalidCandidate (message : String)
  | overOrUnderUse
  | searchMiss (depth budget : Nat)
  deriving BEq, Repr

def reason (malformed : Bool) (msg : String) : Failure :=
  match classify (α := Unit) (.error msg) with
  | .unknown _ => .unknown msg
  | _ => if malformed then .invalidRequest msg else .invalidCandidate msg

def validate (d : Env) (q : Request) (t : Expr) : Except Failure (Selected d q) :=
  match q.form d with
  | .error msg => .error (reason true msg)
  | .ok _ =>
    match UK35.inspect d q.ctx ⟨q.expected,t⟩ with
    | .error msg => .error (reason false msg)
    | .ok x =>
      if ok : ∀ i : Fin (resources d q.ctx).length,
          YutaUsage.Fits ((resources d q.ctx).get i).mode (x.demand i.val) then
        .ok ⟨t,x,ok⟩
      else .error .overOrUnderUse

theorem validateExact {t : Expr} :
    (∃ s, validate d q t = .ok s ∧ s.term = t) ↔ q.check d t = .ok () := by
  constructor
  · rintro ⟨s,_,rfl⟩
    exact s.solution.property
  intro h
  have m : ∃ u, q.measure d t true = .ok u := by
    unfold Request.check Request.inspect at h
    rw [discardOK] at h
    obtain ⟨b,e⟩ := h
    unfold checkBatch batchAt at e
    simp only [List.isEmpty_cons,Bool.false_eq_true,ite_false,measureParts,bindOK] at e
    exact ⟨_,e.choose_spec.1.choose_spec.1⟩
  obtain ⟨u,m⟩ := m
  have f : q.form d = .ok () := by
    unfold Request.measure Request.measureAt at m
    rw [bindOK] at m
    exact m.choose_spec.1
  have witness : ∃ c, UK35.inspect d q.ctx ⟨q.expected,t⟩ = .ok c := by
    unfold UK35.inspect
    split
    · exact ⟨_,rfl⟩
    · rename_i msg e
      change q.measure d t true = .error msg at e
      rw [m] at e
      contradiction
  obtain ⟨c,e⟩ := witness
  unfold validate
  rw [f,e]
  simp only [dite_eq_left (show ∀ i : Fin (resources d q.ctx).length,
      YutaUsage.Fits ((resources d q.ctx).get i).mode (c.demand i.val) from c.solo.mp h)]
  exact ⟨_,rfl,rfl⟩

-- Bounded search is an untrusted supplier. None may hide a timeout or an
-- incomplete grammar, so we never turn a miss into a negative theorem.
def generate (d : Env) (q : Request) (depth budget : Nat) : Except Failure (Selected d q) :=
  match q.solve d depth [] budget with
  | .error e => .error (reason true e)
  | .ok none => .error (.searchMiss depth budget)
  | .ok (some s) => validate d q s.val

theorem generated {depth budget s} (h : q.solve d depth [] budget = .ok (some s)) :
    ∃ out, generate d q depth budget = .ok out ∧ out.term = s.val := by
  unfold generate
  rw [h]
  exact validateExact.mpr s.property

#print axioms Selected.sound
#print axioms validateExact
#print axioms generated
end UK35.Synthesis

namespace UK35.Logic.Tests
open UK2 UK3 UK3.Termination UK35.Synthesis

private def N := Expr.fam "Length" []
private def routes : Routes := [[],[true]]
private def methods := foldArms "Length"
private def exampleTerm (i : Nat) := Expr.elim "Length" routes
  (.lam .many .index N N) methods (.app (twice N) (iterate "Length" i))

theorem allLengths (i : Nat) : Total (exampleTerm i) := by
  have tree : Tree "Length" routes methods (iterate "Length" i) := by
    induction i with
    | zero => exact .node (arm := .intro "Length" 0 []) rfl rfl .nil
    | succ i ih =>
      exact .node (bits := [true]) (arm := .lam .once .index N (.lam .once lin N (.var 0)))
        rfl rfl (.recur ih .nil)
  have n : normal (iterate "Length" i) = true := by
    clear tree; induction i with
    | zero => simp [iterate,normal]
    | succ i ih => simp [iterate,normal,ih]
  have arms : Arms routes methods := by
    rintro (_|_|j) bits arm route found
    · simp [routes,methods,foldArms] at route found
      subst bits; subst arm
      exact .nullary (.intro (by simp [AllTotal]))
    · simp [routes,methods,foldArms] at route found
      subst bits; subst arm
      apply Accepts.forward
      intro x _
      simp only [UK2.subst,mapVars,List.map_nil]
      exact .fam (by simp [AllTotal])
    · simp [routes] at route
  exact twiceFold (.value n) tree (by simp [N,normal]) (.ofNormal (by simp [N,normal]))
    (by simp [methods,foldArms,normal]) arms

#guard !direct 64 (exampleTerm 3)
#guard !direct 64 (.app (twice N) (iterate "Length" 3))

def test : E Unit := do
  let d ← declare {} "Length" ⟨[],[⟨[],[]⟩,⟨[.child lin []],[]⟩]⟩
  let d ← equality d "Same" N
  let z := iterate "Length" 0
  let q : Request := ⟨[],N⟩
  let .ok selected := validate d q (exampleTerm 3) | throw "higher-order fold not accepted"
  same selected.term z
  let impl : Request := ⟨[],.pi .once lin N N⟩
  let law : Request := ⟨[],.pi .once .index N (.fam "Same" [.var 0,.var 0])⟩
  let .ok i := generate d impl 2 4096 | throw "implementation missing"
  let .ok p := generate d law 2 4096 | throw "proof missing"
  discard <| checkBatch d [] [⟨impl.expected,i.term⟩,⟨law.expected,p.term⟩]
  let .error (.invalidCandidate _) := validate d law i.term | throw "incorrect proof classification"
  let .error .overOrUnderUse := validate d ⟨[⟨lin,N⟩],N⟩ z | throw "linear omission"
  let .error (.invalidRequest _) := validate d ⟨[],.var 0⟩ z | throw "malformed goal"
  let .error (.searchMiss 2 0) := generate d law 2 0 | throw "search exhausted"
  let no : Request := ⟨[],.fam "Same" [iterate "Length" 1,z]⟩
  let .error (.searchMiss 2 4096) := generate d no 2 4096 | throw "false law found"

#eval test
#guard test.isOk
#guard reason false checkingExhausted == .unknown checkingExhausted
#guard reason true conversionExhausted == .unknown conversionExhausted
#print axioms allLengths
end UK35.Logic.Tests
