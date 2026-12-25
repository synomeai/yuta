import research.UK3.Machine
import research.UK3.Spine

namespace UK3.Dynamic
open UK2 UK25
open YutaRun (Code Value eval)
open Machine (Data read unspine unnumber name)

-- Dynamic first-order fragment. Direct applications and splits are emitted
-- as instructions, never contracted by the compiler.
structure Block where
  code : Code
  depth : Nat

def absent : Block := ⟨.absent,1⟩
def fork (x y : Block) : Block := ⟨.pair x.code y.code,max x.depth y.depth + 1⟩
def fields : List Block → Block
  | [] => absent
  | b::bs => fork b (fields bs)
def build (lab : Data) (bs : List Block) := fork ⟨lab.code,lab.depth⟩ (fields bs)
def call (live : Bool) (x t : Block) : Block :=
  ⟨.app (.lam live t.code) x.code,max 1 (max x.depth t.depth) + 1⟩
def unpack (x y t : Block) : Block :=
  ⟨.split (fork x y).code t.code,max (fork x y).depth t.depth + 1⟩
def arg (go : Expr → E Block) (live : Bool) (x : Expr) :=
  if live then go x else .ok absent

def unsupported := "outside dynamic fragment"

def gen (d : Env) : Nat → List Bool → Expr → E Block
  | 0,_,_ => throw "compilation budget"
  | _+1,g,.var i => if g[i]? = some true then .ok ⟨.slot i,1⟩ else throw "dead or missing slot"
  | n+1,g,.app (.lam _ b _ t) x => do
    return call b.live (← arg (gen d n g) b.live x) (← gen d n (b.live::g) t)
  | n+1,g,.split (.pack (.sigma b c _ _) x y) _ t => do
    return unpack (← arg (gen d n g) b.live x) (← arg (gen d n g) c.live y)
      (← gen d n (c.live::b.live::g) t)
  | n+1,g,.intro key tag xs => do
    let f ← family d key
    let some row := f.rows[tag]? | throw "tag"
    unless row.fields.length == xs.length do throw "arity"
    return build (.label key tag) (← (Observation.args key row.fields xs).mapM (gen d n g))
  | n+1,g,.pack (.sigma b c _ _) x y => do
    return build .nil (← (visible b x ++ visible c y).mapM (gen d n g))
  | _,_,_ => throw unsupported

def Rel (d : Env) (t : Expr) (v : Value) :=
  ∀ {n k w}, Observation.early d n k t = .ok w → read k v = some w

def Match (d : Env) (live : Bool) (x : Expr) (v : Value) :=
  if live then (∃ a b, v = .pair a b) ∧ Rel d x v else v = .absent

def Frame (d : Env) (g : List Bool) (s : Sub) (vs : List Value) :=
  ∀ i, g[i]? = some true → ∃ v, vs[i]? = some v ∧ Match d true (s i) v

def push (s : Sub) (x : Expr) : Sub
  | 0 => x
  | i+1 => s i

variable {d : Env} {g : List Bool} {s : Sub} {vs : List Value} {N : Nat}

theorem Frame.next (r : Frame d g s vs) {b x v} (m : Match d b x v) :
    Frame d (b::g) (push s x) (v::vs) := by
  intro i h
  cases i with
  | zero => simp at h; subst b; exact ⟨_,rfl,m⟩
  | succ i => exact r i h

theorem beta (s : Sub) (x t : Expr) :
    UK2.subst [x] (run (up s) t) = run (push s x) t := by
  rw [← runPlug,runRun]
  congr 1
  funext i
  cases i with
  | zero => rw [Function.comp_apply,up,runVar]; rfl
  | succ i =>
    rw [Function.comp_apply,up,runPlug]
    exact (cancel [x] 0 (s i)).trans (lift_zero _)

theorem two (s : Sub) (x y t : Expr) :
    UK2.subst [y,x] (run (up (up s)) t) = run (push (push s x) y) t := by
  rw [← runPlug,runRun]
  congr 1
  funext i
  cases i with
  | zero => rw [Function.comp_apply,up,runVar]; rfl
  | succ i =>
    cases i with
    | zero => simp [up,lift,mapVars,plug,push]
    | succ i =>
      rw [Function.comp_apply,up,up,lift_add,runPlug]
      exact (cancel [y,x] 0 (s i)).trans (lift_zero _)

theorem before {x y v} (h : step x = some y) (r : Rel d y v) : Rel d x v := by
  intro n k w e
  cases n <;> try contradiction
  cases k <;> try contradiction
  rw [Observation.early.eq_def] at e
  simp only [h] at e
  exact r e

def Safe (d : Env) (go : Expr → E Block) (s : Sub) (vs : List Value) :=
  ∀ {t b}, go t = .ok b → ∀ n ≥ b.depth, ∃ v,
    eval n vs b.code = .ok v ∧ Match d true (run s t) v

theorem argSafe {go : Expr → E Block} (ih : Safe d go s vs) {b x p}
    (h : arg go b x = .ok p) (le : p.depth ≤ N) :
    ∃ v, eval N vs p.code = .ok v ∧ Match d b (run s x) v := by
  cases b with
  | true => exact ih h _ le
  | false =>
    simp [arg] at h; subst p
    cases N with
    | zero => contradiction
    | succ => exact ⟨_,rfl,rfl⟩

theorem callEval {n x t a v b z} (l : eval n vs x = .ok a) (r : eval n (a::vs) t = .ok v)
    (sz : 1 ≤ n) (m : Match d b z a) :
    eval (n+1) vs (.app (.lam b t) x) = .ok v := by
  cases n with
  | zero => contradiction
  | succ n =>
    cases b with
    | false =>
      have h : a = .absent := m
      subst a
      simp [eval,l,Bind.bind,Except.bind] at *
      exact r
    | true =>
      obtain ⟨⟨_,_,rfl⟩,_⟩ := m
      rw [eval,eval]
      simp only [Bind.bind,Except.bind,l]
      exact r

theorem forkEval {x y : Block} {n a b} (l : eval n vs x.code = .ok a)
    (r : eval n vs y.code = .ok b) :
    eval (n+1) vs (fork x y).code = .ok (.pair a b) := by
  simp only [fork,eval,l,r]; rfl

theorem unpackEval {x y : Block} {n t a b v} (l : eval n vs x.code = .ok a)
    (r : eval n vs y.code = .ok b) (e : eval (n+1) (b::a::vs) t = .ok v) :
    eval (n+2) vs (.split (fork x y).code t) = .ok v := by
  rw [eval,forkEval l r]
  exact e

def RelatedFields (d : Env) (xs : List Expr) (a : Value) :=
  ∀ {n k ys}, xs.mapM (Observation.early d n k) = .ok ys →
    (do (← unspine a).mapM (read k)) = some ys

theorem fieldsSafe {go : Expr → E Block} (ih : Safe d go s vs) {xs ps}
    (h : List.mapM go xs = .ok ps) (le : (fields ps).depth ≤ N) :
    ∃ a, eval N vs (fields ps).code = .ok a ∧ RelatedFields d (xs.map (run s)) a := by
  induction xs generalizing ps N with
  | nil =>
    cases h
    cases N with
    | zero => contradiction
    | succ => exact ⟨_,rfl,by intro n k ys e; cases e; rfl⟩
  | cons x xs rec =>
    simp only [List.mapM_cons,bindOK,pureOK] at h
    obtain ⟨p,a,ps,b,rfl⟩ := h
    simp only [fields,fork] at le
    cases N with
    | zero => contradiction
    | succ n =>
      obtain ⟨v,f,_,l⟩ := ih a n (by omega)
      obtain ⟨u,r,k⟩ := rec b (N := n) (by omega)
      refine ⟨.pair v u,forkEval f r,?_⟩
      intro m j ys e
      simp only [List.map_cons,List.mapM_cons,bindOK,pureOK] at e
      obtain ⟨_,z,_,w,rfl⟩ := e
      have rest := k w
      cases eq : unspine u with
      | none => rw [eq] at rest; contradiction
      | some ts =>
        rw [eq] at rest
        change List.mapM (read j) ts = _ at rest
        simp [unspine,eq,List.mapM_cons,l z,rest]

theorem buildSafe {go : Expr → E Block} (ih : Safe d go s vs) {xs ps}
    (h : List.mapM go xs = .ok ps) {lab} (le : (build lab ps).depth ≤ N) :
    ∃ a, eval N vs (build lab ps).code = .ok (.pair lab.value a) ∧
      RelatedFields d (xs.map (run s)) a := by
  simp only [build,fork] at le
  cases N with
  | zero => contradiction
  | succ n =>
    obtain ⟨a,r,e⟩ := fieldsSafe ih h (N := n) (by omega)
    exact ⟨_,forkEval (x := ⟨lab.code,lab.depth⟩) (lab.execute vs (n := n) (by omega)) r,e⟩

theorem argsMap (s : Sub) (key fs xs) :
    Observation.args key fs (xs.map (run s)) = (Observation.args key fs xs).map (run s) := by
  induction fs generalizing xs with
  | nil => simp [Observation.args,retained]
  | cons b bs ih =>
    cases xs with
    | nil => simp [Observation.args,retained]
    | cons x xs =>
      change visible (b.binding key).mode (run s x) ++ Observation.args key bs (xs.map (run s)) =
        (visible (b.binding key).mode x ++ Observation.args key bs xs).map (run s)
      cases h : (b.binding key).mode.live <;> simp [ih,visible,h]

theorem nodeRel {key j xs f row a} (h : family d key = .ok f) (tag : f.rows[j]? = some row)
    (l : RelatedFields d ((Observation.args key row.fields xs).map (run s)) a) :
    Rel d (run s (.intro key j xs)) (.pair (Data.label key j).value a) := by
  intro n k w e
  cases n <;> try contradiction
  cases k <;> try contradiction
  rw [runIntro,Observation.early.eq_def] at e
  simp only [step,Observation.node,h,bindOK,Except.ok.injEq] at e
  obtain ⟨_,rfl,e⟩ := e
  rw [tag] at e
  simp only at e
  split at e
  · simp only [bindOK,pureOK] at e
    obtain ⟨_,r,rfl⟩ := e
    rw [← argsMap] at l
    have k := l r
    simp only [Data.label,Data.value,Machine.read,Machine.name_ok,Machine.unnumber_number]
    simp only [Option.bind_eq_bind,Option.bind_some]
    cases z : unspine a <;> rw [z] at k <;> try contradiction
    simp only [Option.bind_eq_bind,Option.bind_some] at k ⊢
    rw [k]; rfl
  · contradiction

theorem pairRel {b c A B x y a}
    (l : RelatedFields d ((visible b x ++ visible c y).map (run s)) a) :
    Rel d (run s (.pack (.sigma b c A B) x y)) (.pair .absent a) := by
  intro n k w e
  cases n <;> try contradiction
  cases k <;> try contradiction
  rename_i n k
  rw [runPack,runSigma,Observation.early.eq_def] at e
  simp only [step,bindOK] at e
  obtain ⟨_,z,w⟩ := e
  cases n with
  | zero => contradiction
  | succ n =>
    rw [norm.eq_def] at z
    simp only [step,bindOK,pureOK] at z
    obtain ⟨_,_,_,_,_,rfl,z⟩ := z
    cases z
    simp only [Observation.pair,bindOK,pureOK] at w
    obtain ⟨_,h,rfl⟩ := w
    have eq : (visible b x ++ visible c y).map (run s) =
        visible b (run s x) ++ visible c (run s y) := by
      cases u : b.live <;> cases v : c.live <;> simp [visible,u,v]
    rw [eq] at l
    have p := l h
    simp only [Machine.read]
    cases e : unspine a <;> rw [e] at p <;> try contradiction
    simp only [Option.bind_eq_bind,Option.bind_some] at p ⊢
    rw [p]; rfl

theorem safe (frame : Frame d g s vs) (m : Nat) : Safe d (gen d m g) s vs := by
  induction m generalizing g s vs with
  | zero => intro _ _ h; contradiction
  | succ m ih =>
    intro t b h N le
    cases t <;> try contradiction
    case var i =>
      rw [gen] at h
      split at h
      · rename_i e
        cases h
        obtain ⟨v,f,l⟩ := frame i e
        rw [runVar]
        refine ⟨_,?_,l⟩
        obtain ⟨⟨_,_,rfl⟩,_⟩ := l
        cases N with
        | zero => contradiction
        | succ => simp [eval,f]; rfl
      · contradiction
    case intro key j xs =>
      rw [gen,bindOK] at h
      obtain ⟨f,found,h⟩ := h
      split at h
      · rename_i row tag
        split at h
        · simp only [bindOK,pureOK] at h
          obtain ⟨ps,z,rfl⟩ := h
          obtain ⟨a,r,l⟩ := buildSafe (ih frame) z le
          exact ⟨_,r,⟨_,_,rfl⟩,nodeRel found tag l⟩
        · contradiction
      · contradiction
    case pack ty x y =>
      cases ty <;> try contradiction
      simp only [gen,bindOK,pureOK] at h
      obtain ⟨ps,z,rfl⟩ := h
      obtain ⟨a,r,l⟩ := buildSafe (ih frame) z le
      exact ⟨_,r,⟨_,_,rfl⟩,pairRel l⟩
    case app f x =>
      cases f <;> try contradiction
      case lam k mode A t =>
        simp only [gen,bindOK,pureOK] at h
        obtain ⟨p,l,q,r,rfl⟩ := h
        simp only [call] at le
        cases N with
        | zero => contradiction
        | succ n =>
          obtain ⟨a,z,u⟩ := argSafe (ih frame) l (N := n) (by omega)
          obtain ⟨v,w,i,j⟩ := ih (frame.next u) r n (by omega)
          refine ⟨v,callEval z w (by omega) u,i,?_⟩
          rw [runApp,runLam]
          apply before (by rw [step])
          rw [beta]; exact j
    case split p mot t =>
      cases p <;> try contradiction
      case pack ty x y =>
        cases ty <;> try contradiction
        simp only [gen,bindOK,pureOK] at h
        obtain ⟨p,l,q,r,b,o,rfl⟩ := h
        simp only [unpack,fork] at le
        cases N with
        | zero => contradiction
        | succ n =>
          cases n with
          | zero => omega
          | succ n =>
            obtain ⟨a,z,u⟩ := argSafe (ih frame) l (N := n) (by omega)
            obtain ⟨c,w,k⟩ := argSafe (ih frame) r (N := n) (by omega)
            obtain ⟨v,e,i,j⟩ := ih ((frame.next u).next k) o (n+1) (by omega)
            refine ⟨v,unpackEval z w e,i,?_⟩
            rw [runSplit,runPack]
            apply before (by rw [step])
            rw [two]; exact j

def compile (d : Env) (a t : Expr) (m : Nat) : E Block := do
  Request.check ⟨[],a⟩ d t
  gen d m [] (expanded d t)

theorem observation {a t m b n v} (ok : compile d a t m = .ok b)
    (ref : UK25.observe d a t n = .ok v) (le : b.depth ≤ N) :
    ∃ x, eval N [] b.code = .ok x ∧ Machine.read n x = some v := by
  unfold compile at ok
  rw [bindOK] at ok
  obtain ⟨_,_,h⟩ := ok
  have base : Frame d [] (plug []) [] := by intro i e; simp at e
  obtain ⟨x,u,_,r⟩ := safe base m h N le
  rw [runPlug,runEmpty,id_eq] at r
  exact ⟨_,u,r (Observation.observed ref)⟩

theorem checked {a t m b} (ok : compile d a t m = .ok b) :
    Request.check ⟨[],a⟩ d t = .ok () := by
  unfold compile at ok
  rw [bindOK] at ok
  obtain ⟨_,e,_⟩ := ok
  exact e

def execute (b : Block) (k : Nat) : E UK25.View := do
  let x ← eval b.depth [] b.code
  let some v := Machine.read k x | throw "invalid dynamic result"
  return v

theorem executeEq {a t m b n v} (ok : compile d a t m = .ok b)
    (ref : UK25.observe d a t n = .ok v) : execute b n = .ok v := by
  obtain ⟨_,e,l⟩ := observation ok ref (Nat.le_refl _)
  exact bindOK.mpr ⟨_,e,by rw [l]; rfl⟩

-- Only an explicitly unsupported source may use the checked alternative.
-- Budgets, malformed layouts and other failures must remain observable.
def Ready (d : Env) (a t : Expr) (m : Nat) :=
  (∃ b, compile d a t m = .ok b) ∨ compile d a t m = .error unsupported

def hybrid (d : Env) (a t : Expr) (m n : Nat) : E UK25.View :=
  match compile d a t m with
  | .ok b => execute b n
  | .error msg => if msg = unsupported then Machine.execute d a t n else .error msg

theorem hybridError {a t m msg} (e : compile d a t m = .error msg)
    (other : msg ≠ unsupported) (n : Nat) : hybrid d a t m n = .error msg := by
  simp [hybrid,e,other]

theorem hybridEq {a t n v} (ref : UK25.observe d a t n = .ok v)
    (m : Nat) (ready : Ready d a t m) : hybrid d a t m n = .ok v := by
  unfold hybrid
  rcases ready with ⟨b,ok⟩ | fallback
  · rw [ok]
    exact executeEq ok ref
  · simp only [fallback,ite_true]
    exact Machine.observation ref

#print axioms hybridError
#print axioms safe
#print axioms observation
#print axioms hybridEq

end UK3.Dynamic
