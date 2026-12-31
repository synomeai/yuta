import Fusion

/-! Specialize a saturated call in the caller's frame. Only slots in the
symbolic prefix can be read. Never borrow the caller's globals for the
callee's captures. -/
namespace AutoRegion.Cross
open Surface.Machine Yuta.Term Yuta.Metatheory Fusion

def Env (d : Nat) (g : List Value) (es : List Code) (vs : List Value) :=
  ∀ (i : Nat) e, es[i]? = some e → ∃ v, vs[i]? = some v ∧ evalAt d g e = .ok v

theorem Env.push {d g es vs e v} (s : Env d g es vs) (h : evalAt d g e = .ok v) :
    Env d g (e::es) (v::vs) := by
  intro i x a
  cases i with
  | zero => simp at a; subst x; exact ⟨v,rfl,h⟩
  | succ i => exact s i x a

def peel : List Code → List Code → Code → Option (List Code × Code)
  | [],es,b => some (es,b)
  | x::xs,es,.fn b => peel xs (x::es) b
  | _,_,_ => none

theorem peeled {d g es vs xs ys a out b n f v} {again : Value → E Value}
    (s : Env d g es vs) (args : xs.mapM (evalAt d g) = .ok ys)
    (p : peel xs es a = some (out,b))
    (e : evalAt n vs a = .ok f)
    (r : feed (enter (evalAt n)) again f (ys.zip (List.replicate xs.length false)) = .ok v) :
    ∃ ws, Env d g out ws ∧ evalAt n ws b = .ok v := by
  induction xs generalizing es vs ys a f with
  | nil =>
    simp [peel] at p
    simp [pureOK] at args
    obtain ⟨rfl,rfl⟩ := p
    subst ys
    simp [feed,pureOK] at r
    subst f
    exact ⟨_,s,e⟩
  | cons x xs ih =>
    cases a <;> try contradiction
    rename_i body
    cases n with
    | zero => contradiction
    | succ n =>
      simp only [List.mapM_cons,bindOK,pureOK] at args
      obtain ⟨y,h,ys,hs,rfl⟩ := args
      simp [evalAt,evalWith,pureOK] at e
      subst f
      simp only [List.length_cons,List.replicate_succ,List.zip_cons_cons,feed,
        Bool.false_eq_true,ite_false,bindOK,enter] at r
      obtain ⟨z,hz,tail⟩ := r
      exact ih (s.push h) hs (by simpa [peel] using p) hz tail

theorem opened {d g es vs xs ys a out b n v} {again : Cut.K}
    (s : Env d g es vs) (args : xs.mapM (evalAt d g) = .ok ys)
    (p : peel xs es a = some (out,b))
    (ev : Cut.row n vs a (List.replicate xs.length false) ys again = .ok v) :
    ∃ ws, Env d g out ws ∧ evalAt n ws b = .ok v := by
  obtain ⟨f,e,r⟩ := bindOK.mp ev
  exact peeled s args p e r

-- Only expose a constructed argument at a return, never copy it into
-- multiple sibling fields. Ordinary caller slots can be shared freely.
def leaf : Code → Bool
  | .slot _ | .absent => true
  | _ => false

def spec : Nat → Bool → List Code → Code → Option Code
  | 0,_,_,_ => none
  | t+1,ret,es,c => do
    let go := spec t
    match c with
    | .slot i =>
      let x ← es[i]?
      if ret || leaf x then some x else none
    | .absent => some .absent
    | .node k j xs => return .node k j (← xs.mapM (go false es))
    | .pair l r x y => return .pair l r (← go false es x) (← go false es y)
    | .split (.slot i) b =>
      let .pair _ _ x y ← es[i]? | none
      go ret (y::x::es) b
    | .elim rs arms (.slot i) =>
      let x ← es[i]?
      match x with
      | .node _ j xs =>
        let bits ← rs[j]?
        let a ← arms[j]?
        if bits = List.replicate xs.length false then
          let (env,b) ← peel xs es a
          go ret env b
        else none
      | _ =>
        if leaf x && rs.all List.isEmpty then
          return .elim rs (← arms.mapM (go ret es)) x
        else none
    | _ => none

theorem mapped {f : Code → Option Code} {xs ys : List Code} (m : xs.mapM f = some ys)
    (i : Nat) : (xs[i]? = none ∧ ys[i]? = none) ∨
      ∃ x y, xs[i]? = some x ∧ ys[i]? = some y ∧ f x = some y := by
  induction xs generalizing i ys with
  | nil => simp at m; subst ys; simp
  | cons x xs ih =>
    simp [List.mapM_cons,Option.bind_eq_some_iff] at m
    obtain ⟨y,a,z,b,rfl⟩ := m
    cases i with
    | zero => exact .inr ⟨_,_,rfl,rfl,a⟩
    | succ i => exact ih b i

theorem mappedEval {f : Code → Option Code} {xs ys : List Code} {n d g vs}
    (m : xs.mapM f = some ys)
    (h : ∀ x y, f x = some y → Keeps (evalAt n vs x) (evalAt (n+d) g y)) :
    Keeps (xs.mapM (evalAt n vs)) (ys.mapM (evalAt (n+d) g)) := by
  induction xs generalizing ys with
  | nil => simp at m; subst ys; exact .refl
  | cons x xs ih =>
    simp [List.mapM_cons,Option.bind_eq_some_iff] at m
    obtain ⟨y,a,z,b,rfl⟩ := m
    simp only [List.mapM_cons]
    exact (h x y a).bind fun _ => (ih b).bind fun _ => .refl

theorem flat {f : Code → Option Code} {rs : List (List Bool)} {as bs : List Code} {n d g vs}
    (bits : rs.all List.isEmpty = true) (m : as.mapM f = some bs)
    (h : ∀ k x y, f x = some y → Keeps (evalAt k vs x) (evalAt (k+d) g y)) (w) :
    Keeps (dispatchAt n vs rs as w) (dispatchAt (n+d) g rs bs w) := by
  cases n with
  | zero => intro v e; contradiction
  | succ n =>
    rw [Nat.succ_add,dispatchAt,dispatchWith.eq_def strict,dispatchWith.eq_def strict]
    cases w with
    | node k j xs =>
      simp only [Eval.select]
      cases r : rs[j]? with
      | none => exact .refl
      | some row =>
        have emp := List.all_eq_true.mp bits row (List.mem_of_getElem? r)
        simp at emp
        subst row
        rcases mapped m j with ⟨a,b⟩ | ⟨x,y,a,b,ok⟩
        · rw [a,b]; exact .refl
        · have z : xs.zip ([] : List Bool) = [] := by cases xs <;> rfl
          simp only [a,b,Eval.applyArm,strict,Val.strictFields,z,feed]
          exact (h n _ _ ok).bind fun _ => .refl
    | _ => exact .refl

theorem safe {t ret es c out} (p : spec t ret es c = some out)
    {d g vs} (s : Env d g es vs) (n) :
    Keeps (evalAt n vs c) (evalAt (n+d) g out) := by
  induction t generalizing ret es vs n c out with
  | zero => contradiction
  | succ t ih =>
    cases n with
    | zero => intro v e; contradiction
    | succ n =>
      rw [Nat.succ_add]
      cases c with
      | absent => simp [spec] at p; subst out; exact .refl
      | slot i =>
        simp [spec,Option.bind_eq_some_iff] at p
        obtain ⟨v,h,hv⟩ := s i out p.1
        simp only [evalAt,evalWith.eq_def strict (n+1),Code.layer,lookupSlot,h,Option.getD_some]
        intro w e
        simp [pureOK] at e
        subst w
        exact more (by omega) _ _ _ hv
      | node k j xs =>
        simp [spec,Option.bind_eq_some_iff] at p
        obtain ⟨ys,h,rfl⟩ := p
        simp only [evalAt,evalWith.eq_def strict (n+1),evalWith.eq_def strict (n+d+1)]
        exact (mappedEval h (fun _ _ m => ih m s n)).bind fun _ => .refl
      | pair l r x y =>
        simp [spec,Option.bind_eq_some_iff] at p
        obtain ⟨a,ha,b,hb,rfl⟩ := p
        simp only [evalAt,evalWith.eq_def strict (n+1),evalWith.eq_def strict (n+d+1)]
        exact (ih ha s n).bind fun _ => (ih hb s n).bind fun _ => .refl
      | split x b =>
        cases x <;> try contradiction
        rename_i i
        simp [spec,Option.bind_eq_some_iff] at p
        obtain ⟨e,he,p⟩ := p
        cases e <;> try contradiction
        rename_i l r x y
        obtain ⟨v,h,hv⟩ := s i _ he
        cases d with
        | zero => contradiction
        | succ d =>
          simp only [evalAt,evalWith.eq_def strict (d+1),bindOK,pureOK] at hv
          obtain ⟨a,ha,b',hb,rfl⟩ := hv
          intro w ew
          cases n with
          | zero => simp [evalAt,evalWith,bindOK] at ew
          | succ n =>
            simp only [evalAt,evalWith.eq_def strict (n+2),evalWith.eq_def strict (n+1),
              Code.layer,lookupSlot,Eval.split,h,Option.getD_some,pure_bind] at ew
            exact more (by omega) _ _ _ (ih p ((s.push ((evalNext _).1 _ _ _ ha)).push
              ((evalNext _).1 _ _ _ hb)) (n+1) w ew)
      | elim rs arms x =>
        cases x <;> try contradiction
        rename_i i
        simp [spec,Option.bind_eq_some_iff] at p
        obtain ⟨e,he,p⟩ := p
        obtain ⟨v,h,hv⟩ := s i _ he
        split at p
        · rename_i k j xs
          simp only [Option.bind_eq_some_iff] at p
          obtain ⟨row,hr,a,ha,p⟩ := p
          split at p <;> try contradiction
          subst row
          obtain ⟨⟨env,b⟩,hp,hb⟩ := Option.bind_eq_some_iff.mp p
          cases d with
          | zero => contradiction
          | succ d =>
            simp only [evalAt,evalWith.eq_def strict (d+1),bindOK,pureOK] at hv
            obtain ⟨ys,fields,rfl⟩ := hv
            intro w ew
            cases n with
            | zero => simp [evalAt,evalWith,bindOK] at ew
            | succ n =>
              simp only [evalAt,evalWith.eq_def strict (n+2),evalWith.eq_def strict (n+1),
                Code.layer,lookupSlot,h,Option.getD_some,pure_bind] at ew
              rw [← dispatchAt,Cut.select hr ha] at ew
              have fs := Keeps.mapM (fun x => (evalNext d).1 g x) xs _ fields
              obtain ⟨ws,sw,ev⟩ := opened s fs hp ew
              exact more (by omega) _ _ _ (ih hb sw n w ev)
        · split at p <;> try contradiction
          rename_i cond
          simp [Option.bind_eq_some_iff] at p
          obtain ⟨bs,m,rfl⟩ := p
          simp only [evalAt,evalWith.eq_def strict (n+1),evalWith.eq_def strict (n+d+1)]
          have hx : Keeps (evalAt n vs (.slot i)) (evalAt (n+d) g e) := by
            cases n with
            | zero => intro w ew; contradiction
            | succ n =>
              simp only [evalAt,evalWith.eq_def strict (n+1),Code.layer,lookupSlot,h,Option.getD_some]
              intro w ew
              simp [pureOK] at ew
              subst w
              exact more (by omega) _ _ _ hv
          exact hx.bind (flat (by simpa using cond.2) m (fun k x y a => ih a s k))
      | _ => contradiction

abbrev Table := List (Option Code)

-- Only entries whose actual head is a known lambda can be opened.
def Linked (tab : Table) (g : List Value) :=
  ∀ (i : Nat) b, tab[i]? = some (some (.fn b)) → ∃ frame, g[i]? = some (.fn frame b)

def eligible : Code → Bool
  | .node _ _ xs => xs.all leaf
  | .pair _ _ x y => leaf x && leaf y
  | x => leaf x

-- A slot naming a live global can lower to a zero-argument call in C.
-- Do not treat that call as an already evaluated parameter.
def localArg (tab : Table) : Code → Bool
  | .slot i => matchesLocal tab[i]?
  | .node _ _ xs => xs.all (localArg tab)
  | .pair _ _ x y => localArg tab x && localArg tab y
  | .absent => true
  | _ => false
where
  matchesLocal : Option (Option Code) → Bool
    | some none => true
    | _ => false

def resolve (t : Nat) (tab : Table) : Code → List Code → Option Code
  | .call f x,xs => resolve t tab f (x::xs)
  | .slot i,xs => do
    if !(xs.all eligible && (xs.all (localArg tab) && xs.any (fun x => !leaf x))) then none else
    let some (.fn b) ← tab[i]? | none
    let (es,a) ← peel xs [] (.fn b)
    spec t true es a
  | _,_ => none

theorem resolved {t tab c xs out g n d ys f v} (lk : Linked tab g)
    (ok : resolve t tab c xs = some out) (le : n ≤ d)
    (e : evalAt n g c = .ok f) (args : xs.mapM (evalAt d g) = .ok ys)
    (r : feed (enter (evalAt d)) (fun _ => pure .absent) f
      (ys.zip (List.replicate xs.length false)) = .ok v) :
    evalAt (d+d) g out = .ok v := by
  induction c using Code.rec (motive_2 := fun _ => True) generalizing xs n ys f with
  | call u x ih _ =>
    cases n with
    | zero => contradiction
    | succ n =>
      simp only [evalAt,evalWith.eq_def strict (n+1),bindOK] at e
      obtain ⟨a,ea,b,eb,h⟩ := e
      have call : enter (evalAt d) a b = .ok f := by
        cases a with
        | fn => exact more (by omega) _ _ _ h
        | _ => exact h
      apply ih (xs := x::xs) (ys := b::ys) (by simpa [resolve] using ok) (by omega) ea
      · simp only [List.mapM_cons,bindOK,pureOK]
        exact ⟨b,more (by omega) _ _ _ eb,ys,args,rfl⟩
      · simp only [List.length_cons,List.replicate_succ,List.zip_cons_cons,feed,
          Bool.false_eq_true,ite_false,bindOK]
        exact ⟨f,call,r⟩
  | slot i =>
    cases n with
    | zero => contradiction
    | succ n =>
      simp [resolve,Option.bind_eq_some_iff] at ok
      obtain ⟨_,entry,h,p⟩ := ok
      cases entry <;> try contradiction
      rename_i fn
      cases fn <;> try contradiction
      rename_i b
      obtain ⟨frame,head⟩ := lk i b h
      simp [evalAt,evalWith,lookupSlot,head,pureOK] at e
      subst f
      obtain ⟨⟨env,a⟩,hp,ha⟩ := Option.bind_eq_some_iff.mp p
      have empty : Env d g [] frame := by intro i x eq; simp at eq
      have fn : evalAt d frame (.fn b) = .ok (.fn frame b) := by
        cases d with
        | zero => omega
        | succ => rfl
      obtain ⟨ws,sw,ev⟩ := peeled empty args hp fn r
      exact safe ha sw d v ev
  | _ => first | trivial | contradiction

def link (t : Nat) (tab : Table) : Nat → Code → Code
  | 0,c => (resolve t tab c []).getD c
  | a+1,.fn b => .fn (link t (none::tab) a b)
  | _,c => c

theorem link_safe {tab g} (lk : Linked tab g) (t n xs c) :
    Keeps (invoke n g xs c) (invoke (n+n) g xs (link t tab xs.length c)) := by
  induction xs generalizing g tab c with
  | nil =>
    simp [invoke,feed,link]
    cases eq : resolve t tab c [] with
    | none => exact more (by omega) _ _
    | some out =>
      intro v e
      exact resolved (ys := []) lk eq (Nat.le_refl _) e rfl rfl
  | cons x xs ih =>
    cases c with
    | fn b =>
      have next : Linked (none::tab) (x::g) := by
        intro i body h
        cases i with
        | zero => simp at h
        | succ i => exact lk i body h
      cases n with
      | zero => intro v h; simp [invoke,evalAt,evalWith,bindOK] at h
      | succ n =>
        simpa only [invoke,List.length_cons,link,List.map_cons,Nat.add_succ,
          evalWith.eq_def strict (n+1),evalWith.eq_def strict (n+1+n+1),pure_bind,feed,
          Eval.field,Bool.false_eq_true,ite_false,enter,Eval.beta] using ih next b
    | _ => exact invokeMore (Nat.le_add_right _ _) g _ _

-- A table built by evaluating definitions in their original frames satisfies
-- the sole link assumption. Missing entries make no demands on the frame.
theorem extend {tab g c v n} (h : Linked tab g) (ev : evalAt n g c = .ok v) :
    Linked (some c::tab) (v::g) := by
  intro i b eq
  cases i with
  | succ i => exact h i b eq
  | zero =>
    simp at eq
    subst c
    cases n with
    | zero => contradiction
    | succ n =>
      simp [evalAt,evalWith,pureOK] at ev
      subst v
      exact ⟨g,rfl⟩

def prepare (d t : Nat) (tab : Table) (arity : Nat) (c : Code) :=
  Fusion.prepare d t arity (link t tab arity c)

theorem prepare_safe {tab g} (lk : Linked tab g) (d t n xs c) :
    Keeps (invoke n g xs c) (invoke (n+n+t*d) g xs (prepare d t tab xs.length c)) := by
  intro v e
  exact Fusion.prepare_safe _ _ _ _ _ _ _ (link_safe lk t n xs c v e)

theorem agree {tab g} (lk : Linked tab g) (d t n m xs c) :
    Agree (invoke n g xs c) (invoke m g xs (prepare d t tab xs.length c)) := by
  intro v w ev ew
  have r := prepare_safe lk d t n xs c v ev
  exact Except.ok.inj ((invokeMore (Nat.le_max_left _ m) _ _ _ _ r).symm.trans
    (invokeMore (Nat.le_max_right (n+n+t*d) _) _ _ _ _ ew))

#print axioms extend
#print axioms link_safe
#print axioms prepare_safe
#print axioms agree
end AutoRegion.Cross
