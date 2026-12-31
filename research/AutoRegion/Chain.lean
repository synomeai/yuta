import Cross

/-! Consecutive unary calls. Use the original lexical frame at each step,
but leave every residual expression indexed in the entry's frame. -/
namespace AutoRegion.Chain
open Surface.Machine Yuta.Term Yuta.Metatheory Fusion
open Cross (Table)

-- At a slot containing a lambda, its lexical frame is the tail of the
-- table. A value for an unobserved entry makes no demands on that tail.
inductive Frames : Table → List Value → Prop where
  | nil : Frames [] []
  | skip : Frames tab g → Frames (none::tab) (x::g)
  | add : Frames tab g → evalAt n g c = .ok x → Frames (some c::tab) (x::g)

theorem Frames.lookup {tab vs} (s : Frames tab vs) (i : Nat) (b : Code)
    (h : tab[i]? = some (some (.fn b))) :
    ∃ frame, vs[i]? = some (.fn frame b) ∧ Frames (tab.drop (i+1)) frame := by
  induction s generalizing i with
  | nil => simp at h
  | skip _ ih =>
    cases i with
    | zero => simp at h
    | succ i => exact ih i h
  | @add tab g n c x prev ev ih =>
    cases i with
    | succ i => exact ih i h
    | zero =>
      simp at h
      subst c
      cases n with
      | zero => contradiction
      | succ =>
        simp [evalAt,evalWith,pureOK] at ev
        subst x
        exact ⟨g,rfl,prev⟩

theorem Frames.linked {tab vs} (s : Frames tab vs) : Cross.Linked tab vs := by
  intro i b h
  obtain ⟨frame,eq,_⟩ := s.lookup i b h
  exact ⟨frame,eq⟩

-- Restrict every intermediate to parameter slots or a single constructor
-- over them. Cross.spec refuses to duplicate a box under sibling fields.
def walk : Nat → Table → List Code → Code → Option Code
  | 0,_,_,_ => none
  | t+1,tab,es,c => do
    match c with
    | .call (.slot i) x =>
      let some (.fn b) ← tab[i]? | none
      let y ← walk t tab es x
      if Cross.eligible y then
        walk t (none::tab.drop (i+1)) [y] b
      else none
    | .elim rs arms (.call f x) =>
      if rs.all List.isEmpty then
        let y ← walk t tab es (.call f x)
        return .elim rs (← arms.mapM (Cross.spec t false es)) y
      else none
    | _ => Cross.spec t true es c

theorem walk_safe {t tab es c out} (ok : walk t tab es c = some out)
    {g vs d} (lk : Frames tab vs) (s : Cross.Env d g es vs)
    {n v} (ev : evalAt n vs c = .ok v) :
    ∃ m, evalAt m g out = .ok v := by
  induction t generalizing tab es c out d vs n v with
  | zero => contradiction
  | succ t ih =>
    simp only [walk.eq_def (t+1)] at ok
    split at ok
    · rename_i i x
      simp [Option.bind_eq_some_iff] at ok
      obtain ⟨entry,h,p⟩ := ok
      cases entry <;> try contradiction
      rename_i fn
      cases fn <;> try contradiction
      rename_i b
      obtain ⟨frame,head,next⟩ := lk.lookup i b h
      simp [Option.bind_eq_some_iff] at p
      obtain ⟨y,hy,_,body⟩ := p
      match n with
      | 0 => contradiction
      | 1 => simp [evalAt,evalWith,bindOK] at ev
      | n+2 =>
        simp only [evalAt,evalWith.eq_def strict (n+2),evalWith.eq_def strict (n+1) vs (.slot i),
          Code.layer,lookupSlot,Eval.binary,head,Option.getD_some,pure_bind,enter,bindOK] at ev
        obtain ⟨a,ea,res⟩ := ev
        obtain ⟨m,ey⟩ := ih hy lk s ea
        have empty : Cross.Env m g [] frame := by intro i z eq; simp at eq
        exact ih body (.skip next) (empty.push ey) res
    · rename_i rs arms f x
      split at ok <;> try contradiction
      rename_i flat
      simp [Option.bind_eq_some_iff] at ok
      obtain ⟨y,hy,bs,hbs,rfl⟩ := ok
      cases n with
      | zero => contradiction
      | succ n =>
        simp only [evalAt,evalWith.eq_def strict (n+1),bindOK] at ev
        obtain ⟨a,ea,res⟩ := ev
        obtain ⟨m,ey⟩ := ih hy lk s ea
        have result := Cross.flat flat hbs (fun k _ _ p => Cross.safe p s k) a v res
        refine ⟨max m (n+d) + 1,?_⟩
        rw [evalAt,evalWith.eq_def strict]
        exact bindOK.mpr ⟨a,more (Nat.le_max_left _ _) _ _ _ ey,
          keepsUpto (fun k => (evalNext k).2 g rs bs a) (Nat.le_max_right _ _) _ result⟩
    · exact ⟨_,Cross.safe ok s n _ ev⟩

-- Opening a body is sound only for a saturated call. Restrict the entry to
-- a unary call. Every other entry uses exactly the existing Cross pass.
def candidate (t : Nat) (tab : Table) : Nat → Code → Option Code
  | 1, .fn (.call f x) => (walk t (none::tab) [.slot 0] (.call f x)).map Code.fn
  | _, _ => none

def prepare (d t : Nat) (tab : Table) (arity : Nat) (c : Code) : Code :=
  match candidate t tab arity c with
  | some out => Fusion.prepare d t arity out
  | none => Cross.prepare d t tab arity c

theorem enterOne (n g x b) :
    invoke (n+1) g [x] (.fn b) = evalAt (n+1) (x::g) b := by
  simp [invoke,feed,Eval.field,enter,evalAt,evalWith.eq_def strict (n+1) g (.fn b)]

theorem prepare_safe {tab g} (lk : Frames tab g) (d t n xs c v)
    (ev : invoke n g xs c = .ok v) :
    ∃ m, invoke m g xs (prepare d t tab xs.length c) = .ok v := by
  unfold prepare
  split
  · rename_i out p
    cases xs with
    | nil => contradiction
    | cons x xs =>
      cases xs with
      | cons => contradiction
      | nil =>
        cases c <;> try contradiction
        rename_i b
        cases b <;> try contradiction
        rename_i f z
        simp [candidate] at p
        obtain ⟨a,ok,rfl⟩ := p
        cases n with
        | zero => simp [invoke,evalAt,evalWith,bindOK] at ev
        | succ n =>
          rw [enterOne] at ev
          have empty : Cross.Env 1 (x::g) [] g := by intro i e h; simp at h
          have s : Cross.Env 1 (x::g) [.slot 0] (x::g) := empty.push rfl
          obtain ⟨m,h⟩ := walk_safe ok (.skip lk) s ev
          have h' : invoke (m+1) g [x] (.fn a) = .ok v := by
            rw [enterOne]
            exact (evalNext _).1 _ _ _ h
          exact ⟨_,Fusion.prepare_safe _ _ _ _ _ _ _ h'⟩
  · exact ⟨_,Cross.prepare_safe lk.linked _ _ _ _ _ _ ev⟩

theorem agree {tab g} (lk : Frames tab g) (d t n m xs c) :
    Agree (invoke n g xs c) (invoke m g xs (prepare d t tab xs.length c)) := by
  intro v w ev ew
  obtain ⟨k,r⟩ := prepare_safe lk d t n xs c v ev
  exact Except.ok.inj ((invokeMore (Nat.le_max_left _ m) _ _ _ _ r).symm.trans
    (invokeMore (Nat.le_max_right k _) _ _ _ _ ew))

#print axioms walk_safe
#print axioms prepare_safe
#print axioms agree
end AutoRegion.Chain
