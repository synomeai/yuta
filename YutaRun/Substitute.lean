import YutaRun.Pipeline

namespace YutaRun.Binding
open YutaCore YutaUsage YutaRun.Meaning

-- k local binders remain open. An external leaf must be independent
-- of their values, including those introduced by a future application.
inductive Template (R : Value → Value → Prop) : List Value → List Value → Nat → Code → Code → Prop where
  | bound : i < k → Template R g d k (.slot i) (.slot i)
  | leaf :
      (∀ l r : List Value, l.length = k → r.length = k →
        ((∃ x, Runs (l ++ g) a x) ↔ ∃ y, Runs (r ++ d) b y)) →
      (∀ (l r : List Value) x y, l.length = k → r.length = k →
        Runs (l ++ g) a x → Runs (r ++ d) b y → R x y) →
      Template R g d k a b
  | absent : Template R g d k .absent .absent
  | lam : Template R g d (k+1) a b → Template R g d k (.lam m a) (.lam m b)
  | app : Template R g d k a b → Template R g d k c e → Template R g d k (.app a c) (.app b e)
  | pair : Template R g d k a b → Template R g d k c e → Template R g d k (.pair a c) (.pair b e)
  | split : Template R g d k a b → Template R g d (k+2) c e →
      Template R g d k (.split a c) (.split b e)

inductive Same : Value → Value → Prop where
  | refl : Same x x
  | product : Same x y → Same u v → Same (.pair x u) (.pair y v)
  | closure : Template Same g d 1 a b → Same (.closure m a g) (.closure m b d)

variable {g d : List Value} {k i j : Nat} {a b : Code} {x y : Value}
abbrev T := Template Same

theorem Same.symm (h : Same x y) : Same y x := by
  induction h using Same.rec
    (motive_2 := fun g d k a b _ => T d g k b a) with
  | refl => exact .refl
  | product _ _ l r => exact .product l r
  | closure _ ih => exact .closure ih
  | bound h => exact .bound h
  | leaf ok _ ih =>
    exact .leaf (fun l r hl hr => (ok r l hr hl).symm)
      (fun l r x y hl hr u v => ih r l y x hr hl v u)
  | absent => exact .absent
  | lam _ ih => exact .lam ih
  | app _ _ l r => exact .app l r
  | pair _ _ l r => exact .pair l r
  | split _ _ l r => exact .split l r

theorem Same.live_eq (h : Same x y) : live x = live y := by cases h <;> rfl

private theorem slot_iff (g : List Value) (i : Nat) :
    Runs g (.slot i) x ↔ live (read g i) = true ∧ x = read g i := by
  constructor
  · intro h
    cases h with
    | slot e l => simp [Meaning.read,e,l]
  · rintro ⟨l,rfl⟩
    exact read_ok l

theorem outer (h : Same (read g i) (read d j)) :
    T g d k (.slot (k+i)) (.slot (k+j)) := by
  have get (l g : List Value) (n : Nat) (e : l.length = k) :
      read (l ++ g) (k+n) = read g n := by
    simp [Meaning.read,List.getElem?_append_right (show l.length ≤ k+n by omega),e]
  apply Template.leaf
  · intro l r hl hr
    simp [slot_iff,get l g i hl,get r d j hr,h.live_eq]
  · intro l r x y hl hr u v
    rw [slot_iff,get l g i hl] at u
    rw [slot_iff,get r d j hr] at v
    rw [u.2,v.2]; exact h

theorem identical (h : ∀ i, Same (read g i) (read d i)) (c : Code) : T g d k c c := by
  induction c generalizing k with
  | slot i =>
    by_cases hi : i < k
    · exact .bound hi
    · simpa [Nat.add_sub_of_le (Nat.le_of_not_gt hi)] using outer (k := k) (h (i-k))
  | absent => exact .absent
  | lam _ _ ih => exact .lam ih
  | pair _ _ l r => exact .pair l r
  | app _ _ l r => exact .app l r
  | split _ _ l r => exact .split l r

theorem push (t : Template Same g d (k+1) a b) (r : Same x y) :
    T (x::g) (y::d) k a b := by
  generalize e : k+1 = z at t
  induction t generalizing k with
  | @bound i n _ _ h =>
    by_cases w : i < k
    · exact .bound w
    · have : i = k+0 := by omega
      rw [this]
      exact outer (i := 0) (j := 0) r
  | leaf ok eq =>
    subst_vars
    apply Template.leaf
    · intro l s hl hs
      simpa using ok (l ++ [x]) (s ++ [y]) (by simp [hl]) (by simp [hs])
    · intro l s u v hl hs hu hv
      exact eq (l ++ [x]) (s ++ [y]) u v (by simp [hl]) (by simp [hs])
        (by simpa using hu) (by simpa using hv)
  | absent => exact .absent
  | lam _ ih => exact .lam (ih (by omega))
  | pair _ _ l m => exact .pair (l e) (m e)
  | app _ _ l m => exact .app (l e) (m e)
  | split _ _ l m => exact .split (l e) (m (by omega))

theorem simulate (run : Runs g a x) (t : T g d 0 a b) : ∃ y, Runs d b y ∧ Same x y := by
  have src := run
  induction run generalizing d b <;> cases t
  all_goals try
    rename_i ok eq
    obtain ⟨y,u⟩ := (ok [] [] rfl rfl).mp ⟨_,src⟩
    exact ⟨y,u,eq [] [] _ _ rfl rfl src u⟩
  case bound => omega
  case absent => exact ⟨_,.absent,.refl⟩
  case lam h => exact ⟨_,.lam,.closure h⟩
  case app.app f arg l body ih ia ib _ _ tf ta =>
    obtain ⟨_,hf,rf⟩ := ih tf f
    obtain ⟨_,ha,ra⟩ := ia ta arg
    cases rf with
    | refl =>
      obtain ⟨_,hb,r⟩ := ib (push (identical (fun _ => .refl) _) ra) body
      exact ⟨_,.app hf ha (ra.live_eq.symm.trans l) hb,r⟩
    | closure t =>
      obtain ⟨_,hb,r⟩ := ib (push t ra) body
      exact ⟨_,.app hf ha (ra.live_eq.symm.trans l) hb,r⟩
  case pair.pair a b ih il _ _ ta tb =>
    obtain ⟨_,ha,ra⟩ := ih ta a
    obtain ⟨_,hb,rb⟩ := il tb b
    exact ⟨_,.pair ha hb,.product ra rb⟩
  case split.split a b ih il _ _ ta tb =>
    obtain ⟨_,ha,ra⟩ := ih ta a
    cases ra with
    | refl =>
      obtain ⟨_,hb,r⟩ := il (push (push tb .refl) .refl) b
      exact ⟨_,.split ha hb,r⟩
    | product l r =>
      obtain ⟨_,hb,w⟩ := il (push (push tb l) r) b
      exact ⟨_,.split ha hb,w⟩

theorem reverse (t : Template Same g d k a b) : T d g k b a := by
  induction t with
  | bound h => exact .bound h
  | leaf ok rel =>
    exact .leaf (fun l r hl hr => (ok r l hr hl).symm)
      (fun l r x y hl hr u v => (rel r l y x hr hl v u).symm)
  | absent => exact .absent
  | lam _ ih => exact .lam ih
  | app _ _ l r => exact .app l r
  | pair _ _ l r => exact .pair l r
  | split _ _ l r => exact .split l r

theorem Same.observe (h : Same x y) (client : Code) (env : List Value)
    (o : Origin) (b : UInt8) :
    (∃ k, eval k (x::env) client = .ok (.atom o b)) ↔
    (∃ k, eval k (y::env) client = .ok (.atom o b)) := by
  suffices ∀ u w, Same u w → (∃ k, eval k (u::env) client = .ok (.atom o b)) →
      ∃ k, eval k (w::env) client = .ok (.atom o b) from
    ⟨this x y h,this y x h.symm⟩
  rintro u w r ⟨_,ev⟩
  obtain ⟨_,run,rel⟩ := simulate (of_eval ev)
    (push (identical (g := env) (d := env) (fun _ => .refl) client) r)
  cases rel
  obtain ⟨n,hn⟩ := run.eventually
  exact ⟨n,hn n (by omega)⟩

variable {n m : Nat}

-- A substitution column remains valid under any number of fresh binders.
def Column (g d : List Value) (k i : Nat) (p : Plan m) :=
  ∀ {z} (l : Nat) (ρ : Ren m z), (∀ j, (ρ j).val = l+j.val) →
    ∃ c, emit (p.rename ρ) = some c ∧ T g d (k+l) (.slot (l+i)) c

def Columns (g d : List Value) (k : Nat) (p : Plan n) (s : Plan.Images n m) :=
  ∀ i, p.reads i = true → Column g d k i.val (s i)

theorem liftOne {s : Plan.Images n m} (i : Fin (n+1))
    (h : ∀ j, i = Fin.succ j → Column g d k j.val (s j)) :
    Column g d (k+1) i.val (Plan.raise s i) := by
  intro z l ρ e
  cases i using Fin.cases with
  | zero =>
    refine ⟨.slot (ρ 0).val,rfl,?_⟩
    rw [e]; exact .bound (by simp)
  | succ i =>
    obtain ⟨c,hc,r⟩ := h i rfl (l+1) (ρ ∘ Fin.succ)
      (fun j => by simp [e]; omega)
    refine ⟨c,?_,?_⟩
    · change emit ((s i).rename Fin.succ |>.rename ρ) = some c
      rw [Plan.rename_comp]; exact hc
    · simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using r

private def optional (b : Mode) (p : Plan n) := if b.live then emit p else some Code.absent

private theorem opt {b : Mode} {p : Plan n} {s : Plan.Images n m}
    (ih : ∀ {c}, emit p = some c → Columns g d k p s →
      ∃ v, emit (p.replace s) = some v ∧ T g d k c v)
    (h : optional b p = some a) (ok : b.live = true → Columns g d k p s) :
    ∃ v, optional b (p.replace s) = some v ∧ T g d k a v := by
  unfold optional at *
  split at h
  · rename_i on; rw [ite_eq_left on]; exact ih h (ok on)
  · rename_i off; cases h; simp [off]; exact .absent

theorem transform {p : Plan n} {s : Plan.Images n m}
    (h : emit p = some a) (ok : Columns g d k p s) :
    ∃ v, emit (p.replace s) = some v ∧ T g d k a v := by
  induction p generalizing m k a with
  | missing => contradiction
  | var i =>
    cases h
    obtain ⟨v,e,t⟩ := ok i (by simp [Plan.reads]) 0 id (by simp)
    exact ⟨v,by simpa [Plan.replace] using e,by simpa using t⟩
  | lam b p ih =>
    cases e : emit p <;> simp [emit,e] at h
    subst a
    obtain ⟨v,q,t⟩ := ih e (s := Plan.raise s) (k := k+1)
      (fun i hi => liftOne i (fun j eq => ok j (by subst i; exact hi)))
    exact ⟨_,by simp [Plan.replace,emit,q],.lam t⟩
  | app b f p l r =>
    have eq {n} (f p : Plan n) : emit (.app b f p) = (do
        let u ← emit f
        let v ← optional b p
        return .app u v) := by
      cases e : emit f <;> cases z : b.live <;> simp [emit,optional,e,z]
    rw [eq] at h
    cases e : emit f <;> cases w : optional b p <;> simp [e,w] at h
    subst a
    obtain ⟨u,eu,tu⟩ := l e (s := s) (k := k) (fun i hi => ok i (by simp [Plan.reads,hi]))
    obtain ⟨v,ev,tv⟩ := opt r w (s := s) (k := k)
      (fun z i hi => ok i (by simp [Plan.reads,z,hi]))
    exact ⟨.app u v,by rw [Plan.replace,eq,eu,ev]; rfl,.app tu tv⟩
  | pack b c p q l r =>
    have eq {n} (p q : Plan n) : emit (.pack b c p q) = (do
      let x ← optional b p
      let y ← optional c q
      return Code.pair x y) := by
        cases z : b.live <;> cases w : c.live <;> simp [emit,optional,z,w]
    rw [eq] at h
    cases e : optional b p <;> cases w : optional c q <;> simp [e,w] at h
    subst a
    obtain ⟨u,eu,tu⟩ := opt l e (s := s) (k := k)
      (fun z i hi => ok i (by simp [Plan.reads,z,hi]))
    obtain ⟨v,ev,tv⟩ := opt r w (s := s) (k := k)
      (fun z i hi => ok i (by simp [Plan.reads,z,hi]))
    refine ⟨.pair u v,?_,.pair tu tv⟩
    rw [Plan.replace,eq,eu,ev]; rfl
  | split b c p q l r =>
    cases e : emit p <;> cases w : emit q <;> simp [emit,e,w] at h
    subst a
    obtain ⟨u,eu,tu⟩ := l e (s := s) (k := k) (fun i hi => ok i (by simp [Plan.reads,hi]))
    have co : Columns g d (k+2) q (Plan.raise (Plan.raise s)) := by
      intro i hi
      apply liftOne i
      rintro j rfl
      apply liftOne j
      rintro z rfl
      exact ok z (by simp [Plan.reads,hi])
    obtain ⟨v,ev,tv⟩ := r w co
    exact ⟨_,by simp [Plan.replace,emit,eu,ev],.split tu tv⟩

theorem weaken {p : Plan n} (h : emit p = some a) (ρ : Ren n m)
    (e : ∀ j, (ρ j).val = k+j.val) :
    ∃ c, emit (p.rename ρ) = some c ∧ ∀ r : List Value, r.length = k → T g (r ++ g) 0 a c := by
  have each (r : List Value) (hr : r.length = k) :
      ∃ c, emit (p.rename ρ) = some c ∧ T g (r ++ g) 0 a c := by
    rw [← Plan.varRename]
    apply transform h
    intro i _ z l θ et
    refine ⟨.slot (θ (ρ i)).val,rfl,?_⟩
    rw [et,e,Nat.zero_add]
    apply outer
    simp [Meaning.read,List.getElem?_append_right (show r.length ≤ k+i.val by omega),hr]
    exact .refl
  obtain ⟨c,hc,_⟩ := each (List.replicate k .absent) (by simp)
  refine ⟨c,hc,fun r hr => ?_⟩
  obtain ⟨v,hv,t⟩ := each r hr
  rw [hc] at hv; cases hv; exact t

theorem supplied {p : Plan m} (h : emit p = some a)
    (ev : Runs d a (read g i)) (l : live (read g i) = true) : Column g d 0 i p := by
  intro z k ρ e
  obtain ⟨c,hc,rel⟩ := weaken (g := d) h ρ e
  refine ⟨c,hc,?_⟩
  rw [Nat.zero_add]
  have left (r : List Value) (hr : r.length = k) : Runs (r ++ g) (.slot (k+i)) (read g i) := by
    rw [slot_iff]
    have eq : read (r ++ g) (k+i) = read g i := by
      simp [Meaning.read,List.getElem?_append_right (show r.length ≤ k+i by omega),hr]
    simp [eq,l]
  apply Template.leaf
  · intro r s hr hs
    obtain ⟨y,hy,_⟩ := simulate ev (rel s hs)
    exact ⟨fun _ => ⟨_,hy⟩,fun _ => ⟨_,left r hr⟩⟩
  · intro r s u v hr hs hu hv
    obtain ⟨y,hy,ry⟩ := simulate ev (rel s hs)
    rw [unique hu (left r hr),unique hv hy]
    exact ry

def Ready (g d : List Value) (p : Plan n) (s : Plan.Images n m) :=
  ∀ i, p.reads i = true → live (read g i.val) = true ∧
    ∃ c, emit (s i) = some c ∧ Runs d c (read g i.val)

theorem substitute {p : Plan n} {s : Plan.Images n m} (h : emit p = some a)
    (ok : Ready g d p s) :
    ∃ c, emit (p.replace s) = some c ∧
      (∀ x, Runs g a x → ∃ y, Runs d c y ∧ Same x y) ∧
      (∀ y, Runs d c y → ∃ x, Runs g a x ∧ Same y x) := by
  have cols : Columns g d 0 p s := by
    intro i hi
    obtain ⟨l,_,hc,ev⟩ := ok i hi
    exact supplied hc ev l
  obtain ⟨c,hc,r⟩ := transform h cols
  exact ⟨c,hc,fun _ u => simulate u r,fun _ v => simulate v (reverse r)⟩

end YutaRun.Binding
