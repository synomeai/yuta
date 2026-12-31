import Branch
import TreeShape

/-! Synthesize one residual branch per constructor. The driver and its
proof are independent of the family name, tag order and number of rows. -/
namespace AutoRegion.Cut
open Surface.Machine Yuta.Term Yuta.Metatheory Fusion Deforest

def strip : Nat → Code → Option Code
  | 0,b => some b
  | n+1,.fn (.fn b) => strip n b
  | _,_ => none

theorem stripOK {n a b} (h : strip n a = some b) : a = nest n b := by
  induction n generalizing a with
  | zero => exact Option.some.inj h
  | succ n ih =>
    cases a <;> try contradiction
    rename_i a
    cases a <;> try contradiction
    rename_i a
    rw [ih (a := a) (by simpa [strip] using h)]; rfl

def checkRefs : Nat → List Code → Bool
  | 0,[] => true
  | n+1,.slot i::xs => i == n*2 && checkRefs n xs
  | _,_ => false

theorem refsOK {n xs} (h : checkRefs n xs = true) : xs = refs n := by
  induction n generalizing xs with
  | zero => cases xs <;> simp_all [checkRefs,refs]
  | succ n ih =>
    cases xs <;> try contradiction
    rename_i x xs
    cases x <;> try contradiction
    simp [checkRefs] at h
    simp [refs,h.1,ih h.2]

def forks (d l j : Nat) (ps qs : List Bool) (a b : Code) : Option Code := do
  if ps = List.replicate ps.length true ∧ qs = ps then
    let .node _ tag xs ← strip ps.length a | none
    let body ← strip ps.length b
    if tag = j ∧ checkRefs ps.length xs then
      return nest ps.length (← move (under ps.length (baseSlots l)) d body)
    else none
  else none

def Correct (i l j : Nat) (ps qs : List Bool) (a b c : Code) :=
  ∀ (g : List Value) v y w, Law (v::g.drop (i+1)) (y::g.drop (l+1)) (w::g) j ps qs a b c

theorem forksOK {d l j ps qs a b c} (i) (p : forks d l j ps qs a b = some c) :
    Correct i l j ps qs a b c := by
  unfold forks at p
  split at p <;> try contradiction
  rename_i cond
  simp [Option.bind_eq_some_iff] at p
  obtain ⟨out,e,p⟩ := p
  cases out <;> try contradiction
  rename_i k tag xs
  simp [Option.bind_eq_some_iff] at p
  obtain ⟨body,h,⟨rfl,refsEq⟩,f,ren,rfl⟩ := p
  rw [stripOK e,stripOK h,refsOK refsEq]
  intro g v y w
  have law := forkLaw (j := tag) (k := k) (v::g.drop (i+1)) (baseFits g l y w) ren
  rw [← cond.1] at law
  rw [cond.2]
  exact law

def combine (d i l j : Nat) (ps qs : List Bool) (a b : Code) : Option Code := do
  match ps,qs,a,b with
  | [false],[false],.fn (.node _ t [f]),.fn u =>
    if t = j then return .fn (bindHead (← move (oneSlots i) d f) (← move (useSlots l) d u))
    else none
  | [false,true],[false,r],.fn (.fn (.fn (.node _ t [f,.slot 0]))),.fn (.fn u) =>
    let body ← if r then match u with | .fn z => some z | _ => none else some u
    if t = j then
      return stepArm r (bindHead (← move (mapSlots i r) d f)
        (← move (if r then foldSlots l else firstSlots l) d body))
    else none
  | _,_,_,_ => forks d l j ps qs a b

theorem combineOK {d i l j ps qs a b c} (p : combine d i l j ps qs a b = some c) :
    Correct i l j ps qs a b c := by
  unfold combine at p
  split at p
  · simp [Option.bind_eq_some_iff] at p
    obtain ⟨rfl,_,mf,_,mb,rfl⟩ := p
    exact fun g v y w => leafLaw g v y w mf mb
  · rename_i r _ _ _ u
    cases r
    · simp [Option.bind_eq_some_iff] at p
      obtain ⟨rfl,_,mf,_,mb,rfl⟩ := p
      exact fun g v y w => limbLaw (recurs := false) g v y w mf mb
    · cases u <;> try contradiction
      simp [Option.bind_eq_some_iff] at p
      obtain ⟨rfl,_,mf,_,mb,rfl⟩ := p
      exact fun g v y w => limbLaw (recurs := true) g v y w mf mb
  · exact forksOK _ p

def rows (d i l : Nat) : Nat → Routes → Routes → List Code → List Code → Option (List Code)
  | _,[],[],[],[] => some []
  | j,p::ps,q::qs,a::as,b::bs => do
    return (← combine d i l j p q a b)::(← rows d i l (j+1) ps qs as bs)
  | _,_,_,_,_ => none

theorem rowsOK {d i l j ps qs as bs cs} (e : rows d i l j ps qs as bs = some cs)
    (k : Nat) {p} (pick : ps[k]? = some p) :
    ∃ q a b c, qs[k]? = some q ∧ as[k]? = some a ∧ bs[k]? = some b ∧
      cs[k]? = some c ∧ Correct i l (j+k) p q a b c := by
  induction ps generalizing j qs as bs cs k with
  | nil => simp at pick
  | cons t ps ih =>
    cases qs <;> cases as <;> cases bs <;> try contradiction
    simp [rows,Option.bind_eq_some_iff] at e
    obtain ⟨_,m,_,s,rfl⟩ := e
    cases k with
    | zero =>
      simp at pick; subst p
      exact ⟨_,_,_,_,rfl,rfl,rfl,rfl,combineOK m⟩
    | succ k =>
      simpa only [Nat.add_right_comm j 1 k,Nat.add_succ,List.getElem?_cons_succ]
        using ih s k pick

def candidate (d : Nat) (tab : Cross.Table) : Nat → Code → Option Code
  | 1,.fn (.call (.slot (l+1)) (.call (.slot (i+1)) (.slot 0))) => do
    let .fn (.elim ps as (.slot 0)) ← tab[i]?.join | none
    let .fn (.elim qs bs (.slot 0)) ← tab[l]?.join | none
    return .fn (.elim qs (← rows d i l 0 ps qs as bs) (.slot 0))
  | _,_ => none

def Subject (tab : Cross.Table) (c : Code) (x : Value) :=
  ∀ i l ps as, c = pipe i l → tab[i]? = some (some (.fn (.elim ps as (.slot 0)))) → Tree ps x

theorem loopAt (n g ps as x) :
    evalAt (n+2) (x::g) (.elim ps as (.slot 0)) = dispatchAt (n+1) (x::g) ps as x := by
  simp only [evalAt,evalWith.eq_def strict (n+2),evalWith.eq_def strict (n+1),Code.layer,lookupSlot,List.getElem?_cons_zero,
    Option.getD_some,pure_bind]

theorem pipeRule {tab g i l ps qs as bs cs d x} (s : Chain.Frames tab g)
    (prod : tab[i]? = some (some (.fn (.elim ps as (.slot 0)))))
    (cons : tab[l]? = some (some (.fn (.elim qs bs (.slot 0)))))
    (e : rows d i l 0 ps qs as bs = some cs) (tree : Tree ps x) (n) :
    Keeps (invoke n g [x] (pipe i l)) (invoke n g [x] (.fn (.elim qs cs (.slot 0)))) := by
  intro v ev
  match n with
  | 0 => contradiction
  | 1 | 2 | 3 => simp [pipe,Chain.enterOne,evalAt,evalWith,Code.layer,lookupSlot,Eval.binary,Eval.beta,
      bindOK,lexical s i _ prod,enter] at ev
  | n+4 =>
    rw [pipe,Chain.enterOne] at ev
    simp only [evalAt,evalWith.eq_def strict (n+4),evalWith.eq_def strict (n+3) (x::g),evalWith.eq_def strict (n+2) (x::g),
      Code.layer,lookupSlot,Eval.binary,Eval.beta,List.getElem?_cons_succ,List.getElem?_cons_zero,
      lexical s i _ prod,lexical s l _ cons,
      Option.getD_some,pure_bind,enter,bindOK] at ev
    obtain ⟨ys,build,consume⟩ := ev
    rw [← evalAt,loopAt] at build consume
    rw [Chain.enterOne,loopAt]
    have laws : Laws (x::g.drop (i+1)) (ys::g.drop (l+1)) (x::g) ps qs as bs cs := by
      intro j bits pick
      obtain ⟨q,a,b,c,hq,ha,hb,hc,ok⟩ := rowsOK e j pick
      rw [Nat.zero_add] at ok
      exact ⟨_,_,_,_,hq,ha,hb,hc,ok _ _ _ _⟩
    exact through laws tree (n+2) v (bindOK.mpr ⟨ys,(evalNext _).2 _ _ _ _ _ build,consume⟩)

theorem candidateSafe {tab g d c out} (s : Chain.Frames tab g)
    (p : candidate d tab 1 c = some out) {x} (sp : Subject tab c x) (n) :
    Keeps (invoke n g [x] c) (invoke n g [x] out) := by
  unfold candidate at p
  split at p <;> try contradiction
  simp [Option.bind_eq_some_iff] at p
  obtain ⟨a,ha,p⟩ := p
  split at p <;> try contradiction
  simp [Option.bind_eq_some_iff] at p
  obtain ⟨b,hb,p⟩ := p
  split at p <;> try contradiction
  simp [Option.bind_eq_some_iff] at p
  obtain ⟨cs,h,rfl⟩ := p
  exact pipeRule s (Option.join_eq_some_iff.mp ha) (Option.join_eq_some_iff.mp hb) h
    (sp _ _ _ _ rfl (Option.join_eq_some_iff.mp ha)) n

-- Eliminate the tree-shaped input premise at a checked producer call.
theorem typedCandidate {D : Yuta.Admission.Fams} {ctx k ps motive arms f params}
    (sig : Yuta.Typing.Tidy D.sig) (e : Yuta.Typing.Elimination D.sig ctx k ps motive arms f params)
    {x t indices} (h : Holds D true x t) (ty : Yuta.Typing.Types D.sig [] t (.fam k indices))
    {tab g d i l as out} (s : Chain.Frames tab g)
    (prod : tab[i]? = some (some (.fn (.elim ps as (.slot 0)))))
    (p : candidate d tab 1 (pipe i l) = some out) (n) :
    Keeps (invoke n g [x] (pipe i l)) (invoke n g [x] out) := by
  refine candidateSafe s p ?_ n
  intro j m routes bs eq atSlot
  simp [pipe] at eq
  obtain ⟨rfl,rfl⟩ := eq
  rw [prod] at atSlot
  simp at atSlot
  obtain ⟨rfl,rfl⟩ := atSlot
  exact treeShape sig e.found (routesOfElimination e) h ty

-- Chain handles beta exposure, Cross and Fusion handle known constructors.
-- A failed open-row proof never authorizes erasure.
def prepare (d t : Nat) (tab : Cross.Table) (arity : Nat) (c : Code) :=
  match candidate t tab arity c with
  | some out => out
  | none => Chain.prepare d t tab arity c

def Input (t : Nat) (tab : Cross.Table) (xs : List Value) (c : Code) :=
  ∀ out, candidate t tab xs.length c = some out → ∃ x, xs = [x] ∧ Subject tab c x

theorem prepare_safe {tab g t xs c} (lk : Chain.Frames tab g) (ok : Input t tab xs c)
    (d n v) (ev : invoke n g xs c = .ok v) :
    ∃ m, invoke m g xs (prepare d t tab xs.length c) = .ok v := by
  unfold prepare
  cases p : candidate t tab xs.length c with
  | none => exact Chain.prepare_safe lk d t n xs c v ev
  | some out =>
    obtain ⟨x,rfl,sp⟩ := ok out p
    exact ⟨n,candidateSafe lk p sp n v ev⟩

theorem agree {tab g t xs c} (lk : Chain.Frames tab g) (ok : Input t tab xs c)
    (d n m) :
    Agree (invoke n g xs c) (invoke m g xs (prepare d t tab xs.length c)) := by
  intro v w ev ew
  obtain ⟨k,r⟩ := prepare_safe lk ok d n v ev
  exact Except.ok.inj ((invokeMore (Nat.le_max_left _ m) _ _ _ _ r).symm.trans
    (invokeMore (Nat.le_max_right k _) _ _ _ _ ew))

#print axioms through
#print axioms combineOK
#print axioms candidateSafe
#print axioms typedCandidate
#print axioms prepare_safe
#print axioms agree
end AutoRegion.Cut
