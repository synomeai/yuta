import research.Closure.Separation
import research.Closure.Splice
import research.ResourceOrigin.Six
import research.StructuralOrigin.Transport
import research.StructuralOrigin.Rigidity
import research.StructuralOrigin.Local

namespace Yuta.ConnectionBasis
open Yuta.Term Yuta.Metatheory Yuta.Admission YutaUsage Closure Origin

/-!
An ordered connection carries a term, its input use vector and the paths
through the local port. The paths are evidence supplied before erasure,
not reconstructed from a reduct. UK-H67 gives the term projection and
UK-H70 the path projection. The visible call theorem characterizes acceptance. For all three root
rules, extract uses the original Admit derivation, including its branch
summary. This does not infer use policy or execution traces from syntax.
-/

structure Wire where
  term : Expr
  paths : Paths
  uses : Uses

abbrev State := Yuta.Metatheory.Sub × Uses

def attach (s : State) (w : Wire) : State :=
  (Yuta.Metatheory.Sub.put s.1 w.term, Cut.chargeArg w.uses (Origin.measure w.paths) s.2)

def connect (body : Expr) (ws : List Wire) (outer : Uses) : Expr × Uses :=
  let s := ws.foldl attach (.var,outer)
  (run s.1 body,s.2)

theorem spine (ws : List Wire) (xs : List Expr) (u : Uses) :
    (ws.foldl attach (Yuta.Metatheory.plug xs,u)).1 =
      Yuta.Metatheory.plug ((ws.map Wire.term).reverse ++ xs) := by
  induction ws generalizing xs u with
  | nil => rfl
  | cons w ws ih =>
    simp only [List.foldl_cons,attach,plugSnoc,ih,List.map_cons,List.reverse_cons,
      List.append_assoc,List.singleton_append]

theorem compute (body : Expr) (ws : List Wire) (u : Uses) :
    (connect body ws u).1 = splice body (ws.map Wire.term) := by
  have e : Yuta.Metatheory.plug [] = Expr.var := by funext i; simp [Yuta.Metatheory.plug]
  simp only [connect,← e,spine,List.append_nil,runPlug,splice]

abbrev History := Nat → Paths
def bill (p : History) : Uses := fun i => Origin.measure (p i)
def trace (ws : List Wire) (p : Wire → History) (q : History) :=
  ws.foldl (fun a w i => Origin.plug w.paths (p w i) ++ a i) q

theorem chargeBill (p : History) (w : Paths) (q : History) :
    Cut.chargeArg (bill p) (Origin.measure w) (bill q) =
      bill (fun i => Origin.plug w (p i) ++ q i) := by
  funext i
  simp only [Cut.chargeArg,bill,plus,times,appendD,plugD]

theorem resource (ws : List Wire) (p : Wire → History)
    (ok : ∀ w ∈ ws, w.uses = bill (p w)) (q : History) (s : Yuta.Metatheory.Sub) :
    (ws.foldl attach (s,bill q)).2 = bill (trace ws p q) := by
  induction ws generalizing s q with
  | nil => rfl
  | cons w ws ih =>
    have h : Cut.chargeArg w.uses (Origin.measure w.paths) (bill q) =
        bill (fun i => Origin.plug w.paths (p w i) ++ q i) := by
      rw [ok w (by simp),chargeBill]
    simp only [List.foldl_cons,attach,h]
    exact ih (fun v e => ok v (by simp [e])) _ _

/-- The ordered fields handle beta, split, and iota including recursive inputs. -/
theorem joint {t b ws} (h : Connect t b (List.map Wire.term ws))
    (p : Wire → History) (ok : ∀ w ∈ ws, w.uses = bill (p w)) (q : History) :
    Red t (connect b ws (bill q)).1 ∧
    (connect b ws (bill q)).2 = bill (trace ws p q) := by
  rw [compute,← Foundation.step_eq]
  exact ⟨connectStep h,resource ws p ok q .var⟩

/-- A canonical witness for an observed grade, not the original trace. -/
def sample (d : D) : Paths :=
  match d.get 0, d.get 1 with
  | .none, _ => []
  | .once, .none => [false]
  | .once, _ => [true]
  | .many, .none => [false,false]
  | .many, .once => [true,false]
  | .many, .many => [true,true]

theorem sampled (d : D) : Origin.measure (sample d) = d := by
  rcases casesD d with rfl|rfl|rfl|rfl|rfl|rfl <;>
    apply Grade.ext <;> intro i <;> rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl <;> rfl

def witness (w : Wire) (i : Nat) := sample (w.uses i)

theorem jointAuto {t b ws} (h : Connect t b (List.map Wire.term ws)) (u : Uses) :
    Red t (connect b ws u).1 ∧
    (connect b ws u).2 = bill (trace ws witness (sample ∘ u)) := by
  have e : bill (sample ∘ u) = u := funext fun _ => sampled _
  have j := joint h witness (fun _ _ => funext fun _ => (sampled _).symm) (sample ∘ u)
  rwa [e] at j

open Structural

def demand (s : Slot) : Paths :=
  let w := s.supply.toList
  if s.meter then w else w ++ w

theorem weight (m : Mode) : Origin.measure (demand (describe m)) = m.weight := by
  rcases m with _|_|(_|_|_|_) <;> apply Grade.ext <;> intro i <;>
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl <;> rfl

theorem fitting (m : Mode) (d : D) : Accept m (sample d) ↔ Fits m d := by
  rw [Structural.original,← fitsPaths,sampled]

/-- The chosen paths attain the greatest allowed grade in both channels. -/
theorem maximum (m : Mode) :
    Accept m (demand (describe m)) ∧
    ∀ w, Accept m w → ∀ i, rank ((Origin.measure w).get i) ≤
      rank ((Origin.measure (demand (describe m))).get i) := by
  rw [Structural.original,← fitsPaths,weight]
  refine ⟨?_,fun w h i => ?_⟩
  · exact fun i => ⟨YutaUsage.bounds m i, Nat.le_refl _⟩
  · rw [Structural.original,← fitsPaths] at h
    exact (h i).2

def acceptsCall (d : Fams) (s : Scope) (m : Mode) (a t x A : Expr) (cost : Uses) :=
  Yuta.Typing.Types d.sig s.ctx ((s.put m (s.at_ x)).at_ t) (s.at_ A) ∧
  Hand d.sig (mask s.ctx) ⟨m,s.at_ a⟩ ∧ Yuta.Typing.TypeOf d.sig s.ctx (s.at_ a) ∧
  Yuta.Typing.Types d.sig s.ctx (s.at_ x) (s.at_ a) ∧ Provide d.sig (mask s.ctx) m (s.at_ x) ∧
  (∃ w, Admit d s false a w) ∧
  (∃ v u, Admit d s (Carries m) x v ∧ Admit d (s.put m (s.at_ x)) true t u ∧
    Accept m (sample (u 0)) ∧
    (connect t [⟨x,demand (describe m),v⟩] (tail u)).2 = cost) ∧
  Yuta.Typing.Budget s.frame cost

theorem callExact (d : Fams) (s : Scope) (m : Mode) (k : Calls) (a t x A : Expr) (cost : Uses) :
    TermOK d s (Expr.app (.lam k m a t) x) A cost ↔ acceptsCall d s m a t x A cost := by
  have c := (Structural.carries m).trans (Origin.coeff m).2.symm
  have ext (v : Uses) (F : D → Uses → Uses) : Cut.Extends v F ↔ F = Cut.chargeArg v :=
    ⟨Cut.forced, fun e => e.symm ▸ Cut.extension v⟩
  simpa only [acceptance,Cut.call,Cut.Requirements,Cut.putArg,ext,exists_and_left,exists_eq_left,
    acceptsCall,exactAsk,exactGive,c,fitting,connect,List.foldl_cons,List.foldl_nil,attach,weight]
    using (Cut.visible (d := d) (s := s) (k := k) (b := m) (a := a) (t := t) (x := x)
      (A := A) (bill := cost))

/-! The observable distinction at each exposed position is a parameter.
Extension and retraction force all further arities once 0 vs 1 is settled. -/
abbrev Sensors := Atom → Rigidity.Test

def serves (T : Sensors) (d : Yuta.Typing.Sig) (t : Expr) (n : Nat) :=
  ∃ r, Star t r ∧ ∀ a ∈ edges d r, (T a).same 1 n

def readsMask (T : Sensors) (m : Mask) :=
  ∀ a, (T a).same 0 1 ↔ released m a = true

def sensors (m : Mask) : Sensors :=
  fun a => if released m a then Rigidity.blind else Rigidity.discrete

theorem reads (m : Mask) : readsMask (sensors m) m := by
  intro a
  cases e : released m a <;> simp [sensors,e,Rigidity.blind,Rigidity.discrete]

/-- Each sensor tests the same constraint as the structural usage rule. -/
theorem serves_iff {T : Sensors} {m : Mask} (h : readsMask T m)
    (d : Yuta.Typing.Sig) (t : Expr) (n : Nat) :
    serves T d t n ↔ Supports d m t n := by
  have test (a : Atom) : (T a).same 1 n ↔ balance (!(released m a)) 1 n := by
    rw [Rigidity.dichotomy,h,eq_comm (a := 1)]
    cases released m a <;> simp [balance]
  simp only [serves,Supports,Accounts,test]

theorem serveExact {T : Sensors} {m : Mask} (h : readsMask T m)
    (d : Yuta.Typing.Sig) (t : Expr) (n : Nat) :
    serves T d t n ↔ n = 1 ∨ Copyable d m t := by
  rw [serves_iff h,← exactCopy,Diagonal,supports,supports]
  simp

theorem discardCopy {T : Sensors} {m : Mask} (h : readsMask T m)
    (d : Yuta.Typing.Sig) (t : Expr) :
    (serves T d t 0 ↔ Copyable d m t) ∧
    (serves T d t 2 ↔ Copyable d m t) ∧
    ((∀ n, serves T d t n) ↔ Copyable d m t) := by
  simp only [serves_iff h,← exactCopy]
  exact ⟨(structural d m t).1,Iff.rfl,(structural d m t).2.symm⟩

/-- Fixing the nonvariable sensor to be rigid, even discard alone recovers
the variable mask. A single raw use cannot distinguish any two masks. -/
theorem recover (d : Yuta.Typing.Sig) (m n : Mask) :
    (∀ i, serves (sensors m) d (.var i) 0 ↔ serves (sensors n) d (.var i) 0) ↔ m = n := by
  simp only [(discardCopy (reads m) d _).1,(discardCopy (reads n) d _).1,
    ← exactCopy,variableTest]
  exact ⟨fun p => funext fun i => Bool.eq_iff_iff.mpr (p i),by rintro rfl i; rfl⟩

theorem slotLaw (m : Mode) :
    (∃ b, Accept m [b,b]) ↔ Carries m = true ∧ Accept m [] :=
  (copiesPath m).symm.trans (discards m)

/-! Observational completeness for a fixed interface. The value observer
is explicit. Port answers and oneLive jointly recover the whole grade. -/

theorem forced (f : Uses → D → Uses → Uses)
    (law : ∀ (p : History) (w : Paths) (q : History),
       f (bill p) (Origin.measure w) (bill q) =
         bill (fun i => Origin.plug w (p i) ++ q i)) : f = Cut.chargeArg := by
  funext v a u
  have represent (x : Uses) : bill (sample ∘ x) = x := funext fun _ => sampled _
  have h := law (sample ∘ v) (sample a) (sample ∘ u)
  rwa [← chargeBill,represent,represent,sampled] at h

def observe (R : Expr → Expr → Prop) (x y : Expr × Uses) :=
  R x.1 y.1 ∧ ∀ i,
   (∀ c p, allows p (Origin.Context.put c (sample (x.2 i))) ↔
            allows p (Origin.Context.put c (sample (y.2 i)))) ∧
   (oneLive (sample (x.2 i)) ↔ oneLive (sample (y.2 i)))

theorem complete (R : Expr → Expr → Prop) (x y : Expr × Uses) :
    observe R x y ↔ R x.1 y.1 ∧ x.2 = y.2 := by
  simp only [observe,refined,sampled,funext_iff]

theorem portGap :
    (∀ c p, allows p (Origin.Context.put c [true,false]) ↔
            allows p (Origin.Context.put c [true,true])) ∧
    oneLive [true,false] ∧ ¬ oneLive [true,true] := by
  refine ⟨?_,by unfold oneLive; decide,by unfold oneLive; decide⟩
  simp only [← permission]
  exact (contextual _ _).mpr rfl

/-- Observe an actual ordered connection with a supplied variable.
Both sensors obey extension and retraction; the reduct never changes. -/
theorem sameWire (d : Yuta.Typing.Sig) :
    let x := Expr.app (.lam .many (.pass .linear) (.univ 1) (.var 0)) (.var 0)
    let y := (connect (.var 0) [⟨.var 0,[true],delta 0⟩] Yuta.Metatheory.zero).1
    Red x y ∧ (∀ n, serves (sensors (fun _ => true)) d y n) ∧
      (∀ n, serves (sensors (fun _ => false)) d y n ↔ n = 1) := by
  intro x y
  have e : y = .var 0 := by simp only [y,connect,runVar]; rfl
  refine ⟨(jointAuto (t := x) (b := .var 0)
    (ws := [⟨.var 0,[true],delta 0⟩]) .fn Yuta.Metatheory.zero).1,?_⟩
  rw [e]
  simp only [serveExact (reads _),← exactCopy,variableTest]
  simp

/-- Without retraction even congruence for both addition and scaling
admits copying without discard. -/
theorem independent :
    ∃ R : Nat → Nat → Prop, Equivalence R ∧
      (∀ x y z, R x y → R (x+z) (y+z) ∧ R (x*z) (y*z)) ∧ R 1 2 ∧ ¬ R 1 0 :=
  ⟨_,Rigidity.noRetract⟩

/-- UK-H67's algebraic requirements and all path experiments impose
exactly the same constraint on how an argument is charged. -/
theorem characterize (f : Uses → D → Uses → Uses) :
    (∀ v, Cut.Extends v (f v)) ↔
    ∀ (p : History) (w : Paths) (q : History),
       f (bill p) (Origin.measure w) (bill q) =
         bill (fun i => Origin.plug w (p i) ++ q i) := by
  constructor
  · intro h p w q
    rw [Cut.forced (h _),chargeBill]
  · intro h
    rw [forced _ h]
    exact Cut.extension


/-- The structural part of a call can be checked with zero-client tests
on the parameter type and on the actual argument, at distinct triggers. -/
theorem gates (d : Yuta.Typing.Sig) (g : Ctx) (m : Mode) (a x : Expr) :
    (Asks d g ⟨m,a⟩ ∧ Gives d g m x) ↔
      ((Carries m = true ∧ Accept m [] → serves (sensors (mask g)) d a 0) ∧
       (m = .copied → serves (sensors (mask g)) d x 0)) := by
  rw [← exactAsk,← exactGive,hand,Provide,← discards,
    (discardCopy (reads _) d a).1,(discardCopy (reads _) d x).1,
    ← exactCopy,← exactCopy]

-- Executable smoke checks: same input slot, one erased and one visible
-- route versus two visible routes. Only the latter has two runtime uses.
private def probe (b : Bool) : Uses :=
  (connect (.var 0) [⟨.univ 0,[true],delta 0⟩,⟨.univ 1,[b],delta 0⟩] Yuta.Metatheory.zero).2

#guard ((probe false 0).get 0 == .many) && ((probe false 0).get 1 == .once)
#guard ((probe true 0).get 0 == .many) && ((probe true 0).get 1 == .many)

/-! Recover witnesses directly from the pre-erasure derivation.
Recursive results are computed positions, not additional external inputs.
All branch charges are already contained in the kernel's spent ps. -/

def port (m : Mode) (x : Expr) (v : Uses) : Wire := ⟨x,demand (describe m),v⟩

theorem portCost (s : State) (m : Mode) (x : Expr) (v : Uses) :
    (attach s (port m x v)).2 = plus (times m.weight v) s.2 := by
  simp only [attach,port,weight,Cut.chargeArg]

theorem reorder (u v w : Uses) : plus v (plus u w) = plus (plus u v) w := by
  rw [← plusAssoc,plusComm v u]

def expand (key : String) (p : Routes) (m : Expr) (bs : List Expr)
    (w : Wire) (r : Bool) : List Wire :=
  if r then [w,⟨.elim key p m bs w.term,[],Yuta.Metatheory.zero⟩] else [w]

/-- Each charged input has a usage derivation and meets its structural
obligation. Only a recursive elimination may enter as an internal result. -/
inductive Source (D : Fams) (S : Scope) (live : Bool) : Wire → Prop where
  | field {m x v} : Admit D S (live && Mode.consumes m) x v →
      Gives D.sig S.ctx m (S.at_ x) → Source D S live (port m x v)
  | recResult {key p m bs x} :
      Source D S live ⟨.elim key p m bs x,[],Yuta.Metatheory.zero⟩

theorem fields {D : Fams} {S : Scope} {live ms xs u}
    (h : Hands D S live ms xs u) (key : String) (p : Routes) (m : Expr)
    (bs : List Expr) (bits : List Bool) (len : bits.length = xs.length) :
    ∃ ws : List Wire, ws.map Wire.term = inputs key p m bs xs bits ∧
      (∀ w ∈ ws, Source D S live w) ∧ ∀ s : State, (ws.foldl attach s).2 = plus u s.2 := by
  induction ms generalizing xs u bits with
  | nil =>
    cases h
    refine ⟨[],rfl,by simp,fun s => ?_⟩
    funext i
    exact (Rig.za _).symm
  | cons mode ms ih =>
    cases h with
    | useCons arg give rest =>
      rename_i x v ys z
      cases bits with
      | nil => simp at len
      | cons r rs =>
        obtain ⟨ws,eq,src,cost⟩ := ih rest rs (by simpa using len)
        refine ⟨expand key p m bs (port mode x v) r ++ ws,?_,?_,fun s => ?_⟩
        · cases r <;> simp [expand,port,inputs] at eq ⊢ <;> exact eq
        · intro w mem
          rcases List.mem_append.mp mem with h|h
          · cases r <;> simp [expand] at h
            · subst w; exact .field arg give
            · rcases h with rfl|rfl
              · exact .field arg give
              · exact .recResult
          · exact src w h
        · rw [List.foldl_append,cost]
          have e : ((expand key p m bs (port mode x v) r).foldl attach s).2 =
              plus (times mode.weight v) s.2 := by
            cases r
            · exact portCost s mode x v
            · change plus (times 0 Yuta.Metatheory.zero) (attach s (port mode x v)).2 = _
              rw [portCost]
              funext i
              simp [plus,times,Rig.zm,Rig.za]
          rw [e,reorder]

inductive Outer (D : Fams) (S : Scope) (live : Bool) : Expr → Uses → Prop where
  | fn {k m a t x u} : Admit D (S.put m (S.at_ x)) live t u →
      Outer D S live (.app (.lam k m a t) x) (tail u)
  | pair {ann x y mot t b c a r u} :
      Admit D ((S.bind ⟨b,a⟩).bind ⟨c,r⟩) live t u →
      Outer D S live (.split (.pack ann x y) mot t) (tail (tail u))
  | family {key p m bs j xs ps f} : D.sig.find key = some f →
      Branches D S live f.params key (f.shape.rows.zipIdx.zip (p.zip bs)) ps →
      Outer D S live (.elim key p m bs (.intro key j xs)) (spent ps)

/-- No resource witness required from the caller. Each case uses the
original external costs: the body tail, the double tail, or spent branches. -/
theorem extract {D : Fams} {S : Scope} {live t u b xs}
    (c : Connect t b xs) (a : Admit D S live t u) :
    ∃ (ws : List Wire) (outer : Uses), ws.map Wire.term = xs ∧
      (∀ w ∈ ws, Source D S live w) ∧ Outer D S live t outer ∧
      (connect b ws outer).2 = u ∧ Red t (connect b ws outer).1 := by
  suffices ∃ (ws : List Wire) (outer : Uses), ws.map Wire.term = xs ∧
      (∀ w ∈ ws, Source D S live w) ∧ Outer D S live t outer ∧
      (ws.foldl attach (.var,outer)).2 = u by
    obtain ⟨ws,q,rfl,src,bound,h⟩ := this
    exact ⟨ws,q,rfl,src,bound,h,(jointAuto c q).1⟩
  cases c with
  | @fn k m ann body x =>
    cases a with
    | useApp h => cases h
    | useRedex a1 a2 a3 a4 a5 val bod a6 =>
      rename_i l w v u
      exact ⟨[port m x v],tail u,rfl,by simp; exact .field val a4,.fn bod,portCost (.var,tail u) m x v⟩
  | @pair ann x y mot body =>
    cases a with
    | useSplit s1 s2 pair s3 bod s4 =>
      rename_i bodyUse
      cases pair with
      | usePack p1 p2 l r p3 p4 =>
        rename_i left right lty rty w u v
        refine ⟨[port left x u,port right y v],tail (tail bodyUse),rfl,?_,.pair bod,?_⟩
        · simp only [List.mem_cons,List.not_mem_nil,or_false]
          rintro w (rfl|rfl)
          · exact .field l p3
          · exact .field r p4
        simp only [List.foldl_cons,List.foldl_nil,portCost,reorder]
  | @family bs j arm p bits key m xs branch route len =>
    cases a with
    | useElim found _ _ _ scrut branches =>
      cases scrut with
      | useIntro _ _ args _ =>
        obtain ⟨ws,e,src,h⟩ := fields args key p m bs bits len
        exact ⟨ws,spent _,e,src,.family found branches,h _⟩

namespace Gap
open Separation (d s drop cost)

/-- For the same typed input, neither the connection payload, nor all
path tests, nor the reduced result determine the copied-slot obligation. -/
theorem mark :
    Built d [Separation.input] ∧
    (∀ w, Accept .index w ↔ Accept .copied w) ∧
    (∀ m : Mode, Connect (drop m) (.univ 0) [.var 0] ∧
      Red (drop m) (.univ 0)) ∧
    cost .index = cost .copied ∧
    TermOK d s (drop .index) (.univ 1) (cost .index) ∧
    ¬ ∃ u, TermOK d s (drop .copied) (.univ 1) u := by
  refine ⟨Separation.formed,fun _ => Iff.rfl,fun m => ⟨.fn,?_⟩,rfl,
    acceptance.mp (Separation.paid .index (by decide) (by decide)),?_⟩
  · have j := sound (Separation.sameStep m)
    change Foundation.Step _ _ at j
    rwa [Foundation.step_eq] at j
  · rintro ⟨u,j⟩
    have k := (Cut.visible.mp (acceptance.mpr j)).2.2.2.2.1 rfl
    have v : s.at_ (.var 0) = .var 0 := by rfl
    rw [v,← exactCopy,variableTest] at k
    cases k

end Gap
end Yuta.ConnectionBasis
