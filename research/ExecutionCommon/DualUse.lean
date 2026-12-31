import DirectResult

/-! Two observations of one derivation. The first component is the original
sparse source bill. The second is a graded representative: only its support
is observed. Its indices are those of the placed context. Never subtract
the latter directly from a source bill in a different context.
Use the reference checkout and dependencies of DirectResult. -/
namespace DualUse
open UK2 OneContext Yuta.Memory DirectResult
open UK3 ResultSub ReadSub
theorem composition {s g t z u} (c : DirectResult.Source s g t)
    (p : Yuta.Memory.Paid (Param.flat s) g t z u) (q : Need) :
    let r := full Frag.uses (c.gen id)
    (ResultComposition.plug (need z) q).ask true =
      supp (plus (Usage.replaceTop (unitUses r) (unitUses (q.ask true)))
                 (times (unitUses q.use 0) (unitUses (fromHead t r)))) := by
  have a := atSource c p
  have e : fromHead t (full Frag.uses (c.gen id)) = (need z).ask false :=
    (head_rule c p).symm.trans a.2.2.1
  exact ResultComposition.graded _ _ _ _ _ _ _
    ((sectionSupp _).trans a.2.1) ((sectionSupp _).trans e) (sectionSupp _) (sectionSupp _)
#print axioms composition

open M1.Total (Rule yields)
open YutaUsage (Mode)

abbrev Bill := Sparse × Uses
def den (x : Bill) : Uses := x.1.den
abbrev Both (p : Rule Uses) := Via den p
abbrev Good2 (D : Fams) (S : Scope) (t : Expr) :=
  Shared.Good D S t ⟨Bill,den⟩

variable {p q : Rule Uses} {D : Fams} {S : Scope} {t : Expr}

def forget (x : Both p) : Via Sparse.den p :=
  ⟨x.run.map Prod.fst,fun u => by rw [Option.map_map]; exact x.iff_run u⟩

-- A single pair of existing Via.seq calls. Only the old sparse arithmetic
-- is accountable to the kernel; the result equation is proved separately.
def seq2 (x : Both p) (y : Both q) (op : Uses → Uses → Uses)
    (bill : Sparse → Sparse → Sparse)
    (law : ∀ a b, (bill a b).den = op a.den b.den)
    (ret : Uses → Uses → Uses) :
    Both (p >>>= fun u => q >>>= fun v => yields (op u v)) :=
  Via.seq x fun a u hu => Via.seq y fun b v hv =>
    Via.done (x := op u v) (bill a.1 b.1,ret a.2 b.2) (by
      subst u v; exact law _ _)

theorem seq2_run (x : Both p) (y : Both q) (op bill law ret) :
    (seq2 x y op bill law ret).run =
      x.run.bind fun a => y.run.map fun b => (bill a.1 b.1,ret a.2 b.2) := by
  change (x.run.bind fun a => y.run.bind fun b => some _) = _
  cases x.run <;> cases y.run <;> rfl

theorem projection (x : Both p) (y : Both q) (op bill law ret) :
    (forget (seq2 x y op bill law ret)).run =
      (forget x).run.bind fun a => (forget y).run.map (bill a) := by
  simp only [forget,seq2_run]
  cases x.run <;> cases y.run <;> rfl

-- Good.out is already placed. The component for a variable is discarded
-- exactly when this operand is opened by an elimination.
def inside (e : Expr) (r : Uses) : Uses := if variableHead e then UK3.zero else r

def application (e : Expr) (b : Mode) (f : Both p) (x : Both q) :=
  seq2 f x (fun u v => plus u (times b.weight v))
    (fun a w => a.add (w.times b.weight))
    (by intros; simp only [Sparse.denAdd,Sparse.denTimes])
    (fun r s => plus (inside e r) (times b.weight s))

def split (e : Expr) (x : Both p) (body : Both q) :=
  seq2 x body (fun u v => plus u (tail (tail v)))
    (fun a w => a.add w.tail.tail)
    (by intros; simp only [Sparse.denAdd,Sparse.denTail])
    (fun r s => plus (inside e r) (tail (tail s)))

def inputs (b : Mode) (x : Both p) (xs : Both q) :=
  seq2 x xs (fun u v => plus (times b.weight u) v)
    (fun a w => (a.times b.weight).add w)
    (by intros; simp only [Sparse.denAdd,Sparse.denTimes])
    (fun r s => plus (times b.weight r) s)

-- After the existing head premise selects b. We do not replace the
-- typing, budget, givesAt or Fits guards with these local combinations.
def appAt {f x : Expr} (fn : Good2 D S f) (arg : Good2 D S x) (b : Mode) (live : Bool) :=
  application fn.out b (fn.use live) (arg.use (live && b.consumes))

theorem weight (b : Mode) (u : Uses) :
    supp (times b.weight u) = if b.live then supp u else ReadSub.zero := by
  funext i
  change present (b.weight.get 1 * (u i).get 1) = _
  split <;> rename_i hit <;> try change _ = present ((u i).get 1)
  all_goals cases b with
  | pass m => cases m <;> first | contradiction | (cases (u i).get 1 <;> rfl)
  | _ => first | contradiction | (cases (u i).get 1 <;> rfl)

-- Adapt arbitrary subderivations at a boundary using the existing visit.
-- This provides seeds for seq2 without evaluating a source term twice.
def ofVisit (v : WalkWith.Visit D S t)
    (env : WalkWith.Bindings DirectResult.Source D.sig S) : Good2 D S t :=
  ⟨v.good.out,v.good.eq,v.good.ty,v.good.typed,v.good.formed,fun live =>
    let a := (ViaReturn.result v DirectResult.target env).use live
    ⟨a.run.map (fun z => (z.1,unitUses (full Frag.uses ((z.2 ()).gen id)))),
      fun u => by rw [Option.map_map]; exact a.iff_run u⟩⟩

theorem unchanged (v : WalkWith.Visit D S t)
    (env : WalkWith.Bindings DirectResult.Source D.sig S) (live : Bool) :
    (forget ((ofVisit v env).use live)).run = (v.good.use live).run := by
  simp only [forget,ofVisit,Option.map_map]
  exact useProjection v env live

theorem seed (v : WalkWith.Visit D S t)
    (env : WalkWith.Bindings DirectResult.Source D.sig S) {live cost r z u}
    (hit : ((ofVisit v env).use live).run = some (cost,r))
    (p : Yuta.Memory.Paid (Param.flat D.sig) S.ctx (S.at_ t) z u) :
    supp r = (need z).ask true ∧ UseSplit.Part u (supp r) := by
  obtain ⟨⟨s,c⟩,_,eq⟩ := Option.map_eq_some_iff.mp hit
  cases eq
  rw [sectionSupp]
  have a := atSource (c ()) p
  exact ⟨a.2.1,a.2.2.2.2.1⟩

-- All these support equations are independent of the choice of grades.
theorem inside_ok {d g t z u r} (p : Yuta.Memory.Paid d g t z u)
    (h : supp r = (need z).ask true) :
    supp (inside t r) = (need z).ask false := by
  cases p.tree <;> first | exact h | rfl

theorem app_result {d g f z u r s} (p : Yuta.Memory.Paid d g f z u)
    (h : supp r = (need z).ask true) (b : Mode) (s' : ReadSub.Mask)
    (a : supp s = s') :
    supp (plus (inside f r) (times b.weight s)) =
      both ((need z).ask false) (if b.live then s' else ReadSub.zero) := by
  rw [ResultSub.add,inside_ok p h,weight,a]

theorem split_result {d g x z u r s} (p : Yuta.Memory.Paid d g x z u)
    (h : supp r = (need z).ask true) (b c : Mode) (body : Tree)
    (a : supp s = (need body).ask true) :
    supp (plus (inside x r) (tail (tail s))) =
      (need (.split b c z body)).ask true := by
  rw [ResultSub.add,inside_ok p h]
  exact ReadSub.combine rfl (congrArg (fun m => ReadSub.bind m 2) a)

theorem inputs_result (b : Mode) (r s : Uses) :
    supp (plus (times b.weight r) s) =
      if b.live then both (supp r) (supp s) else supp s := by
  rw [ResultSub.add,weight]
  cases b.live <;> rfl

-- Exact for all grades, including many: use an exact placed read row for
-- closure captures and branches. A source bill alone is only a bound.
def capture (reads : Uses) := tail reads
def branch (x : Expr) (r methods : Uses) := plus (inside x r) methods

theorem capture_result (k b a e) (body : Tree) (r : Uses) (h : supp r = body.reads) :
    supp (capture r) = (need (.fn k b a e body)).ask true := by
  exact congrArg (fun m => ReadSub.bind m 1) (h.trans (ReadSub.usage body).symm)

theorem branch_result {d g x z u r} (p : Yuta.Memory.Paid d g x z u)
    (h : supp r = (need z).ask true) (k : String) (methods : Methods)
    (s : Uses) (a : supp s = methods.reads) :
    supp (branch x r s) = (need (.dispatch k z methods)).ask true := by
  rw [branch,ResultSub.add,inside_ok p h,a,← ReadSub.usesArms]
  rfl

-- Keep the original head witness and Gives check. Via.piR in the reference
-- kernel is specialized to Sparse, so instantiate its generic Via.ask here.
open Param
open M1.Total (Real viaPi reject)
def pi2 {p' : Rule Expr} (a : Real p') {f : Mode → Rule Uses}
    (b : ∀ x, Both (f x)) : Both (viaPi p' f) := by
  unfold viaPi
  refine Via.ask a ?_
  intro x
  cases x <;> first | exact b _ | exact Via.impossible (by simp [reject])

def checkedApp {f x : Expr} (ok : Ready D.sig) (w : Param.Formed D.sig S.ctx)
    (no : IsLambda f = false) (fn : Good2 D S f) (arg : Good2 D S x)
    (head : Real (Head D.sig S.ctx fn.out)) (live : Bool) :
    Both (Admit D S live (.app f x)) :=
  Via.recast (pi2 head fun b =>
    Via.guardR (givesAt ok w b arg.eq ⟨_,arg.typed⟩) fun _ => appAt fn arg b live) (by
    intro z
    constructor
    · intro h
      obtain ⟨k,b,a,e,⟨_,j,_⟩,g,u,p,v,q,r⟩ := M1.Total.viaPi_inv h
      unfold yields at r; subst r
      exact .app no (fn.eq ▸ j) p q g
    · intro h
      cases h with
      | redex => cases no
      | app _ j p q g =>
        obtain ⟨_,_,hd⟩ := headPi ok w fn.typed fn.formed (fn.eq ▸ j)
        exact ⟨_,hd,g,_,p,_,q,rfl⟩)

-- The returned grades are independent of admission. Equality is on the
-- denotation of the bill (sparse encodings need not be unique).
theorem sameBill {r : Rule Uses} (x : Both r) (old : Via Sparse.den r) :
    x.run.map den = old.run.map Sparse.den := by
  have h (u) := (x.iff_run u).trans (old.iff_run u).symm
  cases e : x.run.map den with
  | some u => exact ((h u).mp e).symm
  | none =>
    cases k : old.run.map Sparse.den with
    | none => rfl
    | some u => cases e.symm.trans ((h u).mpr k)

theorem appAt_result {f x : Expr} (fn : Good2 D S f) (arg : Good2 D S x)
    (b : Mode) (live : Bool) {a w r s d g z u}
    (hf : (fn.use live).run = some (a,r))
    (hx : (arg.use (live && b.consumes)).run = some (w,s))
    (pf : Yuta.Memory.Paid d g fn.out z u)
    (hr : supp r = (need z).ask true) :
    ((appAt fn arg b live).run.map fun y => (y.1,supp y.2)) =
      some (a.add (w.times b.weight),
        both ((need z).ask false) (if b.live then supp s else ReadSub.zero)) := by
  rw [appAt,application,seq2_run,hf,hx]
  exact congrArg (fun m => some (a.add (w.times b.weight),m))
    (app_result pf hr b _ rfl)

-- Compose the two second components. Only the live grade at the bound
-- slot is read from the body's *placed* bill. No extra query is stored.
def substitute (e : Expr) (r s u : Uses) :=
  plus (Usage.replaceTop r s) (times (u 0) (inside e r))

theorem substitute_bit (e : Expr) (r s u : Uses) (i : Nat) :
    supp (substitute e r s u) i =
      ((supp s 0 && supp r i) || supp s (i+1) ||
        (supp u 0 && supp (inside e r) i)) := by
  rw [substitute,ResultSub.add,ResultSub.subst]
  unfold both
  congr 1
  change present ((u 0).get 1 * (inside e r i).get 1) =
    (present ((u 0).get 1) && present ((inside e r i).get 1))
  cases (u 0).get 1 <;> cases (inside e r i).get 1 <;> rfl

theorem read_bound {d g t z u} (p : Yuta.Memory.Paid d g t z u) (i : Nat) :
    ((need z).use i = true → supp u i = true) ∧
    (supp u i ≠ (need z).use i → (u i).get 1 = .many) := by
  rw [ReadSub.usage]
  have h := p.tracks i
  unfold Tracks at h
  unfold supp
  cases w : (u i).get 1 with
  | none => rw [h.1 w]; simp [present]
  | once => rw [h.2 w]; simp [present]
  | many => simp [present]

-- Any false positive must be a many at the head, and a surviving
-- interior input not already included by ordinary substitution.
theorem substitute_boundary {d g h t z body w v u r s}
    (x : Yuta.Memory.Paid d g t z v) (q : Yuta.Memory.Paid d h body w u)
    (a : supp r = (need z).ask true) (b : supp s = (need w).ask true) (i : Nat) :
    let pred := supp (substitute t r s u) i
    let actual := (ResultComposition.plug (need z) (need w)).ask true i
    (actual = true → pred = true) ∧
    (pred ≠ actual ↔ (u 0).get 1 = .many ∧ (need w).use 0 = false ∧
      (need z).ask false i = true ∧ supp (Usage.replaceTop r s) i = false) := by
  have e := read_bound q 0
  simp only [substitute_bit,ResultSub.subst,inside_ok x a,a,b,ResultComposition.plug]
  have m : (u 0).get 1 = .many → supp u 0 = true := by
    intro k; simp [supp,k,present]
  grind

theorem substitute_linear {d g h t z body w v u r s}
    (x : Yuta.Memory.Paid d g t z v) (q : Yuta.Memory.Paid d h body w u)
    (a : supp r = (need z).ask true) (b : supp s = (need w).ask true)
    (one : (u 0).get 1 ≠ .many) :
    supp (substitute t r s u) = (ResultComposition.plug (need z) (need w)).ask true := by
  funext i
  exact Classical.byContradiction fun ne => one (((substitute_boundary x q a b i).2.mp ne).1)

-- In redexW the body is already checked under S.put. Substitution has
-- happened in the result context. Reapplying replaceTop here would be
-- wrong: slot zero may now name an unrelated outer value.
def placedRedex (b : Mode) (x : Both p) (body : Both q) :=
  seq2 x body (fun v u => plus (times b.weight v) (tail u))
    (fun a t => (a.times b.weight).add t.tail)
    (by intros; simp only [Sparse.denAdd,Sparse.denTimes,Sparse.denTail])
    (fun _ r => r)

theorem redex_result {k : YutaUsage.Calls} {b : Mode} {a e x : Expr}
    (arg : Both p) (v : WalkWith.Visit D (S.put b (S.at_ x)) e)
    (env : WalkWith.Bindings DirectResult.Source D.sig (S.put b (S.at_ x)))
    {cost r u z live w}
    (hit : arg.run = some w)
    (body : ((ofVisit v env).use live).run = some (cost,r))
    (paid : Yuta.Memory.Paid (flat D.sig) S.ctx (S.at_ (.app (.lam k b a e) x)) z u) :
    (placedRedex b arg ((ofVisit v env).use live)).run =
      some ((w.1.times b.weight).add cost.tail,r) ∧
    supp r = (need z).ask true ∧ UseSplit.Part u (supp r) := by
  rw [atRedex] at paid
  refine ⟨?_,seed v env body paid⟩
  rw [placedRedex,seq2_run,hit,body]
  rfl

#print axioms projection
#print axioms unchanged
#print axioms checkedApp
#print axioms appAt_result
#print axioms substitute_boundary
#print axioms substitute_linear
#print axioms redex_result
end DualUse
