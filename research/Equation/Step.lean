import Yuta.Surface.Agreement
import Yuta.Surface.Values

/-! Local semantic step for a constructor row, including the row of refl.
θ already interprets the private fields of this row. The extension of θ
from a typed scrutinee belongs to the separate coverage argument. -/
namespace Surface.Reread.EquationStep
open UK2 UK3
open OneContext.Many (erase)

variable {θ : SigMap} {v : View} {c d : Case} {x y : Expr}

/-- Only rejection of the whole comparison is harmless. In particular
a real row cannot be thrown away as impossible. -/
def Safe (v : View) (c : Case) (r : R α) (P : α → Case → Prop) : Prop :=
  (∃ m, r v c = .error (.wrong m)) ∨ ∃ a d, r v c = .ok (a,d) ∧ P a d

theorem Safe.next {r : R α} {f : α → R β} {P Q}
    (h : Safe v c r P) (k : ∀ a d, P a d → Safe v d (f a) Q) :
    Safe v c (r >>= f) Q := by
  unfold Safe
  change (∃ m, Except.bind (r v c) (fun z => f z.1 v z.2) = _) ∨
    ∃ a d, Except.bind (r v c) (fun z => f z.1 v z.2) = _ ∧ _
  rcases h with ⟨m,q⟩ | ⟨a,d,q,p⟩
  · rw [q]; exact .inl ⟨m,rfl⟩
  · rw [q]; exact k a d p

theorem settled (h : Fits θ v c) (t : Expr) :
    Safe v c (settle t) (fun u d => d = c ∧ Agree θ t u) := by
  unfold Safe
  change (∃ m, ofE (settleIn v.w.defs c.facts t) v c = _) ∨
    ∃ a d, ofE (settleIn v.w.defs c.facts t) v c = _ ∧ _
  cases q : settleIn v.w.defs c.facts t with
  | error m => exact .inl ⟨m,rfl⟩
  | ok u => exact .inr ⟨u,c,rfl,rfl,settleSame h.names.closed h.defs h.facts q⟩

theorem holdsCons {fs} : Holds θ ((x,y)::fs) ↔ Agree θ x y ∧ Holds θ fs := by
  constructor
  · exact fun h => ⟨h _ (.head _),fun f m => h f (.tail _ m)⟩
  · rintro ⟨e,h⟩ f m
    rcases List.mem_cons.mp m with rfl | m
    · exact e
    · exact h f m

open Ground

theorem redirectHolds {r} (h : Holds θ r) (e : Agree θ x y) :
    Holds θ (redirect r x y) := by
  apply holdsCons.mpr
  refine ⟨e,?_⟩
  intro p m
  obtain ⟨⟨a,b⟩,mem,rfl⟩ := List.mem_map.mp m
  have old : Agree θ a b := h _ mem
  dsimp only
  split
  · rename_i eq; cases eq_of_beq eq; exact old.trans e
  · exact old

theorem joinHolds {r p} (h : Holds θ r) (e : Agree θ p.1 p.2) :
    Holds θ (Ground.join r p) := by
  have q := (targetSame h p.1).symm.trans (e.trans (targetSame h p.2))
  unfold Ground.join
  dsimp only
  split
  · exact h
  · split
    · exact redirectHolds h q.symm
    · exact redirectHolds h q

theorem edgesHold {r} (h : Holds θ r) (ts) : Holds θ (edges ts r) := by
  intro p m
  obtain ⟨t,_,rfl⟩ := List.mem_map.mp m
  exact (layerSame (targetSame h) t).symm.trans (targetSame h t)

theorem fieldsHold (cl : θ.Closed) {k l i j xs ys}
    (e : Agree θ (.intro k i xs) (.intro l j ys)) : Holds θ (xs.zip ys) := by
  simp only [Agree,SigMap.act,erase] at e
  obtain ⟨same,_,w⟩ := OneContext.Moves.Even.ofIntro e
  have w := w.drop (θ.fam k).args.length
  rw [← List.map_drop,← List.map_drop,List.drop_left,cl.alike _ _ same,List.drop_left] at w
  intro p m
  obtain ⟨i,q⟩ := List.mem_iff_getElem?.mp m
  obtain ⟨p1,p2⟩ := List.getElem?_zip_eq_some.mp q
  exact w.get (i := i) (by simp [p1]) (by simp [p2])

theorem inferred (cl : θ.Closed) {p q : Expr × Expr}
    (a : Agree θ p.1 p.2) (b : Agree θ q.1 q.2) : Holds θ (consequences p q) := by
  obtain ⟨x,y⟩ := p
  obtain ⟨u,v⟩ := q
  unfold consequences
  dsimp only at *
  split
  · rename_i e
    cases eq_of_beq e
    exact holdsCons.mpr ⟨a.symm.trans b,fun _ m => nomatch m⟩
  · split
    · exact fun _ m => nomatch m
    · rename_i e
      have eq : y = v := by simpa using e
      subst v
      split
      · exact fieldsHold cl (a.trans b.symm)
      · exact fun _ m => nomatch m

theorem findSomeWitness {g : α → Option β} {r : β} :
    ∀ {xs : List α}, xs.findSome? g = some r → ∃ x ∈ xs, g x = some r
  | [],h => by cases h
  | x::xs,h => by
    rw [List.findSome?_cons] at h
    cases e : g x with
    | some t => rw [e] at h; cases h; exact ⟨x,.head _,e⟩
    | none =>
      rw [e] at h
      obtain ⟨a,m,q⟩ := findSomeWitness (xs := xs) h
      exact ⟨a,.tail _ m,q⟩

theorem pendingHolds (cl : θ.Closed) {fs p} (h : Holds θ fs) (q : pending fs = some p) :
    Agree θ p.1 p.2 := by
  unfold pending at q
  obtain ⟨x,a,e⟩ := findSomeWitness q
  obtain ⟨y,b,w⟩ := findSomeWitness e
  exact inferred cl (h x (List.mem_filter.mp a).1) (h y b) p (List.mem_of_find?_eq_some w)

theorem closeHolds (cl : θ.Closed) {r} (h : Holds θ r) (ts rest) :
    Holds θ (Ground.close ts r rest) := by
  induction rest generalizing r with
  | nil => exact h
  | cons _ _ ih =>
    rw [Ground.close]
    split
    · exact h
    · rename_i e
      exact ih (joinHolds h (pendingHolds cl (edgesHold h ts) e))

theorem initialHolds {fs r} (h : Holds θ fs) (k : Holds θ r) :
    Holds θ (fs.foldl Ground.join r) := by
  induction fs generalizing r with
  | nil => exact k
  | cons p ps ih =>
    exact ih (fun f m => h f (.tail _ m)) (joinHolds k (h p (.head _)))

theorem consistent {fs} (h : Holds θ fs) : fs.any clash = false := by
  apply List.any_eq_false.mpr
  rintro ⟨a,b⟩ m
  have e : Agree θ a b := h _ m
  cases a <;> cases b <;> simp [clash]
  simp only [Agree,SigMap.act,erase] at e
  simp [(OneContext.Moves.Even.ofIntro e).2.1]

theorem compileHolds (cl : θ.Closed) {fs} (h : Holds θ fs) :
    ∃ table, Ground.compile fs = some table ∧ Holds θ table := by
  unfold Ground.compile
  let ts := pool fs
  have k := closeHolds cl (initialHolds (r := []) h (fun _ m => nomatch m)) ts ts
  dsimp only
  rw [consistent k]
  exact ⟨_,rfl,fun p m => edgesHold k ts p (List.mem_filter.mp m).1⟩

theorem checked {fs table} (q : solve fs = .ok table) :
    model table fs = true ∧ model table table = true := by
  unfold solve at q
  split at q
  · rename_i m; cases q
    have h : model fs fs = true := (Bool.and_eq_true_iff.mp m).2
    exact ⟨h,h⟩
  split at q
  · cases q
  · split at q
    · rename_i ok; cases q; simpa using ok
    · cases q

theorem solvedModel {fs table} (q : solve fs = .ok table) : model table fs = true :=
  (checked q).1

/-- The ground congruence generated by the hypotheses, before computation.
In a context, t is a one-layer template. Distinct child slots can be
labelled by distinct variables, even if their fillings happen to coincide. -/
inductive Consequence (fs : Equations) : Expr → Expr → Prop where
  | given {x y : Expr} : (x,y) ∈ fs → Consequence fs x y
  | refl {x : Expr} : Consequence fs x x
  | symm {x y : Expr} : Consequence fs x y → Consequence fs y x
  | trans {x y z : Expr} : Consequence fs x y → Consequence fs y z → Consequence fs x z
  | context (t : Expr) (f g : Expr → Expr) :
      (∀ u, Consequence fs (f u) (g u)) → Consequence fs (layer f t) (layer g t)

theorem layerComp (f g : Expr → Expr) (t) :
    layer f (layer g t) = layer (f ∘ g) t := by
  cases t <;> simp [layer,List.map_map]

theorem canonical {fs table} (m : model table fs = true) (e : Consequence fs x y) :
    canon table x = canon table y := by
  induction e with
  | given h => exact eq_of_beq (List.all_eq_true.mp m _ h)
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ h k => exact h.trans k
  | context t f g _ ih =>
    have eq : canon table ∘ f = canon table ∘ g := funext ih
    rw [canon_layer,canon_layer table (layer g t),layerComp,layerComp,eq]

/-- A fork of ground derivations joins by evaluating the two endpoints
in the same algebra. No restriction to terms already in the pool. -/
theorem joins {fs table z} (q : solve fs = .ok table)
    (l : Consequence fs x y) (r : Consequence fs x z) :
    canon table y = canon table z :=
  canonical (solvedModel q) (.trans (.symm l) r)

theorem targetModel {table} (m : model table table = true) (t) :
    canon table (target table t) = canon table t := by
  unfold target
  cases p : List.lookup t table with
  | none => rfl
  | some y => exact (eq_of_beq (List.all_eq_true.mp m (t,y) (lookupEdge p))).symm

/-- States are stable, including a state that names a cyclic class. -/
theorem idempotent {fs table} (q : solve fs = .ok table) (t) :
    canon table (canon table t) = canon table t := by
  induction t using Expr.rec (motive_2 := fun ts =>
    (ts.map (canon table)).map (canon table) = ts.map (canon table)) with
  | nil => rfl
  | cons _ _ a b => simp only [List.map_cons,a,b]
  | _ =>
    rw [show ∀ x, canon table (canon table x) = canon table (layer (canon table) x) from
      fun x => by rw [canon_layer table x, targetModel (checked q).2]]
    rw [canon_layer]
    conv => rhs; rw [canon_layer]
    simp_all only [layer]

/-- A successful table and the input equations have exactly the same
closed interpretations. The reverse implication uses the checked model. -/
theorem solveIff (cl : θ.Closed) {fs table} (q : solve fs = .ok table) :
    Holds θ table ↔ Holds θ fs := by
  constructor
  · intro h p m
    have e := eq_of_beq (List.all_eq_true.mp (solvedModel q) p m)
    exact (canonSame h p.1).trans (e.symm ▸ (canonSame h p.2).symm)
  · intro h
    obtain ⟨t,w,k⟩ := compileHolds cl h
    unfold solve at q
    split at q
    · cases q; exact h
    rw [w] at q
    dsimp only at q
    split at q
    · cases q; exact k
    · cases q

theorem learned (h : Fits θ v c) (e : Agree θ x y) :
    Safe v c (learn x y) (fun _ d => Fits θ v d) := by
  have ok : Holds θ ((x,y)::c.equations) := holdsCons.mpr ⟨e,h.equations⟩
  unfold Safe learn
  dsimp only
  cases q : solve ((x,y)::c.equations) with
  | ok table =>
    exact .inr ⟨(),{c with equations := (x,y)::c.equations, facts := table},
      rfl,h.names,h.defs,(solveIff h.names.closed q).mpr ok,ok⟩
  | error s =>
    obtain ⟨table,w,_⟩ := compileHolds h.names.closed ok
    unfold solve at q
    rw [w] at q
    split at q
    · cases q
    · dsimp only at q
      split at q
      · cases q
      · cases q; exact .inl ⟨_,rfl⟩

theorem each {f : α → R Bool} (h : Fits θ v c) {xs : List α}
    (step : ∀ p ∈ xs, ∀ d, Fits θ v d → Safe v d (f p) (fun b r => b = true ∧ Fits θ v r)) :
    Safe v c (xs.allM f) (fun b r => b = true ∧ Fits θ v r) := by
  induction xs generalizing c with
  | nil => exact .inr ⟨_,_,rfl,rfl,h⟩
  | cons a xs ih =>
    rw [List.allM]
    apply (step a (.head _) c h).next
    rintro _ d ⟨rfl,k⟩
    exact ih k (fun p m => step p (.tail _ m))

theorem agrees (n : Nat) (h : Fits θ v c) (e : Agree θ x y) :
    Safe v c (agree n x y) (fun b r => b = true ∧ Fits θ v r) := by
  induction n generalizing c x y with
  | zero => exact .inl ⟨_,rfl⟩
  | succ n ih =>
    rw [agree]
    apply (settled h x).next
    rintro a _ ⟨rfl,ea⟩
    apply (settled h y).next
    rintro b _ ⟨rfl,eb⟩
    have ab := (ea.symm.trans e).trans eb
    split
    · exact .inr ⟨_,_,rfl,rfl,h⟩
    split
    · rename_i k i xs l j ys _
      simp only [Agree,SigMap.act,erase] at ab
      obtain ⟨same,rfl,w⟩ := OneContext.Moves.Even.ofIntro ab
      have w := w.drop (θ.fam k).args.length
      rw [← List.map_drop,← List.map_drop,List.drop_left,
        h.names.closed.alike _ _ same,List.drop_left] at w
      have len := w.size
      simp only [List.length_map] at len
      rw [ite_eq_right (by simp [len])]
      apply each h
      intro p m d hd
      obtain ⟨i,q⟩ := List.mem_iff_getElem?.mp m
      obtain ⟨p1,p2⟩ := List.getElem?_zip_eq_some.mp q
      exact ih hd (w.get (i := i) (by simp [p1]) (by simp [p2]))
    · exact (learned h ab.symm).next fun _ _ k => .inr ⟨_,_,rfl,rfl,k⟩
    · exact (learned h ab).next fun _ _ k => .inr ⟨_,_,rfl,rfl,k⟩

theorem parts (h : Fits θ v c) (k : String) (fs : List Field) (seen : List Expr) :
    ∃ out d, partsOf k fs seen v c = .ok (out,d) ∧ Fits θ v d := by
  induction fs generalizing c seen with
  | nil => exact ⟨_,_,rfl,h⟩
  | cons f fs ih =>
    let ty := UK2.subst seen (f.binding k).ty
    let name := partName c.parts
    let d := {c with parts := c.parts+1, env := {c.env with globals := ⟨name,⟨reuse,ty⟩,.external⟩ :: c.env.globals}}
    exact ih (c := d) ⟨h.names,h.defs,h.facts,h.equations⟩ (.global name::seen)

/-- The constructor has these fields and its result indices agree with the
scrutinee's indices. For refl the last two indices refer to the same field. -/
def Real (θ : SigMap) (v : View) (c : Case) (t : Expr) (k : String)
    (ix : List Expr) (row : Row) (j : Nat) : Prop :=
  ∀ out d, partsOf k row.fields [] v c = .ok (out,d) →
    Agree θ t (.intro k j out.reverse) ∧
    ∀ p ∈ ix.zip row.result, Agree θ p.1 (UK2.subst out p.2)

theorem rowSafe {t k ix row j} (h : Fits θ v c) (real : Real θ v c t k ix row j) :
    Safe v c (shapeOf t k ix row j) (fun _ d => Fits θ v d) := by
  obtain ⟨out,d,q,hd⟩ := parts h k row.fields []
  obtain ⟨head,index⟩ := real out d q
  unfold shapeOf
  apply Safe.next (P := fun xs r => xs = out ∧ r = d) (.inr ⟨out,d,q,rfl,rfl⟩)
  rintro _ _ ⟨rfl,rfl⟩
  apply Safe.next (P := fun b r => b = true ∧ Fits θ v r)
  · exact each hd (fun p m _ f => agrees _ f (index p m))
  rintro _ r ⟨rfl,hr⟩
  rw [ite_eq_left rfl]
  apply (settled hr t).next
  rintro u _ ⟨rfl,eq⟩
  exact learned hr (eq.symm.trans head)

/-- The ordinary, unindexed carrier. No assumption about the fact list
produced by learn is needed. θ assigns the new field its common value. -/
theorem reflReal {t k a b T}
    (pr : Agree θ t (.intro k 0 [.global (partName c.parts)]))
    (l : Agree θ a (.global (partName c.parts))) (r : Agree θ b (.global (partName c.parts))) :
    Real θ v c t k [a,b] ⟨[.stored ⟨.index,T⟩],[.var 0,.var 0]⟩ 0 := by
  intro out d q
  cases q
  refine ⟨pr,?_⟩
  intro p hp
  simp only [List.zip_cons_cons,List.zip_nil_left,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl
  · simpa [UK2.subst, UK2.lift, mapVars] using l
  · simpa [UK2.subst, UK2.lift, mapVars] using r

theorem rowMem {t k ix f row ss}
    (eq : isEq k = true) (fam : family c.env k = .ok f) (tag : f.rows[0]? = some row)
    (run : shapes t (.fam k ix) v c = .ok (ss,d)) :
    shapeOf t k ix row 0 ∈ ss := by
  unfold shapes at run
  obtain ⟨_,_,g,run⟩ := runBind.mp run
  cases g
  obtain ⟨_,_,p,run⟩ := runBind.mp run
  obtain ⟨same,rfl⟩ := runOfE p
  cases same.symm.trans fam
  rw [ite_eq_left eq] at run
  cases run
  exact List.mem_map.mpr ⟨(row,0),List.mem_of_getElem? (i := 0) (by simp [tag]),rfl⟩

/-- One actual opening of the declaration comparison. The child is covered
under true facts even if the next action is another split. -/
theorem oneStep (H : Hints) {p name body a u n z t k ix f row}
    (h : Fits θ v c) (eq : isEq k = true) (fam : family c.env k = .ok f)
    (tag : f.rows[0]? = some row) (real : Real θ v c t k ix row 0)
    (ask : sameBody H p name body a u v c = .error (.open_ t (.fam k ix)))
    (ok : everywhere n (sameBody H p name body a u) v c = .ok z) :
    ∃ d, shapeOf t k ix row 0 v c = .ok ((),d) ∧ Fits θ v {d with next := c.next} ∧
      Covered (sameBody H p name body a u) v {d with next := c.next} := by
  cases everywhereCovers ok with
  | holds q | never q => rw [ask] at q; cases q
  | opened q shapesOk fine covered =>
    cases ask.symm.trans q
    have mem := rowMem eq fam tag shapesOk
    rcases rowSafe h real with ⟨_,err⟩ | ⟨⟨⟩,d,run,fits⟩
    · rcases fine _ mem with bad | ⟨_,good⟩
      · cases err.symm.trans bad
      · cases err.symm.trans good
    · exact ⟨d,run,⟨fits.names,fits.defs,fits.facts,fits.equations⟩,covered _ mem d run⟩

/-- A comparison at a data result cannot have succeeded via function eta. -/
theorem dataEqual {n a l r k ix} (h : Fits θ v c)
    (ty : settle a v c = .ok (.fam k ix,c))
    (ok : equalAt n a l r v c = .ok (true,d)) : Agree θ l r := by
  cases n with
  | zero => cases ok
  | succ n =>
    rw [equalAt] at ok
    obtain ⟨b,s,q,ok⟩ := runBind.mp ok
    cases b
    · have same : s = c := by
        generalize deep = fuel at q
        cases fuel with
        | zero => cases q
        | succ => rw [equalRun] at q; split at q <;> cases q; rfl
      subst s
      obtain ⟨_,_,p,ok⟩ := runBind.mp ok
      cases ty.symm.trans p
      cases ok
    · exact equalSame h q

/-- Last comparison, with the recursive reading of the child as IH. The
target may also be the result of applying an arbitrary checked candidate. -/
theorem leaf (H : Hints) {p name body a u source k ix}
    (h : Fits θ v c)
    (ih : ∀ r s, Fits θ v c → check H deep body a v c = .ok (r,s) →
      Fits θ v s ∧ settle a v s = .ok (.fam k ix,s) ∧ Agree θ source r)
    (ok : sameBody H p name body a u v c = .ok ((),d)) : Agree θ source u := by
  unfold sameBody at ok
  obtain ⟨r,s,q,ok⟩ := runBind.mp ok
  obtain ⟨hs,ty,e⟩ := ih r s h q
  obtain ⟨b,_,cmp,ok⟩ := runBind.mp ok
  cases b
  · repeat obtain ⟨_,_,_,ok⟩ := runBind.mp ok
    cases ok
  · exact e.trans (dataEqual hs ty cmp).symm

theorem quiet {a u r k ix} (ts : settle a v c = .ok (.fam k ix,c)) (n : Nat) :
    Safe v c (equalAt n a u r) (fun _ d => d = c) := by
  cases n with
  | zero => exact .inl ⟨_,rfl⟩
  | succ n =>
    rw [equalAt]
    apply Safe.next (P := fun _ d => d = c)
    · unfold Safe
      generalize deep = fuel
      cases fuel with
      | zero => exact .inl ⟨_,rfl⟩
      | succ =>
        simp only [equalRun]
        split
        · exact .inr ⟨_,_,rfl,rfl⟩
        · exact .inl ⟨_,rfl⟩
    rintro b d hd; subst d
    cases b
    · apply Safe.next (P := fun t d => t = .fam k ix ∧ d = c) (.inr ⟨_,_,ts,rfl,rfl⟩)
      rintro _ _ ⟨rfl,rfl⟩
      exact .inr ⟨_,_,rfl,rfl⟩
    · exact .inr ⟨_,_,rfl,rfl⟩

theorem terminal {H p name body a u r s k ix}
    (q : check H deep body a v c = .ok (r,s))
    (hs : Fits θ v s) (ty : settle a v s = .ok (.fam k ix,s)) :
    Safe v c (sameBody H p name body a u) (fun _ _ => True) := by
  unfold sameBody
  apply Safe.next (P := fun t d => t = r ∧ d = s) (.inr ⟨_,_,q,rfl,rfl⟩)
  rintro t d ⟨ht,hd⟩; subst t; subst d
  apply (quiet ty _).next
  rintro b d hd; subst d
  cases b
  · apply Safe.next (P := fun _ d => d = s) (.inr ⟨_,_,rfl,rfl⟩)
    rintro _ d hd; subst d
    apply (settled hs r).next
    rintro _ d ⟨hd,_⟩; subst d
    apply Safe.next (P := fun _ d => d = s) (.inr ⟨_,_,rfl,rfl⟩)
    rintro _ d hd; subst d
    apply (settled hs u).next
    rintro _ d ⟨hd,_⟩; subst d
    exact .inl ⟨_,rfl⟩
  · exact .inr ⟨_,_,rfl,trivial⟩

/-- One split followed by a leaf. The child IH identifies the value read
from the source and gives a data result. No condition on H or its origin. -/
theorem compared (H : Hints) {p name body a u n z t k ix f row source j ys}
    (h : Fits θ v c) (eq : isEq k = true) (fam : family c.env k = .ok f)
    (tag : f.rows[0]? = some row) (real : Real θ v c t k ix row 0)
    (ask : sameBody H p name body a u v c = .error (.open_ t (.fam k ix)))
    (ok : everywhere n (sameBody H p name body a u) v c = .ok z)
    (child : ∀ d, shapeOf t k ix row 0 v c = .ok ((),d) →
      let start := {d with next := c.next}
      Fits θ v start → ∃ r s, check H deep body a v start = .ok (r,s) ∧
        Fits θ v s ∧ settle a v s = .ok (.fam j ys,s) ∧ Agree θ source r) :
    Agree θ source u := by
  obtain ⟨d,run,fit,covered⟩ := oneStep H h eq fam tag real ask ok
  obtain ⟨r,s,read,hs,ty,meaning⟩ := child d run fit
  cases covered with
  | holds q =>
    exact leaf H fit (k := j) (ix := ys) (fun _ _ _ p => by
      cases read.symm.trans p
      exact ⟨hs,ty,meaning⟩) q
  | never q | opened q =>
    rcases terminal (p := p) (name := name) (u := u) read hs ty with ⟨_,bad⟩ | ⟨_,_,good,_⟩
    · cases bad.symm.trans q
    · cases good.symm.trans q

/-- The source-side pattern step. marksOf and marked? must rule out a
data constructor with the same mapped family as equality. -/
theorem chooseRefl {s M all K w t k ix p body rest}
    (noData : ∀ j x, ¬ Marks.ctor M k j x)
    (value : At s M all K w t (.fam k ix)) :
    Meaning.choose ((.ctor p "refl" [],body)::rest) w = some ([],body) := by
  rw [At.eq] at value
  cases value with
  | proof => rfl
  | pair q => exact q.symm.sigmaFam.elim
  | fn q => exact q.symm.piFam.elim
  | con q _ m =>
    obtain ⟨rfl,_⟩ := q.ofFam
    exact (noData _ _ m).elim

/-- Source-value formulation. The child supplies the interpretation of its
own result, never a relation to the target of the comparison. -/
theorem comparedAt (H : Hints) {p name body a u n z t k ix f row j ys s M all K w}
    (h : Fits θ v c) (eq : isEq k = true) (fam : family c.env k = .ok f)
    (tag : f.rows[0]? = some row) (real : Real θ v c t k ix row 0)
    (ask : sameBody H p name body a u v c = .error (.open_ t (.fam k ix)))
    (ok : everywhere n (sameBody H p name body a u) v c = .ok z)
    (child : ∀ d, shapeOf t k ix row 0 v c = .ok ((),d) →
      let start := {d with next := c.next}
      Fits θ v start → ∃ r endCase, check H deep body a v start = .ok (r,endCase) ∧
        Fits θ v endCase ∧ settle a v endCase = .ok (.fam j ys,endCase) ∧
        At s M all K w (θ.act r) (θ.act a)) :
    At s M all K w (θ.act u) (θ.act a) := by
  obtain ⟨d,run,fit,_⟩ := oneStep H h eq fam tag real ask ok
  obtain ⟨r,last,read,hs,ty,meaning⟩ := child d run fit
  have same : Agree θ r u := compared H (j := j) (ys := ys) h eq fam tag real ask ok
    (fun _ run' _ => by
      cases run.symm.trans run'
      exact ⟨r,last,read,hs,ty,.refl _⟩)
  exact At.conv meaning same.symm (.refl _)

/-- The same data comparison performed on a lambda leaf. -/
theorem hintLeaf {l : Hints.Leaf} {candidate k ix}
    (h : Fits θ v l.state) (ty : settle l.goal v l.state = .ok (.fam k ix,l.state))
    (ok : Hints.same v candidate l = true) :
    Agree θ (UK2.apps candidate l.args) l.value := by
  unfold Hints.same at ok
  split at ok
  · exact dataEqual h ty ‹_›
  · cases ok

end Surface.Reread.EquationStep
#print axioms Surface.Reread.EquationStep.idempotent
#print axioms Surface.Reread.EquationStep.joins
#print axioms Surface.Reread.EquationStep.solveIff
#print axioms Surface.Reread.EquationStep.reflReal
#print axioms Surface.Reread.EquationStep.chooseRefl
#print axioms Surface.Reread.EquationStep.oneStep
#print axioms Surface.Reread.EquationStep.comparedAt
#print axioms Surface.Reread.EquationStep.hintLeaf
