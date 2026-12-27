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

/-- The table algorithm uses only congruence and projection of constructor fields. -/
structure Rules where
  rel : Expr → Expr → Prop
  refl : ∀ x, rel x x
  symm : ∀ {x y}, rel x y → rel y x
  trans : ∀ {x y z}, rel x y → rel y z → rel x z
  layerRel : ∀ {f : Expr → Expr}, (∀ t, rel t (f t)) → ∀ t, rel t (layer f t)
  fields : ∀ {k l i j xs ys}, rel (.intro k i xs) (.intro l j ys) →
    ∀ p ∈ xs.zip ys, rel p.1 p.2

namespace Rules
variable {R : Rules}
def Pairs (R : Rules) (fs : Equations) := ∀ p ∈ fs, R.rel p.1 p.2

theorem targetRel {fs} (h : Pairs R fs) (t) : R.rel t (target fs t) := by
  unfold target
  cases p : fs.lookup t with
  | none => exact R.refl _
  | some u => exact h _ (lookupEdge p)

theorem holdsCons {fs} : Pairs R ((x,y)::fs) ↔ R.rel x y ∧ Pairs R fs := by
  constructor
  · exact fun h => ⟨h _ (.head _),fun f m => h f (.tail _ m)⟩
  · rintro ⟨e,h⟩ f m
    rcases List.mem_cons.mp m with rfl | m
    · exact e
    · exact h f m



theorem redirectHolds {r} (h : Pairs R r) (e : R.rel x y) :
    Pairs R (redirect r x y) := by
  apply holdsCons.mpr
  refine ⟨e,?_⟩
  intro p m
  obtain ⟨⟨a,b⟩,mem,rfl⟩ := List.mem_map.mp m
  have old : R.rel a b := h _ mem
  dsimp only
  split
  · rename_i eq; cases eq_of_beq eq; exact R.trans old e
  · exact old

theorem joinHolds {r p} (h : Pairs R r) (e : R.rel p.1 p.2) :
    Pairs R (Ground.join r p) := by
  have q := R.trans (R.symm (targetRel h p.1)) (R.trans e (targetRel h p.2))
  unfold Ground.join
  dsimp only
  split
  · exact h
  · split
    · exact redirectHolds h (R.symm q)
    · exact redirectHolds h q

theorem edgesHold {r} (h : Pairs R r) (ts) : Pairs R (edges ts r) := by
  intro p m
  obtain ⟨t,_,rfl⟩ := List.mem_map.mp m
  exact R.trans (R.symm (R.layerRel (targetRel h) t)) (targetRel h t)

theorem inferred {p q : Expr × Expr}
    (a : R.rel p.1 p.2) (b : R.rel q.1 q.2) : Pairs R (consequences p q) := by
  obtain ⟨x,y⟩ := p
  obtain ⟨u,v⟩ := q
  unfold consequences
  dsimp only at *
  split
  · rename_i e
    cases eq_of_beq e
    exact holdsCons.mpr ⟨R.trans (R.symm a) b,fun _ m => nomatch m⟩
  · split
    · exact fun _ m => nomatch m
    · rename_i e
      have eq : y = v := by simpa using e
      subst v
      split
      · exact R.fields (R.trans a (R.symm b))
      · exact fun _ m => nomatch m

theorem pendingHolds {fs p} (h : Pairs R fs) (q : pending fs = some p) :
    R.rel p.1 p.2 := by
  unfold pending at q
  obtain ⟨x,a,e⟩ := findSomeWitness q
  obtain ⟨y,b,w⟩ := findSomeWitness e
  exact inferred (h x (List.mem_filter.mp a).1) (h y b) p (List.mem_of_find?_eq_some w)

theorem closeHolds {r} (h : Pairs R r) (ts rest) :
    Pairs R (Ground.close ts r rest) := by
  induction rest generalizing r with
  | nil => exact h
  | cons _ _ ih =>
    rw [Ground.close]
    split
    · exact h
    · rename_i e
      exact ih (joinHolds h (pendingHolds (edgesHold h ts) e))

theorem initialHolds {fs r} (h : Pairs R fs) (k : Pairs R r) :
    Pairs R (fs.foldl Ground.join r) := by
  induction fs generalizing r with
  | nil => exact k
  | cons p ps ih =>
    exact ih (fun f m => h f (.tail _ m)) (joinHolds k (h p (.head _)))

end Rules

def semantic (cl : θ.Closed) : Rules :=
  ⟨Agree θ,Agree.refl,Agree.symm,Agree.trans,layerSame,fieldsHold cl⟩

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
  have k := Rules.closeHolds (R := semantic cl) (Rules.initialHolds (r := []) h (fun _ m => nomatch m)) ts ts
  dsimp only
  rw [consistent k]
  exact ⟨_,rfl,fun p m => Rules.edgesHold k ts p (List.mem_filter.mp m).1⟩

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

end Surface.Reread.EquationStep
