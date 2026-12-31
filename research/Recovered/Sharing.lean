import Yuta.Kernel.Conversion
import Yuta.Kernel.FamilyNormalization
import Yuta.Kernel.Demand

/-! Finite sharing witnesses and a lower bound on the number of distinct nodes. -/
namespace Research.Sharing
open Yuta.Term Yuta.Metatheory Yuta.Decision Yuta.Decision.Total


/-- Terms held once. A term is a number in a table, and a table only grows. -/
structure Sharing where
  Table : Type
  start : Table
  /-- The term that a number stands for. -/
  term : Table → Nat → Option Expr
  Good : Table → Prop
  Grows : Table → Table → Prop
  put : Table → Expr → Table × Nat
  nf : Table → Nat → Option (Table × Nat)
  good : Good start
  grows : Grows T T' → term T i = some t → term T' i = some t
  /-- Equal terms have one number, so comparing numbers compares terms. -/
  once : Good T → term T i = some t → term T j = some t → i = j
  put_term : Good T → put T t = (T',i) → Good T' ∧ Grows T T' ∧ term T' i = some t
  /-- A terminating term gets the number of its normal form. -/
  nf_term : Good T → term T i = some t → (sn : SN t) →
    ∃ T' j, nf T i = some (T',j) ∧ Good T' ∧ Grows T T' ∧ term T' j = some (Yuta.Decision.Total.nf t sn)


/-! Finite witnesses only. The lists of expressions used to specify decoding
are not stored in nodes. Equalities in these proofs are structural. -/
namespace Witness
open Yuta.Term YutaUsage

inductive Cell where
  | univ (l : Nat)
  | var (i : Nat)
  | global (k : String)
  | pi (k : Calls) (b : Grant) (a t : Nat)
  | lam (k : Calls) (b : Grant) (a t : Nat)
  | sigma (b c : Grant) (a t : Nat)
  | app (f x : Nat)
  | pack (s x y : Nat)
  | split (x m t : Nat)
  | fam (k : String) (xs : List Nat)
  | intro (k : String) (j : Nat) (xs : List Nat)
  | elim (k : String) (p : Routes) (m : Nat) (bs : List Nat) (x : Nat)

def Cell.view (v : Nat → Expr) : Cell → Expr
  | .univ l => .univ l
  | .var i => .var i
  | .global k => .global k
  | .pi k b a t => .pi k b (v a) (v t)
  | .lam k b a t => .lam k b (v a) (v t)
  | .sigma b c a t => .sigma b c (v a) (v t)
  | .app f x => .app (v f) (v x)
  | .pack s x y => .pack (v s) (v x) (v y)
  | .split x m t => .split (v x) (v m) (v t)
  | .fam k xs => .fam k (xs.map v)
  | .intro k j xs => .intro k j (xs.map v)
  | .elim k p m bs x => .elim k p (v m) (bs.map v) (v x)

def Cell.refs : Cell → List Nat
  | .univ _ | .var _ | .global _ => []
  | .pi _ _ a t | .lam _ _ a t | .sigma _ _ a t | .app a t => [a,t]
  | .pack a b c | .split a b c => [a,b,c]
  | .fam _ xs | .intro _ _ xs => xs
  | .elim _ _ m bs x => m :: x :: bs

abbrev Graph := List Cell
def valAt (xs : List Expr) (i : Nat) := xs[i]?.getD (.univ 0)
def extend (xs : List Expr) (c : Cell) := xs ++ [c.view (valAt xs)]
def decode (G : Graph) := G.foldl extend []
def Has (G : Graph) (i : Nat) (t : Expr) := (decode G)[i]? = some t
def Grows (G H : Graph) := ∃ more, H = G ++ more

inductive Good : Graph → Prop where
  | empty : Good []
  | add : Good G → (∀ i ∈ c.refs, i < (decode G).length) →
      c.view (valAt (decode G)) ∉ decode G → Good (G ++ [c])

theorem Grows.refl (G) : Grows G G := ⟨[],by simp⟩
theorem Grows.trans {G H K} (p : Grows G H) (q : Grows H K) : Grows G K := by
  obtain ⟨a,rfl⟩ := p; obtain ⟨b,rfl⟩ := q
  exact ⟨a ++ b,by simp⟩

theorem appended (G c) : decode (G ++ [c]) = extend (decode G) c := by
  simp [decode,List.foldl_append]

theorem keep {G H i t} (p : Grows G H) (h : Has G i t) : Has H i t := by
  obtain ⟨more,rfl⟩ := p
  have aux (xs : List Expr) (r : xs[i]? = some t) :
      (more.foldl extend xs)[i]? = some t := by
    induction more generalizing xs with
    | nil => exact r
    | cons c more ih =>
      apply ih
      exact (List.getElem?_append_left (List.getElem?_eq_some_iff.mp r).choose).trans r
  simpa [Has,decode,List.foldl_append] using aux (decode G) h

theorem unique {G} (p : Good G) : (decode G).Nodup := by
  induction p with
  | empty => exact .nil
  | add _ _ h ih =>
    rw [appended,extend, List.nodup_append]
    exact ⟨ih,by simp,by simp; rintro _ m rfl; exact h m⟩

def Can (t : Expr) := ∀ G, Good G → ∃ H i, Good H ∧ Grows G H ∧ Has H i t

theorem intern (G : Graph) (ok : Good G) (c : Cell)
    (refs : ∀ i ∈ c.refs, i < (decode G).length) :
    ∃ H i, Good H ∧ Grows G H ∧ Has H i (c.view (valAt (decode G))) := by
  by_cases seen : c.view (valAt (decode G)) ∈ decode G
  · obtain ⟨i,h⟩ := List.mem_iff_getElem?.mp seen
    exact ⟨G,i,ok,.refl _,h⟩
  · exact ⟨_,(decode G).length,.add ok refs seen,⟨[c],rfl⟩,by simp [Has,appended,extend]⟩

theorem Has.lt {G i t} (h : Has G i t) : i < (decode G).length :=
  (List.getElem?_eq_some_iff.mp h).choose

theorem Has.get {G i t} (h : Has G i t) : valAt (decode G) i = t := by
  unfold Has at h; simp [valAt,h]

def Many (ts : List Expr) := ∀ G, Good G → ∃ H is, Good H ∧ Grows G H ∧
  (∀ i ∈ is, i < (decode H).length) ∧ List.map (valAt (decode H)) is = ts

theorem combine {t ts} (a : Can t) (b : Many ts) : Many (t::ts) := by
  intro G ok
  obtain ⟨H,i,h,r,w⟩ := a G ok
  obtain ⟨K,is,k,s,v,e⟩ := b H h
  have m := keep s w
  refine ⟨K,i::is,k,r.trans s,?_,by rw [List.map_cons,m.get,e]⟩
  intro j q; rcases List.mem_cons.mp q with rfl|q
  · exact m.lt
  · exact v j q

theorem put (t : Expr) : Can t := by
  induction t using Expr.rec (motive_2 := Many) with
  | nil => exact fun G ok => ⟨G,[],ok,.refl _,by simp,rfl⟩
  | cons _ _ a b => exact combine a b
  | univ l => exact fun G ok => intern G ok (.univ l) (by simp [Cell.refs])
  | var i => exact fun G ok => intern G ok (.var i) (by simp [Cell.refs])
  | global k => exact fun G ok => intern G ok (.global k) (by simp [Cell.refs])
  | pi k b _ _ a t | sigma k b _ _ a t | lam k b _ _ a t | app _ _ a t =>
    intro G ok
    obtain ⟨H,i,h,r,w⟩ := a G ok
    obtain ⟨K,j,q,s,v⟩ := t H h
    have m := keep s w
    have aux (c : Cell) (e : c.refs = [i,j]) := intern K q c (by simp [e,m.lt,v.lt])
    first
    | obtain ⟨T,l,g,x,y⟩ := aux (.pi k b i j) rfl
      exact ⟨T,l,g,r.trans (s.trans x),by simpa [Cell.view,m.get,v.get] using y⟩
    | obtain ⟨T,l,g,x,y⟩ := aux (.sigma k b i j) rfl
      exact ⟨T,l,g,r.trans (s.trans x),by simpa [Cell.view,m.get,v.get] using y⟩
    | obtain ⟨T,l,g,x,y⟩ := aux (.lam k b i j) rfl
      exact ⟨T,l,g,r.trans (s.trans x),by simpa [Cell.view,m.get,v.get] using y⟩
    | obtain ⟨T,l,g,x,y⟩ := aux (.app i j) rfl
      exact ⟨T,l,g,r.trans (s.trans x),by simpa [Cell.view,m.get,v.get] using y⟩
  | pack _ _ _ a b c | split _ _ _ a b c =>
    intro G ok
    obtain ⟨H,i,h,r,w⟩ := a G ok
    obtain ⟨K,j,q,s,v⟩ := b H h
    obtain ⟨L,k,o,f,p⟩ := c K q
    have m := keep (s.trans f) w
    have n := keep f v
    have aux (c : Cell) (e : c.refs = [i,j,k]) := intern L o c (by simp [e,m.lt,n.lt,p.lt])
    first
    | obtain ⟨T,l,g,x,y⟩ := aux (.pack i j k) rfl
      exact ⟨T,l,g,r.trans (s.trans (f.trans x)),by simpa [Cell.view,m.get,n.get,p.get] using y⟩
    | obtain ⟨T,l,g,x,y⟩ := aux (.split i j k) rfl
      exact ⟨T,l,g,r.trans (s.trans (f.trans x)),by simpa [Cell.view,m.get,n.get,p.get] using y⟩
  | fam k _ a | intro k j _ a =>
    intro G ok
    obtain ⟨H,is,h,r,w,e⟩ := a G ok
    first
    | obtain ⟨T,l,g,x,y⟩ := intern H h (.fam k is) w
      exact ⟨T,l,g,r.trans x,by simpa [Cell.view,e] using y⟩
    | obtain ⟨T,l,g,x,y⟩ := intern H h (.intro k j is) w
      exact ⟨T,l,g,r.trans x,by simpa [Cell.view,e] using y⟩
  | elim k p _ _ _ a b c =>
    intro G ok
    obtain ⟨H,i,h,r,w⟩ := a G ok
    obtain ⟨K,j,q,s,v⟩ := c H h
    obtain ⟨L,is,o,f,z,e⟩ := b K q
    have m := keep (s.trans f) w
    have n := keep f v
    obtain ⟨T,l,g,x,y⟩ := intern L o (.elim k p i is j) (by simp [Cell.refs,m.lt,n.lt]; exact z)
    exact ⟨T,l,g,r.trans (s.trans (f.trans x)),by simpa [Cell.view,m.get,n.get,e] using y⟩

theorem once {G i j t} (ok : Good G) (a : Has G i t) (b : Has G j t) : i = j := by
  have aux {l : List Expr} (h : l.Nodup) (r : l[i]? = some t) (s : l[j]? = some t) : i = j := by
    clear a b
    induction l generalizing i j with
    | nil => simp at r
    | cons x xs ih =>
      obtain ⟨m,n⟩ := List.nodup_cons.mp h
      cases i <;> cases j <;> simp at r s ⊢
      · exact (m (r.symm ▸ List.mem_iff_getElem?.mpr ⟨_,s⟩)).elim
      · exact (m (s.symm ▸ List.mem_iff_getElem?.mpr ⟨_,r⟩)).elim
      · exact ih n r s
  exact aux (unique ok) a b

#print axioms put
#print axioms once
end Witness

/-! Logical contents of finite memo tables. Query tags separate evaluation,
dispatch, readback and the root request. Each entry can be justified by a
single layer using only entries already present. -/
namespace Witness
open Yuta.Decision.Direct

abbrev Cache := List (Sigma Out)
def Hit (C : Cache) (q : Query) (x : Out q) := (⟨q,x⟩ : Sigma Out) ∈ C

inductive Served (C : Cache) {α : Type} : Plan α → α → Prop where
  | done : Served C (.done x) x
  | ask {q : Query} {k : Out q → Plan α} {y : Out q} : Hit C q y → Served C (k y) x → Served C (.ask q k) x

inductive Valid : Cache → Prop where
  | nil : Valid []
  | record {C : Cache} {q : Query} {x : Out q} :
      Valid C → (∀ y, ¬ Hit C q y) → Served C (body q) x →
      (∃ n, old n q = .ok x) → Valid (⟨q,x⟩ :: C)

theorem sound {C} (h : Valid C) : ∀ e ∈ C, ∃ n, old n e.1 = .ok e.2 := by
  induction h with
  | nil => simp
  | record _ _ _ r ih =>
    intro e m
    rcases List.mem_cons.mp m with rfl|m
    · exact r
    · exact ih _ m

theorem Served.mono {α C D} {p : Plan α} {x} (s : Served C p x) (h : C ⊆ D) :
    Served D p x := by
  induction s with
  | done => exact .done
  | ask a _ ih => exact .ask (h a) ih

theorem reuse {C q x n} (v : Valid C) (r : old n q = .ok x) (hit : ∃ y, Hit C q y) :
    Hit C q x := by
  obtain ⟨y,m⟩ := hit
  obtain ⟨k,hk⟩ := sound v ⟨q,y⟩ m
  let a := execute q (accessible n ⟨x,r⟩)
  have e : x = y := Except.ok.inj
    ((r.symm.trans (a.property n ⟨x,r⟩)).trans ((a.property k ⟨y,hk⟩).symm.trans hk))
  exact e.symm ▸ m

def Adds (C D : Cache) := ∃ L, D = L ++ C
theorem Adds.refl (C) : Adds C C := ⟨[],rfl⟩
theorem Adds.trans {C D F} (u : Adds C D) (v : Adds D F) : Adds C F := by
  obtain ⟨a,rfl⟩ := u
  obtain ⟨b,rfl⟩ := v
  exact ⟨b ++ a,by simp⟩
theorem Adds.hit {C D q x} (v : Adds C D) (w : Hit C q x) : Hit D q x := by
  obtain ⟨a,rfl⟩ := v
  exact List.mem_append_right a w

def Fills (n : Nat) := ∀ (q : Query) (x : Out q), old n q = .ok x →
  ∀ C, Valid C → ∃ D, Valid D ∧ Adds C D ∧ Hit D q x

theorem layer {n} (sub : Fills n) {α} (p : Plan α) (x : α) (r : test n p = .ok x)
    (C) (h : Valid C) : ∃ D, Valid D ∧ Adds C D ∧ Served D p x := by
  induction p generalizing C with
  | done a =>
    rw [test] at r
    cases r
    exact ⟨C,h,.refl _,.done⟩
  | ask q k ih =>
    rw [test] at r
    cases e : old n q with
    | error => rw [e] at r; contradiction
    | ok y =>
      rw [e] at r
      obtain ⟨D,d,u,w⟩ := sub q y e C h
      obtain ⟨F,f,v,t⟩ := ih y r D d
      exact ⟨F,f,u.trans v,.ask (v.hit w) t⟩

theorem fill (n : Nat) : Fills n := by
  induction n with
  | zero => exact fun _ x r => (noZero ⟨x,r⟩).elim
  | succ n ih =>
    intro q x r C h
    by_cases hit : ∃ y, Hit C q y
    · exact ⟨C,h,.refl _,reuse h r hit⟩
    have e := r
    rw [unfoldOld] at e
    obtain ⟨D,d,u,w⟩ := layer ih (body q) x e C h
    by_cases found : ∃ y, Hit D q y
    · exact ⟨D,d,u,reuse d r found⟩
    exact ⟨_,.record d (fun y hy => found ⟨y,hy⟩) w ⟨_,r⟩,
      u.trans ⟨[_],rfl⟩,List.mem_cons_self⟩

#print axioms fill
end Witness

/-! An existence witness, not an executable normalizer. Entries whose result
is syntax carry a number. The decoded cache is quantified only in proofs. -/
namespace Witness
open Yuta.Decision.Direct

inductive Entry where
  | eval (g : List Val) (t : Expr) (v : Val)
  | dispatch (g : List Val) (k : String) (p : List (List Bool)) (m : Expr) (bs : List Expr) (x v : Val)
  | read (d : Nat) (v : Val) (i : Nat)
  | normalize (t : Expr) (i : Nat)

inductive Rep (G : Graph) : Sigma Out → Entry → Prop where
  | eval : Rep G ⟨.eval g t,v⟩ (.eval g t v)
  | dispatch : Rep G ⟨.dispatch g k p m bs x,v⟩ (.dispatch g k p m bs x v)
  | read : Has G i t → Rep G ⟨.read d v,t⟩ (.read d v i)
  | normalize : Has G i u → Rep G ⟨.normalize t,u⟩ (.normalize t i)

inductive Listed (G : Graph) : Cache → List Entry → Prop where
  | nil : Listed G [] []
  | cons : Rep G e r → Listed G C rs → Listed G (e::C) (r::rs)

theorem Listed.extend {G H C rs} (h : Listed G C rs) (u : Grows G H) : Listed H C rs := by
  induction h with
  | nil => exact .nil
  | cons a _ ih =>
    refine .cons ?_ ih
    cases a with
    | eval => exact .eval
    | dispatch => exact .dispatch
    | read p => exact .read (keep u p)
    | normalize p => exact .normalize (keep u p)

theorem Listed.get {G C rs e} (h : Listed G C rs) (m : e ∈ C) : ∃ r, Rep G e r := by
  induction h with
  | nil => contradiction
  | cons a _ ih =>
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨_,a⟩
    · exact ih m

theorem encode (G) (h : Good G) (e : Sigma Out) :
    ∃ H r, Good H ∧ Grows G H ∧ Rep H e r := by
  obtain ⟨q,x⟩ := e
  cases q with
  | eval => exact ⟨_,_,h,.refl _,.eval⟩
  | dispatch => exact ⟨_,_,h,.refl _,.dispatch⟩
  | read =>
    obtain ⟨H,i,k,u,w⟩ := put x G h
    exact ⟨H,_,k,u,.read w⟩
  | normalize =>
    obtain ⟨H,i,k,u,w⟩ := put x G h
    exact ⟨H,_,k,u,.normalize w⟩

theorem store {G C D rs} (h : Good G) (l : Listed G C rs) (u : Adds C D) :
    ∃ H more, Good H ∧ Grows G H ∧ Listed H D (more ++ rs) := by
  obtain ⟨L,rfl⟩ := u
  induction L with
  | nil => exact ⟨_,[],h,.refl _,l⟩
  | cons e _ ih =>
    obtain ⟨H,more,k,v,p⟩ := ih
    obtain ⟨K,r,g,w,a⟩ := encode H k e
    exact ⟨K,r::more,g,v.trans w,.cons a (p.extend w)⟩

abbrev Table := Graph × List Entry
def OK (s : Table) := Good s.1 ∧ ∃ C, Valid C ∧ Listed s.1 C s.2
def Ext (s r : Table) := Grows s.1 r.1 ∧ ∃ more, r.2 = more ++ s.2

theorem insert {s} (g : OK s) (t : Expr) :
    ∃ r : Table × Nat, OK r.1 ∧ Ext s r.1 ∧ Has r.1.1 r.2 t := by
  obtain ⟨h,C,v,l⟩ := g
  obtain ⟨G,i,k,u,w⟩ := put t s.1 h
  exact ⟨((G,s.2),i),⟨k,C,v,l.extend u⟩,⟨u,[],rfl⟩,w⟩

def ReadyAt (s : Table) (i : Nat) := OK s ∧ ∃ t, Has s.1 i t ∧ Yuta.Metatheory.SN t

theorem finish {s i} (h : ReadyAt s i) :
    ∃ r : Table × Nat, OK r.1 ∧ Ext s r.1 ∧
      ∀ t, Has s.1 i t → ∀ sn : Yuta.Metatheory.SN t, Has r.1.1 r.2 (nf t sn) := by
  obtain ⟨⟨g,C,v,l⟩,t,p,sn⟩ := h
  obtain ⟨n,e⟩ := computed sn
  obtain ⟨D,d,u,m⟩ := fill (n+1) (.normalize t) (nf t sn) e C v
  obtain ⟨G,more,k,w,a⟩ := store g l u
  obtain ⟨r,b⟩ := a.get (e := ⟨.normalize t,nf t sn⟩) m
  cases b with
  | normalize z =>
    rename_i j
    refine ⟨((G,more ++ s.2),j),⟨k,D,d,a⟩,⟨w,more,rfl⟩,?_⟩
    intro t' p' sn'
    have eq : t = t' := Option.some.inj (Eq.trans (Eq.symm p) p')
    cases eq
    exact z

open Classical in
noncomputable def witness : Sharing where
  Table := Table
  start := ([],[])
  term s i := (decode s.1)[i]?
  Good := OK
  Grows := Ext
  put s t := if h : OK s then (insert h t).choose else (s,0)
  nf s i := if h : ReadyAt s i then some (finish h).choose else none
  good := ⟨.empty,[],.nil,.nil⟩
  grows h p := keep h.1 p
  once h p q := once h.1 p q
  put_term := by
    intro s t s' i h e
    rw [dite_eq_left h] at e
    have spec := (insert h t).choose_spec
    rw [e] at spec
    exact spec
  nf_term := by
    intro s i t h p sn
    have a : ReadyAt s i := ⟨h,t,p,sn⟩
    rw [dite_eq_left a]
    obtain ⟨g,w,b⟩ := (finish a).choose_spec
    exact ⟨_,_,rfl,g,w,b t p sn⟩

theorem sharing : Nonempty Sharing := ⟨witness⟩

#print axioms sharing
end Witness

namespace Witness
open Yuta.Term

theorem sharing_same (S : Sharing) {T₁ T₂ a b i j} (x : SN a) (y : SN b)
    (p : S.term T₁ i = some (nf a x)) (q : S.term T₂ j = some (nf b y))
    (g₂ : S.Grows T₁ T₂) (h : S.Good T₂) :
    (i == j) = same a b x y := by
  have w := S.grows g₂ p
  apply Bool.eq_iff_iff.mpr
  rw [Total.same,Bool.or_eq_true,beq_iff_eq,beq_iff_eq,beq_iff_eq]
  constructor
  · rintro rfl
    exact .inr (Option.some.inj (w.symm.trans q))
  · rintro (rfl|e)
    · exact S.once h w q
    · rw [e] at w
      exact S.once h w q

#print axioms sharing_same
end Witness

/-! Even sharing identical open subterms cannot compress distinct paths.
A closed simply typed family, using only two constructors and beta. -/
namespace Growth
open Yuta.Metatheory.Compute Yuta.Typing
def row : Row := ⟨[.child .index [],.child .index []],[]⟩
def dataT : Decl := ⟨"T",0,none,⟨[],[⟨[],[]⟩,row]⟩⟩
def d : Sig := ({} : Sig).data dataT
def T := Expr.fam "T" []
def z := Expr.intro "T" 0 []
def node (a b : Expr) := Expr.intro "T" 1 [a,b]
def left (x) := node z x
def right (x) := node (node z z) x
def F := Expr.pi .many .index T T
def fn := Expr.lam .many .index
def both (h x) := node (.app h (left x)) (.app h (right x))
def twice := fn F (fn T (both (.var 1) (.var 0)))
def iter : Nat → Expr
  | 0 => fn T (.var 0)
  | n+1 => .app twice (iter n)
def input (n) := Expr.app (iter n) z
def tree : Nat → Expr → Expr
  | 0,x => x
  | n+1,x => node (tree n (left x)) (tree n (right x))

theorem linearSize (n) : sizeOf (input n) = sizeOf (input 0) + n * (1 + sizeOf twice) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [input,iter,Nat.succ_mul,Expr.app.sizeOf_spec] at ih ⊢
    omega

theorem declared : Declared d := by
  refine .data .nil (f := dataT) ⟨by decide,rfl,rfl⟩ (by decide) ?_ True.intro True.intro ?_
  · simp [dataT,row,familyScoped,scopedTel,fixedAt,Yuta.Term.motiveTy,mapVars,Field.binding,rowClosed]
  · intro r m
    simp [dataT] at m
    rcases m with rfl|rfl
    · exact .nil
    · exact ⟨.nil,.nil,.nil⟩

variable {g : Ctx} {a b : Expr}
theorem typeT (g) : Types d g T (.univ 0) := .fam (f := dataT) rfl .nil
theorem zero (g) : Types d g z T := .intro (f := dataT) (row := ⟨[],[]⟩) rfl rfl .nil
theorem pairTy (u : Types d g a T) (v : Types d g b T) : Types d g (node a b) T := by
  refine .intro (f := dataT) (row := row) rfl rfl (.cons ?_ (.cons ?_ .nil))
  · simpa [T,Field.binding,runEmpty] using u
  · simpa [T,Field.binding,Yuta.Term.subst,mapVars] using v
theorem call {A B} (p : Types d g a (.pi .many .index A B)) (q : Types d g b A)
    (e : Yuta.Term.subst [b] B = B) : Types d g (.app a b) B := by
  have h := Derivation.app (resolve := Selected) (conversion := true) p (Join.refl _) (.cons (by simpa [runEmpty] using q) .nil)
  rw [e] at h
  exact h

theorem iterTy (n) : Types d [] (iter n) F := by
  have atT {G} : Types d (Binder.index T::G) (.var 0) T := by
    simpa [Binder.index,T,lift,mapVars] using
      (Derivation.var (resolve := Selected) (conversion := true) (d := d) (g := Binder.index T::G) (i := 0) (b := .index T) rfl)
  induction n with
  | zero => exact .lam (typeT _) atT
  | succ n ih =>
    have h : Types d [.index T,.index F] (.var 1) F := by
      simpa [Binder.index,T,F,lift,mapVars] using
        (Derivation.var (resolve := Selected) (conversion := true) (d := d) (g := [.index T,.index F]) (i := 1) (b := .index F) rfl)
    have u : Types d [] twice (.pi .many .index F F) :=
      .lam (.pi (typeT _) (typeT _)) (.lam (typeT _)
        (pairTy (call h (pairTy (zero _) atT) (by simp [T,Yuta.Term.subst,mapVars]))
          (call h (pairTy (pairTy (zero _) (zero _)) atT) (by simp [T,Yuta.Term.subst,mapVars]))))
    exact call u ih (by simp [T,F,Yuta.Term.subst,mapVars])

theorem terminates (n) : SN (input n) :=
  strong declared .nil (call (iterTy n) (zero _) (by simp [T,Yuta.Term.subst,mapVars]))

theorem expands (n x) : Star (.app (iter n) x) (tree n x) := by
  induction n generalizing x with
  | zero =>
    have r : Red (.app (iter 0) x) (Yuta.Term.subst [x] (.var 0)) := .beta
    simp [Yuta.Term.subst,mapVars,lift_zero] at r
    exact .cons r.par .refl
  | succ n ih =>
    have r : Red (iter (n+1)) (Yuta.Term.subst [iter n] (fn T (both (.var 1) (.var 0)))) := .beta
    simp [← runPlug,fn,T,both,left,right,node,z,up,plug] at r
    have s : Red (.app (fn T (both (lift 1 (iter n)) (.var 0))) x)
        (Yuta.Term.subst [x] (both (lift 1 (iter n)) (.var 0))) := .beta
    simp [both,← runPlug,left,right,node,z,plug] at s
    rw [runPlug,dropOne] at s
    refine .cons (.app r.par (.same _)) (.cons s.par ?_)
    exact Stars.under (Yuta.Paired.cons (ih (left x)) (.cons (ih (right x)) .nil))
      (.intro "T" 1) (fun h => .intro h)

theorem normal (n) : Total.nf (input n) (terminates n) = tree n z := by
  obtain ⟨r,h⟩ := Total.reaches (terminates n)
  apply Yuta.Metatheory.Compute.unique (r.join.symm.trans (expands n z).join) h
  have aux (m x) (e : settled x = true) : settled (tree m x) = true := by
    induction m generalizing x with
    | zero => exact e
    | succ m ih =>
      have l := ih (left x) (by simp [left,node,z,settled,e])
      have r := ih (right x) (by simp [right,node,z,settled,e])
      simp [tree,node,settled,l,r]
  exact aux n z (by simp [z,settled])

def paths : Nat → Expr → List Expr
  | 0,x => [x]
  | n+1,x => paths n (left x) ++ paths n (right x)

theorem count (n x) : (paths n x).length = 2^n := by
  induction n generalizing x with
  | zero => simp [paths]
  | succ n ih => simp [paths,ih,Nat.pow_succ,Nat.mul_two]

theorem disjoint (n) {x y t} (a : t ∈ paths n x) (b : t ∈ paths n y) : x = y := by
  induction n generalizing x y with
  | zero => simp [paths] at a b; exact a.symm.trans b
  | succ n ih =>
    simp only [paths,List.mem_append] at a b
    rcases a with a|a <;> rcases b with b|b <;>
      have e := ih a b <;> simp [left,right,node,z] at e <;> assumption

theorem distinct (n x) : (paths n x).Nodup := by
  induction n generalizing x with
  | zero => simp [paths]
  | succ n ih =>
    rw [paths,List.nodup_append]
    refine ⟨ih _,ih _,?_⟩
    intro t h u k e
    subst u
    have p := disjoint n h k
    simp [left,right,node,z] at p

open Witness in
theorem children {G a b} (h : Witness.Good G) (m : node a b ∈ decode G) :
    a ∈ decode G ∧ b ∈ decode G := by
  induction h with
  | empty => contradiction
  | @add G c _ refs _ ih =>
    rw [appended,Witness.extend] at m ⊢
    rcases List.mem_append.mp m with old|new
    · exact ⟨List.mem_append_left _ (ih old).1,List.mem_append_left _ (ih old).2⟩
    have e := List.mem_singleton.mp new
    cases c <;> simp [node,Cell.view] at e
    rename_i name j is fresh
    have aux (x) (p : x ∈ is.map (valAt (decode G))) : x ∈ decode G := by
      obtain ⟨i,m,rfl⟩ := List.mem_map.mp p
      have lt := refs i m
      simp [valAt,List.getElem?_eq_getElem lt]
    have f := e.2.2
    exact ⟨List.mem_append_left _ (aux a (by rw [← f]; simp)),
           List.mem_append_left _ (aux b (by rw [← f]; simp))⟩

open Witness in
theorem lowerBound (n) {G i} (h : Witness.Good G)
    (m : Has G i (Total.nf (input n) (terminates n))) : 2^n ≤ G.length := by
  rw [normal] at m
  have part (k x) (r : tree k x ∈ decode G) : paths k x ⊆ decode G := by
    induction k generalizing x with
    | zero => simpa [paths,tree] using r
    | succ k ih =>
      rw [tree] at r
      obtain ⟨l,u⟩ := children h r
      intro t p
      rcases List.mem_append.mp p with p|p
      · exact ih _ l p
      · exact ih _ u p
  have len : (decode G).length = G.length := by
    clear m part
    induction h with
    | empty => rfl
    | add _ _ _ ih => simp [appended,Witness.extend,ih]
  rw [← len,← count n z]
  exact List.Nodup.length_le_of_subset (distinct n z) (part n z (List.mem_iff_getElem?.mpr ⟨i,m⟩))

open YutaUsage in
theorem doubleUse : Fits .linear (1 : D) ∧ ¬ Fits .linear ((1 : D) + 1) := by
  decide

open YutaUsage Yuta.Admission in
/-- Two edges to one cached variable in a constructor's field list. -/
theorem twoEdges :
    let b : Grant := .linear
    let g : Ctx := [⟨b,T⟩]
    let cached := fun (x : Expr) (_ : x ∈ [Expr.var 0,.var 0]) (live : Bool) =>
        Allow ({} : Column) g live x
    Fits b (delta 0 0) ∧
      (∃ u, actual true [b,b] [.var 0,.var 0] cached u) ∧
      ∀ u, actual true [b,b] [.var 0,.var 0] cached u → ¬ Fits b (u 0) := by
  dsimp only
  refine ⟨doubleUse.1,?_,?_⟩
  · simp only [actual,thenR,yields]
    exact ⟨_,_,.useVar (by decide),_,⟨_,.useVar (by decide),_,rfl,rfl⟩,rfl⟩
  · intro u h
    simp [actual,thenR,yields] at h
    obtain ⟨_,a,_,⟨_,b,rfl⟩,rfl⟩ := h
    cases a
    cases b
    exact doubleUse.2

#print axioms linearSize
#print axioms twoEdges
#print axioms lowerBound
#print axioms doubleUse
end Growth

end Research.Sharing
