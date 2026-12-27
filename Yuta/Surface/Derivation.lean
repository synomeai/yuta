import Yuta.Surface.Here
import Yuta.Surface.Names

/-! Declarative readings of variables, local applications and local bindings.
The judgement keeps the equations used for conversion. It has no parameter
for a kernel interpretation, a case, or a table of waiting functions. -/
namespace Surface.Reread
open UK2 UK3
open _root_.Param (Sig)
open OneContext.Moves (Ev)
variable {s : Sig} {M : Marks} {all : List Module}

/-- What is equal at every argument has the same values. -/
theorem At.meets {A l r} (h : Meets s A l r) : ∀ {K w}, At s M all K w r A → At s M all K w l A := by
  induction h with
  | same e => exact fun j => j.conv e (.refl _)
  | each e _ ih =>
    intro K w j
    have j := j.conv (.refl _) e.symm
    refine At.conv ?_ (.refl _) e
    rcases j.ofPi with ⟨rfl,p⟩ | ⟨_,_,_,_,rfl⟩
    · exact .proof p
    · rw [At.eq]
      refine .fn (.refl _) fun {k' m' X B} e' J n lt w u r sh i a ap => ?_
      obtain ⟨eX,eB⟩ := e'.ofPi
      have i' := i.conv eX.symm
      exact (ih u sh i' (j.app lt sh i' (a.conv (.refl _) eX) ap)).conv (.refl _) (eB.inst (.refl _)).symm

end Surface.Reread

namespace Surface.Reread.Derivation
open UK2 UK3
open OneContext.Moves (Shut El Ev)
open Meaning (evalAt applyAt)
open _root_.Param (Sig Declared)

abbrev Context := List (String × Expr × Expr)
structure Equations where
  defs : List (String × Expr)
  facts : List (Expr × Expr)

def equations (v : View) (c : Case) : Equations := ⟨v.w.defs,c.facts⟩

inductive Converts (E : Equations) : Expr → Expr → Prop where
  | refl : Converts E a a
  | normal : settleIn E.defs E.facts a = .ok u → Converts E a u
  | symm : Converts E a b → Converts E b a
  | trans : Converts E a b → Converts E b d → Converts E a d

mutual
  inductive Reading (E : Equations) : Context → Syn → Expr → Expr → Prop where
    | var : Γ.lookup x = some (t,a) → Reading E Γ (.name p x []) t a
    | call : Γ.lookup x = some (f,a) → Spine E Γ f a xs t b →
        Reading E Γ (.call p (.name q x []) xs) t b
    | bind : Reading E Γ e u a → Reading E ((x,u,a)::Γ) rhs t b →
        Reading E Γ (.bind p m (.var q x) none e rhs) t b
    | conv : Reading E Γ e t a → Converts E a b → Reading E Γ e t b
  inductive Spine (E : Equations) : Context → Expr → Expr → List Syn → Expr → Expr → Prop where
    | nil : Spine E Γ f a [] f a
    | cons : Converts E a (.pi k m d B) → Reading E Γ x u d →
        Spine E Γ (.app f u) (UK2.subst [u] B) xs t b → Spine E Γ f a (x::xs) t b
end

/-- A syntactic fragment, specified without executing the reader. -/
inductive Local : List String → Syn → Prop where
  | var : x ∈ names → Local names (.name p x [])
  | call : x ∈ names → (∀ y ∈ xs, Local names y) → Local names (.call p (.name q x []) xs)
  | bind : Local names e → Local (x::names) rhs → Local names (.bind p m (.var q x) none e rhs)

/-- The extraction lemma also rules out requests in this fragment. -/
def Extract (v : View) (c : Case) (r : R α) (P : α → Prop) : Prop :=
  match r v c with
  | .ok (x,d) => d = c ∧ P x
  | .error e => ∃ m, e = .wrong m

section
variable {v : View} {c d : Case} {r : R α} {P : α → Prop} {Q : β → Prop}
  {n : Nat} {p : Pos} {a b f t u : Expr} {xs : List Syn} {e : Syn} {want : Option Expr}

theorem Extract.ok {x} (h : Extract v c r P) (q : r v c = .ok (x,d)) : d = c ∧ P x := by
  unfold Extract at h; rwa [q] at h

theorem Extract.error {z} (h : Extract v c r P) (q : r v c = .error z) : ∃ m, z = .wrong m := by
  unfold Extract at h; rwa [q] at h

theorem Extract.bind {k : α → R β} (h : Extract v c r P)
    (g : ∀ x, P x → Extract v c (k x) Q) : Extract v c (r >>= k) Q := by
  unfold Extract at h ⊢
  change (match Except.bind (r v c) (fun i => k i.1 v i.2) with
    | .ok (x,d) => d = c ∧ Q x | .error e => ∃ m, e = .wrong m)
  cases q : r v c with
  | error z => rw [q] at h; exact h
  | ok i =>
    rcases i with ⟨x,d⟩
    rw [q] at h
    obtain ⟨rfl,h⟩ := h
    exact g x h

theorem Extract.map {Q : α → Prop} (h : Extract v c r P)
    (g : ∀ x, P x → Q x) : Extract v c r Q := by
  unfold Extract at *
  split at h <;> simp_all

theorem Extract.pure {x} (h : P x) : Extract v c (pure x) P := ⟨rfl,h⟩
theorem Extract.stop {m} : Extract v c (throw (.wrong m)) P := ⟨m,rfl⟩
theorem Extract.read : Extract v c (read : R View) (· = v) := ⟨rfl,rfl⟩
theorem Extract.settle (a) : Extract v c (Reread.settle a) (Converts (equations v c) a) := by
  unfold Extract
  cases q : Reread.settle a v c with
  | ok i =>
    obtain ⟨u,d⟩ := i
    obtain ⟨h,k⟩ := runSettle q
    exact ⟨h,.normal k⟩
  | error z => exact ((Quiet.settle a) v c).2 _ q

theorem lookup {x} (h : x ∈ v.vars.map Prod.fst) : ∃ t a, v.vars.lookup x = some (t,a) := by
  cases eq : v.vars.lookup x with
  | none => exact (Surface.Names.unbound _ _ |>.mp eq h).elim
  | some z => exact ⟨_,_,rfl⟩

def Terms (n : Nat) := ∀ {v : View} {c : Case} {e want}, Local (v.vars.map Prod.fst) e →
  Extract v c (term n e want) (fun r => Reading (equations v c) v.vars e r.1 r.2)

def Applications (n : Nat) := ∀ {v : View} {c : Case} {p f a xs},
  (∀ x ∈ xs, Local (v.vars.map Prod.fst) x) →
  Extract v c (Reread.apply n p f a xs) (fun r => Spine (equations v c) v.vars f a xs r.1 r.2)

theorem applications (terms : Terms n) (apps : Applications n) : Applications (n+1) := by
  intro v c p f a xs h
  cases xs <;> rw [Reread.apply.eq_def] <;> dsimp only
  case nil => exact .pure .nil
  case cons x xs =>
    refine (Extract.settle _).bind fun ty eq => ?_
    split
    · refine (terms (h x (.head _))).bind fun ⟨u,b⟩ arg => ?_
      refine (Extract.settle _).bind fun _ left => (Extract.settle _).bind fun _ right => ?_
      split
      · rename_i same; cases eq_of_beq same
        exact (apps (fun y hy => h y (.tail _ hy))).map fun _ rest =>
          .cons eq (.conv arg (left.trans right.symm)) rest
      · exact .stop
    · exact .stop

theorem terms (smaller : Terms n) (apps : Applications n) : Terms (n+1) := by
  intro v c e want h
  cases h with
  | var mem =>
    obtain ⟨t,a,eq⟩ := lookup mem
    rw [term.eq_def]; dsimp only
    refine Extract.read.bind fun _ hv => ?_
    subst_vars
    simp only [local_,List.isEmpty_nil,↓reduceIte,eq]
    exact .pure (.var eq)
  | call mem args =>
    obtain ⟨f,a,eq⟩ := lookup mem
    rw [term.eq_def]; dsimp only
    refine Extract.read.bind fun _ hv => ?_
    subst_vars
    simp only [local_,List.isEmpty_nil,↓reduceIte,eq]
    exact (apps args).map fun _ spine => .call eq spine
  | bind hx hb =>
    rw [term.eq_def]; dsimp only
    refine (smaller hx).bind fun ⟨u,a⟩ val => ?_
    cases n with
    | zero => exact .stop
    | succ n =>
      rename_i _ x _ _ _ _ _
      exact (smaller (v := {v with vars := (x,u,a)::v.vars}) hb).map fun _ rhs =>
        .bind val rhs

theorem localExtract (n : Nat) : Terms n ∧ Applications n := by
  induction n with
  | zero => exact ⟨fun _ => .stop, fun _ => .stop⟩
  | succ n ih => exact ⟨terms ih.1 ih.2,applications ih.1 ih.2⟩

theorem checkExtract (h : Local (v.vars.map Prod.fst) e) :
    Extract v c (check n e a) (fun t => Reading (equations v c) v.vars e t a) := by
  cases n with
  | zero => exact .stop
  | succ n =>
    rw [check]
    refine ((localExtract n).1 h).bind fun ⟨u,b⟩ r => ?_
    dsimp only
    split
    · rename_i eq; cases eq_of_beq eq; exact .pure r
    · refine (Extract.settle _).bind fun _ l => (Extract.settle _).bind fun _ j => ?_
      split
      · rename_i eq; cases eq_of_beq eq; exact .pure (.conv r (l.trans j.symm))
      · exact .stop

variable {E : Equations} {Γ : Context} {s : Sig} {θ : SigMap} {M : Marks}
  {K N : Nat} {all : List Module} {home : String} {ρ : List (String × Meaning.Val)}
  {w : Meaning.Val}

structure Valid (θ : SigMap) (E : Equations) : Prop where
  closed : θ.Closed
  defs : Defines θ E.defs
  facts : Holds θ E.facts

theorem Converts.sound (h : Converts E a b) (g : Valid θ E) : Ev (θ.act a) (θ.act b) := by
  induction h with
  | refl => exact .refl _
  | normal q => exact settleSame g.closed g.defs g.facts q
  | symm _ ih => exact ih.symm
  | trans _ _ i j => exact i.trans j

/-- Membership and closedness required at applications. -/
structure Member (s : Sig) (θ : SigMap) (t a : Expr) : Prop where
  shut : Shut (θ.act t)
  el : El s.fams (θ.act t) (θ.act a)

def Members (s : Sig) (θ : SigMap) (Γ : Context) :=
  ∀ ⦃x t a⦄, Γ.lookup x = some (t,a) → Member s θ t a

theorem Members.cons (m : Members s θ Γ) (h : Member s θ t a) (x : String) :
    Members s θ ((x,t,a)::Γ) := by
  intro y u b q
  rw [List.lookup_cons] at q
  cases eq : y == x <;> rw [eq] at q
  · exact m q
  · cases q; exact h

theorem Member.conv (m : Member s θ t a) (h : Ev (θ.act a) (θ.act b)) :
    Member s θ t b := ⟨m.shut,m.el.conv h⟩

theorem Member.app {k m B} (ft : Member s θ f (.pi k m a B)) (u' : Member s θ u a)
    (cl : θ.Closed) : Member s θ (.app f u) (UK2.subst [u] B) := by
  have h := ft.el
  rw [SigMap.act] at h
  refine ⟨fun r => ?_,?_⟩
  · rw [SigMap.act,runApp,ft.shut,u'.shut]
  · rw [SigMap.act,SigMap.actSub cl]; exact h.app u'.el

theorem Reading.member (r : Reading E Γ e t a) (g : Valid θ E) (m : Members s θ Γ) :
    Member s θ t a := by
  induction r using Reading.rec
    (motive_2 := fun Γ f a _ t b _ => Members s θ Γ → Member s θ f a → Member s θ t b) with
  | var h => exact m h
  | call h _ ih => exact ih m (m h)
  | bind _ _ i j => exact j (m.cons (i m) _)
  | conv _ h i => exact (i m).conv (h.sound g)
  | nil => assumption
  | cons h _ _ i j m ft =>
    exact j m (((Member.conv ft (h.sound g))).app (i m) g.closed)

theorem Env.lookup {x} (env : Reread.Env s M all K θ ρ Γ) (l : Γ.lookup x = some (t,a)) :
    ∃ w, ρ.lookup x = some w ∧ At s M all K w (θ.act t) (θ.act a) := by
  rcases env.found (x := x) with ⟨_,no⟩ | ⟨w,t',a',eq,h,j⟩
  · rw [no] at l; cases l
  cases h.symm.trans l
  exact ⟨w,eq,j⟩

def Arguments (s : Sig) (θ : SigMap) (M : Marks) (all : List Module) (home : String)
    (Γ : Context) (f a : Expr) (xs : List Syn) (t b : Expr) :=
  ∀ {N m K ρ g ws w}, Members s θ Γ →
    Reread.Env s M all (K+m*(cost m+1)+cost N) θ ρ Γ →
    Member s θ f a → At s M all (K+m*(cost m+1)) g (θ.act f) (θ.act a) →
    xs.mapM (evalAt all N home ρ) = some ws → applyAt all m g ws = some w →
    At s M all K w (θ.act t) (θ.act b)

theorem Reading.sound (r : Reading E Γ e t a) (g : Valid θ E) (m : Members s θ Γ)
    (env : Reread.Env s M all (K+cost N) θ ρ Γ) (ev : evalAt all N home ρ e = some w) :
    At s M all K w (θ.act t) (θ.act a) := by
  induction r using Reading.rec
    (motive_2 := fun Γ f a xs t b _ => Arguments s θ M all home Γ f a xs t b)
    generalizing N K ρ w with
  | var h =>
    obtain ⟨z,l,j⟩ := Env.lookup env h
    cases N with
    | zero => cases ev
    | succ n =>
      rw [evalAt.eq_def] at ev
      simp only [local_,List.isEmpty_nil,↓reduceIte,l] at ev
      cases ev; exact j.down (Nat.le_add_right ..)
  | call h _ ih =>
    obtain ⟨z,l,j⟩ := Env.lookup env h
    cases N with
    | zero => cases ev
    | succ n =>
      rw [evalAt.eq_def] at ev
      simp only [local_,List.isEmpty_nil,↓reduceIte,l,Option.isNone_some,
        Bool.false_and,Bool.false_eq_true] at ev
      obtain ⟨y,q,rest⟩ := Option.bind_eq_some_iff.mp ev
      obtain ⟨ws,es,ap⟩ := Option.bind_eq_some_iff.mp rest
      have yz : z = y := by
        cases n with
        | zero => cases q
        | succ n =>
          rw [evalAt.eq_def] at q
          simpa [local_,l] using q
      subst y
      have le := costStep n
      exact ih m (env.down (by omega)) (m h) (j.down (by omega)) es ap
  | bind hx _ ix ib =>
    cases N with
    | zero => cases ev
    | succ n =>
      rw [evalAt.eq_def] at ev
      obtain ⟨u,ex,rest⟩ := Option.bind_eq_some_iff.mp ev
      obtain ⟨more,fit,eb⟩ := Option.bind_eq_some_iff.mp rest
      cases fit
      have le := costStep n
      have := Nat.zero_le (n*(cost n+1))
      exact ib (m.cons (hx.member g m) _) (.cons (ix m (env.down (by omega)) ex)
        (env.down (by omega))) eb
  | conv _ h ih => exact (ih m env ev).conv (.refl _) (h.sound g).symm
  | nil =>
    intro N j K ρ z ws w _ _ _ a es ap
    cases es
    rw [List.reverse_nil,applyNil] at ap; cases ap
    exact a.down (Nat.le_add_right ..)
  | @cons a k mode X B Γ x u f xs t b h arg _ ix rest =>
    intro N j K ρ z ws w m env ft a₀ es ap
    rw [List.mapM_cons] at es
    obtain ⟨wx,ex,es₁⟩ := Option.bind_eq_some_iff.mp es
    obtain ⟨ws',es',e⟩ := Option.bind_eq_some_iff.mp es₁
    cases e
    have ux := arg.member g m
    have fx := (ft.conv (h.sound g)).app ux g.closed
    have jx := ix m env ex
    have j' : At s M all (K+j*(cost j+1)) z (θ.act f) (.pi k mode (θ.act X) (θ.act B)) :=
      a₀.conv (.refl _) (by rw [← SigMap.act]; exact (h.sound g).symm)
    rcases j'.ofPi with ⟨rfl,pr⟩ | ⟨h',ρ',ps,bd,rfl⟩
    · rw [applyProof] at ap; cases ap
      refine rest m env fx (g := .proof) ?_ es' applyProof
      rw [SigMap.actSub g.closed]; exact .proof (pr.ofPi ux.shut ux.el)
    · obtain ⟨i,z,rfl,a₁,a₂⟩ := applySplit ap
      have le : cost i ≤ cost (i+1) := costMono (Nat.le_succ i)
      have big : K+i*(cost i+1)+cost (i+1) < K+(i+1)*(cost (i+1)+1) := by
        have : i*(cost i+1) ≤ i*(cost (i+1)+1) := Nat.mul_le_mul_left _ (by omega)
        rw [Nat.add_mul]; omega
      have y := j'.app big ux.shut ux.el (jx.down (by omega)) a₁
      refine rest m (env.down (by omega)) fx ?_ es' a₂
      rw [SigMap.actSub g.closed,SigMap.act]; exact y

variable {L : String → Prop}
def Scoped (L : String → Prop) (Γ : Context) :=
  ∀ ⦃x t a⦄, Γ.lookup x = some (t,a) → In L 0 t

theorem Scoped.cons (m : Scoped L Γ) (h : In L 0 t) (x : String) :
    Scoped L ((x,t,a)::Γ) := by
  intro y u b q
  rw [List.lookup_cons] at q
  cases eq : y == x <;> rw [eq] at q
  · exact m q
  · cases q; exact h

theorem Reading.scoped (r : Reading E Γ e t a) (m : Scoped L Γ) : In L 0 t := by
  induction r using Reading.rec
    (motive_2 := fun Γ f _ _ t _ _ => Scoped L Γ → In L 0 f → In L 0 t) with
  | var h => exact m h
  | call h _ ih => exact ih m (m h)
  | bind _ _ i j => exact j (m.cons (i m) _)
  | conv _ _ i => exact i m
  | nil => assumption
  | cons _ _ _ i j m ft => exact j m ⟨ft,i m⟩

theorem valid (g : Good L θ s v c) : Valid θ (equations v c) :=
  ⟨g.right.names.closed,g.right.defs,g.facts⟩

theorem members (m : Made L v c) (g : Good L θ s v c) : Members s θ v.vars :=
  fun _ _ _ h => ⟨g.shut (m.vars _ (lookupMem h)).1,g.vars _ (lookupMem h)⟩

attribute [local irreducible] deep

/-- Separate the successful leaf of an actual comparison from the
interpretation used to justify its equalities. -/
theorem leafWith {name y} (h : Local (v.vars.map Prod.fst) e)
    (ok : everywhere 256 (sameBody p name e a t) v c = .ok y)
    (unused : ∀ {u}, Reading (equations v c) v.vars e u a → Unused c u) :
    ∃ u z, Reading (equations v c) v.vars e u a ∧
      check deep e a v c = .ok (u,c) ∧ equalAt deep a t u v c = .ok (true,z) := by
  have err : ∀ {q}, sameBody p name e a t v c = .error q → ∃ msg, q = .wrong msg := by
    intro q bad
    rcases sameBodyError bad with wrong | first
    · exact wrong
    unfold comparisonStart at first
    rcases runError first with bad | ⟨r,d,read,discarded⟩
    · exact (checkExtract h).error bad
    obtain ⟨same,j⟩ := (checkExtract h).ok read
    subst d
    exact (unused j).looks.2 (by
      change Except.bind (equal deep t r v c) (fun j => .ok ((),j.2)) = .error q at discarded
      cases o : equal deep t r v c <;> rw [o] at discarded <;> cases discarded
      exact o)
  cases everywhereCovers ok with
  | never bad | opened bad => obtain ⟨_,w⟩ := err bad; cases w
  | holds run =>
    unfold sameBody at run
    obtain ⟨u,d,read,ending⟩ := runBind.mp run
    obtain ⟨same,j⟩ := (checkExtract h).ok read
    subst d
    obtain ⟨b,z,eq,finish⟩ := runBind.mp ending
    split at finish
    · rename_i yes; subst b; exact ⟨u,z,j,read,eq⟩
    · exact (((Quiet.bind (B := fun _ _ _ => False) .read fun _ => (Quiet.settle _).bind fun _ =>
        Quiet.bind .read fun _ => (Quiet.settle _).bind fun _ => .wrong) _ _).1 _ _ finish).2.elim

theorem leaf {name y} (h : Local (v.vars.map Prod.fst) e)
    (ok : everywhere 256 (sameBody p name e a t) v c = .ok y)
    (st : c.waiting = []) :
    ∃ u z, Reading (equations v c) v.vars e u a ∧
      check deep e a v c = .ok (u,c) ∧ equalAt deep a t u v c = .ok (true,z) :=
  leafWith h ok (fun _ => .empty st)

/-- The entries restored by a retry are immaterial for this source.
Neither their bodies nor a denotation of any of them are required. -/
theorem carried {ws name y} (h : Local (v.vars.map Prod.fst) e)
    (ok : everywhere 256 (sameBody p name e a t) v (c.keep ws) = .ok y)
    (st : c.waiting = []) (keys : ∀ f ∈ ws, ∃ i, f.name = waitName i)
    (m : Made L v c) :
    ∃ u, Reading (equations v c) v.vars e u a ∧
      Comparison v.bodies v.w.defs c.facts c.next a t u := by
  have slot : ∀ k, Waits (c.keep ws) k → ∃ i, k = waitName i := by
    intro k w
    obtain ⟨f,mem,rfl⟩ := List.mem_map.mp (List.contains_iff_mem.mp w)
    exact keys f mem
  have apart : ∀ k, L k → ¬ Waits (c.keep ws) k := by
    intro k l w
    obtain ⟨i,rfl⟩ := slot k w
    have := m.reserved.live i l
    simp [st] at this
  have fresh : ∀ i, ¬ Waits (c.keep ws) (freshName i) := by
    intro i w
    obtain ⟨j,eq⟩ := slot _ w
    exact waitFresh eq.symm
  have scope : Scoped L v.vars := fun _ _ _ l => (m.vars _ (lookupMem l)).1
  have unused : ∀ {u}, Reading (equations v (c.keep ws)) v.vars e u a → Unused (c.keep ws) u :=
    fun j => .apart (j.scoped scope) m.facts apart fresh
  obtain ⟨u,_,j,_,eq⟩ := leafWith h ok unused
  exact ⟨u,j,(unused j).comparison eq⟩

theorem carriedRight {ws name y} (h : Local (v.vars.map Prod.fst) e)
    (ok : everywhere 256 (sameBody p name e a t) v (c.keep ws) = .ok y)
    (st : c.waiting = []) (keys : ∀ f ∈ ws, ∃ i, f.name = waitName i)
    (m : Made L v c) (g : Good L θ s v c)
    (kt : In L 0 t) (ka : In L 0 a) (ty : OneContext.Moves.Ty s.fams (θ.act a))
    (env : Reread.Env s M all (K+cost N) θ ρ v.vars) (ev : evalAt all N home ρ e = some w) :
    At s M all K w (θ.act t) (θ.act a) := by
  obtain ⟨u,j,eq⟩ := carried h ok st keys m
  have scope : Scoped L v.vars := fun _ _ _ l => (m.vars _ (lookupMem l)).1
  exact At.meets (eq.sound rfl rfl m g kt (j.scoped scope) ka ty)
    (j.sound (valid g) (members m g) env ev)

theorem compared {name y} (h : Local (v.vars.map Prod.fst) e)
    (ok : everywhere 256 (sameBody p name e a t) v c = .ok y)
    (st : c.waiting = []) (m : Made L v c) (g : Good L θ s v c)
    (kt : In L 0 t) (ka : In L 0 a) (ty : OneContext.Moves.Ty s.fams (θ.act a)) :
    ∃ u, Reading (equations v c) v.vars e u a ∧ check deep e a v c = .ok (u,c) ∧
      Meets s (θ.act a) (θ.act t) (θ.act u) := by
  obtain ⟨u,z,j,read,eq⟩ := leaf h ok st
  have scope : Scoped L v.vars := fun _ _ _ l => (m.vars _ (lookupMem l)).1
  exact ⟨u,j,read,equalAtSame st eq m g kt (j.scoped scope) ka ty⟩

theorem right {name y} (h : Local (v.vars.map Prod.fst) e)
    (ok : everywhere 256 (sameBody p name e a t) v c = .ok y)
    (st : c.waiting = []) (m : Made L v c) (g : Good L θ s v c)
    (kt : In L 0 t) (ka : In L 0 a) (ty : OneContext.Moves.Ty s.fams (θ.act a))
    (env : Reread.Env s M all (K+cost N) θ ρ v.vars) (ev : evalAt all N home ρ e = some w) :
    At s M all K w (θ.act t) (θ.act a) := by
  obtain ⟨_,j,_,eq⟩ := compared h ok st m g kt ka ty
  exact At.meets eq (j.sound (valid g) (members m g) env ev)

end

/-- A declaration under its binders. The caller supplies the definitions
used to expose parameter types. The owner supplies those used by the body. -/
inductive Under (caller own : List (String × Expr)) (δ : UK3.Names.Bodies)
    (facts : List (Expr × Expr)) (src : Syn) :
    Nat → Context → List String → Expr → Expr → Prop where
  | done : Reading ⟨own,facts⟩ Γ src r a → Comparison δ own facts i a t r →
      Under caller own δ facts src i Γ [] a t
  | bind : settleIn caller facts a = .ok (.pi k m X B) →
      Under caller own δ facts src (i+1) ((x,.global (freshName i),X)::Γ) xs
        (UK2.subst [.global (freshName i)] B) (.app t (.global (freshName i))) →
      Under caller own δ facts src i Γ (x::xs) a t

variable {v : View} {c : Case} {p : Pos} {a t : Expr} {e : Syn}
  {Γ : Context} {s : Sig} {θ : SigMap} {M : Marks} {L : String → Prop}
  {K : Nat} {all : List Module} {home : String} {ρ : List (String × Meaning.Val)}
  {names : List String} {own : View}
theorem enterExtract {name y}
    (h : Local (names.reverse ++ Γ.map Prod.fst) e) (st : c.waiting = [])
    (q : enter p name own e names a t Γ v c = .ok y) :
    Under v.w.defs own.w.defs own.bodies c.facts e c.next Γ names a t := by
  induction names generalizing c Γ a t with
  | nil =>
    have ok : everywhere 256 (sameBody p name e a t) {own with vars := Γ} c = .ok y := q
    obtain ⟨u,_,j,_,eq⟩ := leaf (by simpa using h) ok st
    exact .done j (comparisonOf (v := {own with vars := Γ}) st eq)
  | cons x xs ih =>
    rw [enter] at q
    obtain ⟨A,d,p₁,q₁⟩ := runBind.mp q
    obtain ⟨same,eq⟩ := runSettle p₁
    subst d
    split at q₁
    · rename_i k m X B
      obtain ⟨_,_,p₂,q₂⟩ := runBind.mp q₁
      rw [runFresh] at p₂; cases p₂
      refine .bind eq (ih (c := c.more X) ?_ st q₂)
      simpa using h
    · cases q₁

theorem Under.sound {facts i} (h : Under v.w.defs own.w.defs own.bodies facts e i Γ names a t)
    (hi : i = c.next) (hf : facts = c.facts)
    (Hu : Here s M L θ v c) (H : Here s M L θ {own with vars := Γ} c)
    (ka : IsTy s (One θ) L a) (kt : In L 0 t) (env : Reread.Env s M all K θ ρ Γ) :
    (names = [] → ∀ {J N o}, J+cost N < K → evalAt all N home ρ e = some o →
      At s M all J o (θ.act t) (θ.act a)) ∧
    (names ≠ [] → At s M all K (.fn home ρ names e) (θ.act t) (θ.act a)) := by
  induction h generalizing c L θ ρ K with
  | @done Γ _ _ i _ read agree =>
    subst i facts
    refine ⟨fun _ J N o lt ev => ?_,fun e => (e rfl).elim⟩
    have scope : Scoped L Γ := fun _ _ _ l => (H.made.vars _ (lookupMem l)).1
    have eq := agree.sound (v := {own with vars := Γ}) rfl rfl H.made H.good kt
      (read.scoped scope) ka.live (ka.mean θ rfl)
    exact At.meets eq (read.sound (valid (v := {own with vars := Γ}) H.good) (members H.made H.good)
      (env.down (Nat.le_of_lt lt)) ev)
  | @bind a k₁ m₁ X B i n₁ vars xs t eq _ ih =>
    subst i facts
    refine ⟨fun e => (by cases e),fun _ => ?_⟩
    have ea := settleSame Hu.good.fits.names.closed Hu.good.fits.defs Hu.good.facts eq
    have ka' := settleIn' (fun k t e => (Hu.made.known.defs k t e).2.mono Hu.made.plain)
      Hu.made.facts eq ka.live
    have kP := ka.one ka' ea
    obtain ⟨kX,_⟩ := kP.dom H.closed
    refine At.conv ?_ (.refl _) ea
    have ty := kP.mean θ rfl
    have eP : θ.act (.pi k₁ m₁ X B) = .pi k₁ m₁ (θ.act X) (θ.act B) := by rw [SigMap.act]
    rw [eP] at ty ⊢
    rw [At.eq]
    refine .fn (.refl _) fun {k' m' X' B'} e J N lt w u' r sh j wj ap => ?_
    obtain ⟨eX,eB⟩ := e.ofPi
    have j := j.conv eX.symm
    have wj := wj.conv (.refl _) eX
    have x := extSet H.made θ u'
    have at_ : (SigMap.set θ (freshName c.next) u').act (.global (freshName c.next)) = u' := by rw [SigMap.act,setHere]
    have sub : ∀ k, L k → More L c k := fun _ => .inl
    have H₁ := H.more kX.live sh j
    have tB : (SigMap.set θ (freshName c.next) u').act (UK2.subst [.global (freshName c.next)] B) = UK2.subst [u'] (θ.act B) := by
      rw [SigMap.actSub (H₁.closed _ rfl),List.map_cons,List.map_nil,at_,x.act ka'.2]
    have vs : Vars s (One (SigMap.set θ (freshName c.next) u')) (More L c) [(n₁,.global (freshName c.next),X)] :=
      oneVar ⟨.inr rfl,kX.live.mono sub,fun _ e => by cases e; rw [at_,x.act kX.live]; exact j⟩
    have next := fun {K'} (le : K' ≤ J+cost N) => ih (K := K') (ρ := (n₁,w)::ρ) (c := c.more X) rfl rfl (Hu.more kX.live sh j) (H₁.within vs)
      ⟨liveSub (seen := [.global (freshName c.next)]) (ka'.2.mono sub) ⟨.inr rfl,trivial⟩,fun _ e => by cases e; rw [tB]; exact ty.ofPi.2 _ j⟩
      (show In (More L c) 0 (.app t (.global (freshName c.next))) from ⟨kt.mono sub,.inr rfl⟩)
      (.cons (by rw [at_,x.act kX.live]; exact wj.down le) ((env.down (Nat.le_trans le (Nat.le_of_lt lt))).on x H.made.vars))
    have done : At s M all J r ((SigMap.set θ (freshName c.next) u').act (.app t (.global (freshName c.next)))) ((SigMap.set θ (freshName c.next) u').act (UK2.subst [.global (freshName c.next)] B)) := by
      cases N with
      | zero => simp [applyAt] at ap
      | succ N =>
        have le : cost N < cost (N+1) := by have := costStep N; have := Nat.zero_le (N*(cost N+1)); omega
        rw [applyAt.eq_def] at ap
        dsimp only at ap
        split at ap
        · rename_i e; cases e
        · rename_i e; cases e
          obtain ⟨g₂,p,q⟩ := Option.bind_eq_some_iff.mp ap
          rw [applyNil] at q; cases q
          exact (next (Nat.le_refl _)).1 rfl (by omega) p
        · rename_i no e; cases e
          rw [applyNil] at ap; cases ap
          exact (next (K' := J) (by omega)).2 no
    rw [tB] at done
    refine done.conv ?_ (eB.inst (.refl _)).symm
    have : (SigMap.set θ (freshName c.next) u').act (.app t (.global (freshName c.next))) = .app (θ.act t) u' := by
      rw [SigMap.act,at_,x.act kt]
    rw [this]; exact .refl _

theorem entered {name y} (h : Local (names.reverse ++ Γ.map Prod.fst) e)
    (ok : enter p name own e names a t Γ v c = .ok y)
    (st : c.waiting = []) (Hu : Here s M L θ v c) (H : Here s M L θ {own with vars := Γ} c)
    (ka : IsTy s (One θ) L a) (kt : In L 0 t) (env : Reread.Env s M all K θ ρ Γ) :
    (names = [] → ∀ {J N o}, J+cost N < K → evalAt all N home ρ e = some o →
      At s M all J o (θ.act t) (θ.act a)) ∧
    (names ≠ [] → At s M all K (.fn home ρ names e) (θ.act t) (θ.act a)) :=
  (enterExtract h st ok).sound rfl rfl Hu H ka kt env

#print axioms localExtract
#print axioms checkExtract
#print axioms Reading.member
#print axioms Reading.sound
#print axioms carried
#print axioms carriedRight
#print axioms compared
#print axioms right
#print axioms enterExtract
#print axioms Under.sound
#print axioms entered

end Surface.Reread.Derivation






