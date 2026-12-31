import Yuta.Kernel.DataRenaming
import research.StructuralOrigin.Principal

/-! Copy requirements for declarations. The support theorems are existential.
They do not assert that a particular instrumented Walk emits these witnesses.
The final reconstruction theorem still needs evidence for the row terms. -/
namespace Yuta.Admission.Requirements
open Yuta.Term Yuta.Metatheory Yuta.Typing YutaUsage
variable {D : Fams} {f : Decl} {n s : List Nat} {i d p : Nat} {g : Ctx} {xs : List Expr}

open Yuta.Structural (Atom edges Clear exactEdges flatClear appendClear released)
abbrev Req := List Atom

/-- Substitute a list of requirements for each exposed variable. -/
def req (δ : Sig) (ρ : Nat → Req) (t : Expr) : Req :=
  (edges δ t).flatMap (fun a => a.elim [none] ρ)

theorem reqEq (δ : Sig) (u : Nat → Bool) (t : Expr) (ρ : Nat → Req) :
    Clear u (req δ ρ t) ↔ Yuta.Admission.copies δ (fun j => (ρ j).all (Yuta.Structural.released u)) t = true := by
  rw [req,flatClear,←exactEdges]
  unfold Clear
  apply forall_congr'
  intro x
  cases x <;> simp [Option.elim,Yuta.Structural.released,List.all_eq_true]

/-- Project local indices to parameter levels. -/
def project (p : Nat) (g : Ctx) (r : Req) : Req :=
  r.flatMap fun x => match x with
    | none => [none]
    | some j => if marks g j then (if g.length-1-j < p then [some (g.length-1-j)] else []) else [none]
abbrev holds (n : List Nat) := Clear (fun i => n.contains i)
def Keep (p : Nat) (n : List Nat) (g : Ctx) (u : Nat → Bool) :=
  ∀ j, marks g j = true → (g.length-1-j < p → g.length-1-j ∈ n) → u j = true

theorem shrink {u r} (a : Keep p n g u) (h : holds n (project p g r)) : Clear u r := by
  rw [holds,project,flatClear] at h
  rintro (_|j) m
  · simpa [Clear,released] using h none m
  · have step := h (some j) m
    by_cases b : marks g j = true
    · apply a j b
      intro l
      simpa [Clear,released,b,l] using step
    · simp [Clear,released,b] at step

variable {P Q : Ctx → Prop} {δ : Sig}
/-- A projected log from any reduct certifies copying in every context
that retains its requirements. No normal-form hypothesis is needed. -/
theorem Keep.copy {u t z} (k : Keep p n g u) (r : Star t z)
    (h : holds n (project p g (edges δ z))) : Copyable δ u t :=
  ⟨z,r,(exactEdges _ _ _).mp (shrink k h)⟩

def Supports (p : Nat) (g : Ctx) (P : Ctx → Prop) :=
  ∃ r : Req, holds (List.range p) r ∧ ∀ {n h}, Alike g h → Keep p n g (marks h) → holds n r → P h
theorem Supports.pure (k : ∀ h, Alike g h → P h) : Supports p g P :=
  ⟨[],by simp [holds,Clear],fun a _ _ => k _ a⟩
theorem Supports.map (x : Supports p g P) (k : ∀ h, Alike g h → P h → Q h) : Supports p g Q := by
  obtain ⟨r,a,b⟩ := x; exact ⟨r,a,fun e i m => k _ e (b e i m)⟩
theorem Supports.pair (x : Supports p g P) (y : Supports p g Q) :
    Supports p g (fun h => P h ∧ Q h) := by
  obtain ⟨r,a,b⟩ := x; obtain ⟨s,c,d⟩ := y
  refine ⟨r++s,(appendClear _ _ _).mpr ⟨a,c⟩,?_⟩
  intro n h e i m
  obtain ⟨left,right⟩ := (appendClear _ _ _).mp m
  exact ⟨b e i left,d e i right⟩
theorem Keep.cons {h : Ctx} (k : Keep p n g (marks h)) (b : Binder) :
    Keep p n (b::g) (marks (b::h)) := by
  intro j
  cases j with
  | zero => exact fun a _ => a
  | succ j =>
    intro q l
    apply k j q
    simpa only [List.length_cons,show g.length+1-1-(j+1)=g.length-1-j by omega] using l

theorem Supports.lift {b : Binder} (x : Supports p (b::g) P) : Supports p g (fun h => P (b::h)) := by
  obtain ⟨r,a,z⟩ := x
  exact ⟨r,a,fun e i m => z (congrArg (b.ty::·) e) (i.cons b) m⟩

theorem supportsCopy (p : Nat) {t} (a : Copyable δ (marks g) t) :
    Supports p g (fun h => Copyable δ (marks h) t) := by
  obtain ⟨z,red,c⟩ := a
  rw [←exactEdges] at c
  refine ⟨project p g (edges δ z),?_,fun _ i m => i.copy red m⟩
  rw [holds,project,flatClear]
  rintro (_|j) mem
  · cases c none mem
  · have yes : marks g j = true := c _ mem
    simp [yes,Clear,released]

abbrev Multi (m : Grant) := (m.logical == .many) = true

/-- When the mode does not require a copy, no premises are needed. -/
theorem supportsConditionalCopy (p : Nat) {C : Prop} {t} (q : C → Copyable δ (marks g) t) :
    Supports p g (fun h => C → Copyable δ (marks h) t) := by
  by_cases m : C
  · exact (supportsCopy p (q m)).map fun _ _ z _ => z
  · exact .pure fun _ _ h => (m h).elim

theorem supportsFill (p : Nat) (q : Filled δ g n xs) : Supports p g (fun h => Filled δ h n xs) := by
  induction n with
  | nil => exact .pure fun _ _ _ m => by cases m
  | cons j js ih =>
    have rest := ih fun i m => q i (by simp [m])
    cases eq : xs[j]? with
    | none =>
      exact rest.map fun _ _ z i m x a => by
        rcases List.mem_cons.mp m with rfl | m
        · simp [eq] at a
        · exact z i m x a
    | some t =>
      exact (rest.pair (supportsCopy p (q j (by simp) t eq))).map fun _ _ z i m x a => by
        rcases List.mem_cons.mp m with rfl | m
        · rw [eq,Option.some.injEq] at a; subst x; exact z.2
        · exact z.1 i m x a

/-- Transport all erased uses, including the argument and branch judgments. -/
def changeCtx (S : Scope) (h : Ctx) : Scope := {S with ctx := h}
def retag (S : Scope) (ms : List Grant) : Scope := {S with names := ms}

/-- A change of names alone needs no signature hypothesis. -/
private def Transport (p : Nat) (D : Fams) (S : Scope) (P : Scope → Prop) :=
  Supports p S.ctx fun h => Tidy D.sig ∨ S.ctx = h →
    ∀ ns : List Grant, S.names.length = ns.length → P (retag (changeCtx S h) ns)

private theorem transportUse (p : Nat) {S live t u} (z : Admit D S live t u) :
    live = false → Transport p D S (fun s => Admit D s live t u) := by
  have push {g h : Ctx} {b : Binder} (k : Tidy D.sig ∨ g = h) :
      Tidy D.sig ∨ b::g = b::h := k.imp_right (congrArg (b::·))
  have move {g h : Ctx} {t a} (e : Alike g h) (k : Tidy D.sig ∨ g = h) (j : Types D.sig g t a) :
      Types D.sig h t a := k.elim (fun ok => e.types ok j) (fun eq => eq ▸ j)
  induction z using Admit.induct
    (motive_2 := fun S live ms xs u _ => live = false → Transport p D S (fun s => Hands D s live ms xs u))
    (motive_3 := fun S live i k cs bs _ => live = false → Transport p D S (fun s => Branches D s live i k cs bs)) with
  | var l => exact fun _ => .pure fun _ _ _ ns l₀ => .useVar (by change _ < ns.length; rw [← l₀]; exact l)
  | univ => exact fun _ => .pure fun _ _ _ ns l₀ => .useUniv
  | @pi b _ _ _ _ _ _ _ a _ _ x y =>
    exact fun _ => ((supportsConditionalCopy p a).pair ((x rfl).pair (y rfl).lift)).map fun _ _ z k ns l₀ =>
      .usePi z.1 (z.2.1 k ns l₀) (z.2.2 (push k) (b::ns) (congrArg Nat.succ l₀))
  | @sigma b _ _ _ _ _ _ _ a c _ _ x y =>
    exact fun _ => (((supportsConditionalCopy p a).pair (supportsConditionalCopy p c).lift).pair ((x rfl).pair (y rfl).lift)).map
      fun _ _ z k ns l₀ => .useSigma z.1.1 z.1.2 (z.2.1 k ns l₀) (z.2.2 (push k) (b::ns) (congrArg Nat.succ l₀))
  | @lam b _ _ _ _ _ _ _ a _ _ _ x y =>
    rintro rfl
    exact ((supportsConditionalCopy p a).pair ((x rfl).pair (y rfl).lift)).map fun _ _ z k ns l₀ =>
      .useLam z.1 (z.2.1 k ns l₀) (z.2.2 (push k) (b::ns) (congrArg Nat.succ l₀)) (by intro h; contradiction)
  | @redex b _ _ _ _ _ _ _ _ _ a ty arg g _ _ _ c x y z =>
    rintro rfl
    exact (((supportsConditionalCopy p a).pair (supportsConditionalCopy p g)).pair ((x rfl).pair ((y rfl).pair (z rfl)))).map
      fun _ e w k ns l₀ => Admit.redex w.1.1 ⟨_,move e k ty.choose_spec⟩ (move e k arg) w.1.2
        (w.2.1 k ns l₀) (w.2.2.1 k ns l₀) (w.2.2.2 k (b::ns) (congrArg Nat.succ l₀)) (by simp [Demand.substitution])
  | app l j _ _ g x y =>
    rintro rfl
    exact ((supportsConditionalCopy p g).pair ((x rfl).pair (y rfl))).map fun _ e w k ns l₀ =>
      .useApp l (move e k j) (w.2.1 k ns l₀) (w.2.2 k ns l₀) w.1
  | pack j _ _ _ a b x y z =>
    rintro rfl
    exact (((supportsConditionalCopy p a).pair (supportsConditionalCopy p b)).pair ((x rfl).pair ((y rfl).pair (z rfl)))).map
      fun _ _ w k ns l₀ =>
      .usePack j (w.2.1 k ns l₀) (w.2.2.1 k ns l₀) (w.2.2.2 k ns l₀) w.1.1 w.1.2
  | @split b c _ _ _ _ _ _ _ _ _ _ j ty _ _ _ k x y z =>
    rintro rfl
    exact ((x rfl).pair ((y rfl).lift.pair (z rfl).lift.lift)).map fun _ e w k ns l₀ =>
      Admit.split (move e k j) ⟨_,move e k ty.choose_spec⟩ (w.1 k ns l₀)
        (w.2.1 (push k) (.index::ns) (congrArg Nat.succ l₀))
        (w.2.2 (push (push k)) (c::b::ns) (congrArg Nat.succ (congrArg Nat.succ l₀)))
        (by simp [Demand.fields])
  | fam a _ c x =>
    exact fun _ => ((x rfl).pair (supportsFill p c)).map fun _ _ w k ns l₀ =>
      .useFam a (w.1 k ns l₀) w.2
  | intro a b _ c x =>
    exact fun h => ((x h).pair (supportsFill p c)).map fun _ _ w k ns l₀ =>
      .useIntro a b (w.1 k ns l₀) w.2
  | elim a b c _ _ _ x y z =>
    exact fun h => ((x rfl).pair ((y h).pair (z h))).map fun _ _ w k ns l₀ =>
      .useElim a b c (w.1 k ns l₀) (w.2.1 k ns l₀) (w.2.2 k ns l₀)
  | nil => exact .pure fun _ _ _ ns l₀ => .useNil
  | cons _ a _ x y h =>
    cases h
    exact ((x rfl).pair ((supportsConditionalCopy p a).pair (y rfl))).map fun _ _ w k ns l₀ =>
      .useCons (w.1 k ns l₀) w.2.1 (w.2.2 k ns l₀)
  | empty => exact .pure fun _ _ _ ns l₀ => .useEmpty
  | branch a _ _ x y h =>
    exact ((x h).pair (y h)).map fun _ _ w k ns l₀ =>
      .useBranch a (w.1 k ns l₀) (w.2 k ns l₀)

theorem billSupports (p : Nat) (ok : Tidy D.sig) {S live t u} (z : Admit D S live t u) :
    live = false → Supports p S.ctx (fun h => Admit D (changeCtx S h) live t u) := by
  intro l
  exact (transportUse p z l).map fun _ _ w => w (.inl ok) S.names rfl

theorem retagSafe {S live t u} (z : Admit D S live t u) :
    live = false → ∀ ns : List Grant, S.names.length = ns.length → Admit D (retag S ns) live t u := by
  intro l ns e
  obtain ⟨_,a,k⟩ := transportUse 0 z l
  exact k (h:=S.ctx) rfl (fun _ m _ => m) a (.inr rfl) ns e

theorem admitOver (p : Nat) (ok : Tidy D.sig) {t u} (z : Admit D (over g) false t u) :
    Supports p g (fun h => Admit D (over h) false t u) := by
  refine (transportUse p z rfl).map fun h e w => ?_
  exact w (.inl ok) (h.map Binder.mode) (by simpa [over] using congrArg List.length e)

theorem walkSupports (p : Nat) (ok : Tidy D.sig) {t a u} (w : Walk D (over g) t)
    (success : w.observes (fun ty use => ty a ∧ use false u)) :
    ∃ r, holds (List.range p) r ∧ ∀ {n h}, Alike g h → Keep p n g (marks h) → holds n r →
    ∀ w' : Walk D (over h) t, w'.observes (fun ty use => ty a ∧ use false u) := by
  obtain ⟨j,v⟩ := (w.joint_iff a false u).mp success
  obtain ⟨r,c,k⟩ := admitOver p ok v
  exact ⟨r,c,fun e i m w' => (w'.joint_iff a false u).mpr ⟨e.types ok j,k e i m⟩⟩

theorem typeSupports (p : Nat) (ok : Tidy D.sig) {a} (j : TypeW D g a) :
    Supports p g (fun h => TypeW D h a) := by
  obtain ⟨⟨l,ty⟩,u,x⟩ := j
  exact (admitOver p ok x).map fun _ e m => ⟨⟨l,e.types ok ty⟩,u,m⟩
theorem smallSupports (p : Nat) (ok : Tidy D.sig) {a} (j : SmallW D g a) :
    Supports p g (fun h => SmallW D h a) := by
  obtain ⟨ty,u,x⟩ := j
  exact (admitOver p ok x).map fun _ e m => ⟨e.types ok ty,u,m⟩
theorem ixSupports (p : Nat) (ok : Tidy D.sig) {as} (j : IndexW D g as) :
    Supports p g (fun h => IndexW D h as) := by
  induction as generalizing g with
  | nil => exact .pure fun _ _ => trivial
  | cons a as ih => exact (smallSupports p ok j.1).pair (ih j.2).lift

/-- Positions below p are governed by the log. Older permissions outside
that range must be retained explicitly. -/
def Retains (p : Nat) (src n : List Nat) := ∀ j ∈ src, p ≤ j → j ∈ n

theorem Retains.range : Retains p (List.range p) n :=
  fun _ m l => (Nat.not_le_of_gt (List.mem_range.mp m) l).elim

theorem keepParam {src : List Nat} (sub : Retains p src n) {h : Ctx} (k : Keep p n g (marks h)) (l : g.length = i) (a : Expr) :
    Keep p n (⟨pmode src i,a⟩::g) (marks (⟨pmode n i,a⟩::h)) := by
  intro j m q
  cases j with
  | zero =>
    by_cases z : i ∈ src
    · have b : i ∈ n := by
        by_cases e : i < p
        · simpa [l,e] using q
        · exact sub i z (by omega)
      simp [marks,pmode,b]
    · simp [marks,pmode,z,Grant.index,Grant.copied] at m
  | succ j =>
    apply k j m
    simpa only [List.length_cons,show g.length+1-1-(j+1)=g.length-1-j by omega] using q

theorem telSupports (p : Nat) (ok : Tidy D.sig) {src as ix} (l : g.length = i)
    (tel : ParamsW D src i g as)
    (idx : IndexW D (paramCtx src i g as) ix) :
    ∃ r, holds (List.range p) r ∧ ∀ {n h}, Retains p src n → Alike g h → Keep p n g (marks h) → holds n r →
      ParamsW D n i h as ∧ IndexW D (paramCtx n i h as) ix := by
  induction as generalizing i g with
  | nil =>
    obtain ⟨r,a,b⟩ := ixSupports p ok idx
    exact ⟨r,a,fun _ e k m => ⟨trivial,b e k m⟩⟩
  | cons a as ih =>
    obtain ⟨r,c,x⟩ := typeSupports p ok tel.1
    obtain ⟨s,d,y⟩ := ih (i:=i+1) (g:=⟨pmode src i,still a⟩::g) (congrArg Nat.succ l) tel.2 idx
    refine ⟨r++s,(appendClear _ _ _).mpr ⟨c,d⟩,?_⟩
    intro n h sub e k m
    obtain ⟨left,right⟩ := (appendClear _ _ _).mp m
    obtain ⟨b,w⟩ := y sub (e.cons _ _ _) (keepParam sub k l _) right
    exact ⟨⟨x e k left,b⟩,w⟩

theorem headerSupports (p : Nat) (ok : Tidy D.sig) {src} (j : HeadW D f src) :
    ∃ r, holds (List.range p) r ∧ ∀ {n q}, Retains p src n → n ⊆ List.range f.params →
      (∀ s, q = some s → ∀ i ∈ s, i < f.params) → holds n r → HeadW D {f with share := q} n := by
  obtain ⟨a,b,c,_,_,tel,ix⟩ := j
  obtain ⟨r,v,k⟩ := telSupports p ok (src:=src) (g:=[]) (i:=0) (as:=f.shape.indices.take f.params)
    (ix:=f.shape.indices.drop f.params) rfl tel ix
  refine ⟨r,v,fun {n q} keep sub bound h => ⟨a,b,c,bound,fun _ m => List.mem_range.mp (sub m),?_⟩⟩
  exact k (h:=[]) keep rfl (by simp [Keep,marks]) h

theorem headSupports (ok : Tidy D.sig) (j : HeadW D f (List.range f.params)) :
    ∃ r, holds (List.range f.params) r ∧ ∀ {n q}, n ⊆ List.range f.params →
      (∀ s, q = some s → ∀ i ∈ s, i < f.params) → holds n r → HeadW D {f with share := q} n := by
  obtain ⟨r,v,k⟩ := headerSupports f.params ok j
  exact ⟨r,v,fun sub => k Retains.range sub⟩

/-! Stored fields cannot inspect the unfinished declaration, even after reduction. -/
theorem edgesForget (δ : Sig) (f : Decl) (t : Expr) :
    Yuta.Decision.Total.avoids f.name t = true → edges (δ.data f) t = edges δ t := by
  induction t using Expr.rec (motive_2 := fun xs =>
    Yuta.Decision.Total.earlier f.name xs = true → ∀ x ∈ xs, edges (δ.data f) x = edges δ x) with
  | nil => rename_i m; cases m
  | cons x xs a b =>
    rename_i l y m
    simp only [Yuta.Decision.Total.earlier,List.map_cons,List.all_cons,id_eq,Bool.and_eq_true] at l
    rcases List.mem_cons.mp m with rfl | h
    · exact a l.1
    · exact b l.2 _ h
  | lam _ _ _ _ _ ih =>
    intro l
    simp only [Yuta.Decision.Total.avoids,Bool.and_eq_true] at l
    rw [edges,edges,ih l.2]
  | app _ _ ih _ =>
    intro l
    simp only [Yuta.Decision.Total.avoids,Bool.and_eq_true] at l
    rw [edges,edges,ih l.1]
  | sigma b c a e x y =>
    intro l
    simp only [Yuta.Decision.Total.avoids,Bool.and_eq_true] at l
    rw [edges,edges,x l.1,y l.2]
  | fam k xs ih =>
    intro l
    simp only [Yuta.Decision.Total.avoids,Bool.and_eq_true,bne_iff_ne] at l
    have back : (δ.data f).find k = δ.find k := by simp [Sig.data,Sig.find,Table.find,l.1]
    rw [edges,edges,back]
    cases (δ.find k).bind Decl.share with
    | none => rfl
    | some ps =>
      dsimp only
      apply congrArg (fun z => List.flatMap z ps)
      funext j
      split
      · rename_i b; exact ih l.2 _ (List.getElem_mem b)
      · rfl
  | pi k => intro _; cases k <;> rw [edges,edges] <;> first | rfl | (intros; rename_i eq; cases eq)
  | _ => intro _; rw [edges,edges] <;> first | rfl | (intros;contradiction)

theorem fieldAtom {b : Binder} (ok : Tidy D.sig) (fresh : D.sig.find f.name = none)
    (quiet : QuietW f.name (.stored b)) (j : SmallW (D.opened f n) g b.ty) (sn : SN (still b.ty)) :
    ∀ (q : Option (List Nat)) (m : List Nat),
      edges (D.opened {f with share := q} m).sig (Yuta.Decision.Total.nf (still b.ty) sn) =
        edges D.sig (Yuta.Decision.Total.nf (still b.ty) sn) := by
  have prev := Yuta.Typing.forget (d:=D.sig) (f:=(declStill f).header) j.1 quiet
  have clean := noForward fresh (multiType ok prev (Yuta.Decision.Total.reaches sn).1)
  intro q m
  exact edgesForget D.sig (declStill {f with share := q}).header _ clean

theorem keepShared {h : Ctx} (k : Keep f.params n g (marks h)) (sh : f.share = some s) :
    Keep f.params (n++s) g (allowed f g.length h) := by
  intro j m e
  unfold allowed
  rw [Bool.or_eq_true]
  by_cases z : g.length-1-j < f.params ∧ g.length-1-j ∈ s
  · have b : j < g.length := by
      apply Classical.byContradiction; intro q
      simp [marks,List.getElem?_eq_none (by omega : g.length ≤ j)] at m
    exact .inl (by simp [granted,b,sh,z.1,z.2])
  · exact .inr (k j m fun l => (List.mem_append.mp (e l)).resolve_right fun a => z ⟨l,a⟩)

def ActualLog (D : Fams) (f : Decl) (n : List Nat) (i : Nat) (h : Ctx) (b : Binder) :=
  ∃ (g : Ctx) (sn : SN (still b.ty)), g.length = i ∧ Keep f.params n g (marks h) ∧
    let log := project f.params g (edges D.sig (Yuta.Decision.Total.nf (still b.ty) sn))
    (Multi b.mode → holds n log) ∧
    (∀ s, f.share = some s → b.mode.consumes = true → holds (n++s) log)

theorem storedField {b : Binder} (ok : Tidy D.sig) (fresh : D.sig.find f.name = none)
    (quiet : QuietW f.name (.stored b)) (j : SmallW (D.opened f n) g b.ty)
    (a : ActualLog D f n i g b) : FieldW (D.opened f n) f i g b := by
  obtain ⟨h,sn,rfl,k,m,c⟩ := a
  have eq : edges (D.opened f n).sig (Yuta.Decision.Total.nf (still b.ty) sn) = edges D.sig (Yuta.Decision.Total.nf (still b.ty) sn) :=
    fieldAtom ok fresh quiet j sn f.share n
  rw [← eq] at m c
  have r := (Yuta.Decision.Total.reaches sn).1
  refine ⟨fun u => k.copy r (m u),fun yes consume => ?_⟩
  obtain ⟨q,sh⟩ := Option.isSome_iff_exists.mp yes
  exact (keepShared k sh).copy r (c q sh consume)

/-! Recursive occurrences reuse the uniform prefix of type parameters. -/
def Back (n : List Nat) (i : Nat) (g : Ctx) :=
  ∀ j ∈ n, j < i → marks g (i-1-j) = true
theorem Back.push (h : Back n i g) (b : Binder) (z : i ∈ n → b.mode = .copied) :
    Back n (i+1) (b::g) := by
  intro j m l
  by_cases e : j = i
  · subst j; simp [marks,z m]
  · rw [show i+1-1-j = (i-1-j)+1 by omega]
    exact h j m (by omega)
theorem Back.tel (h : Back n i g) (as : List Expr) :
    Back n (i+as.length) (paramCtx n i g as) := by
  induction as generalizing i g with
  | nil => exact h
  | cons a as ih =>
    rw [paramCtx,List.length_cons,show i+(as.length+1)=i+1+as.length by omega]
    exact ih (h.push _ fun e => by simp [pmode,e])
theorem prefixAt {j : Nat} (e : xs.take p = paramVars p d) (l : j < p) :
    xs[j]? = some (.var (p+d-1-j)) := by
  rw [←List.getElem?_take_of_lt l,e,paramVars,List.getElem?_map,
    List.getElem?_reverse (by simpa using l),List.length_range,List.getElem?_range (by omega)]
  simp [show p-1-j+d = p+d-1-j by omega]

theorem childCopy {free : Nat → Bool} (sh : f.share = some s)
    (lim : ∀ j ∈ s, j < f.params)
    (e : xs.take f.params = paramVars f.params d)
    (h : ∀ j ∈ s, free (f.params+d-1-j) = true) :
    Copyable (D.opened f n).sig free (.fam f.name xs) := by
  refine ⟨_,.refl,?_⟩
  rw [Yuta.Admission.copies]
  have eq : ((D.opened f n).sig.find f.name).bind Decl.share = some s := by
    simp [Fams.opened,Sig.data,Sig.find,Table.find,Decl.header,declStill,sh]
  rw [eq]
  simp only [List.all_eq_true]
  intro j m
  have a := prefixAt e (lim j m)
  split
  · rename_i l; rw [List.getElem?_eq_getElem l,Option.some.injEq] at a
    rw [a,Yuta.Admission.copies]; exact h j m
  · rename_i l; rw [List.getElem?_eq_none (by omega)] at a; contradiction

theorem childField {m : Grant} (hdr : HeadW D f n)
    (e : (xs.map still).take f.params = paramVars f.params d)
    (h : Back n (f.params+d) g)
    (r : Multi m → ∃ q, f.share = some q ∧ q ⊆ n) :
    FieldW (D.opened f n) f (f.params+d) g ⟨m,.fam f.name xs⟩ := by
  have a : still (.fam f.name xs) = .fam f.name (xs.map still) := by
    unfold still; rw [place,placeMap]
  simp only [FieldW, Asks, a]
  constructor
  · intro u
    obtain ⟨q,b,c⟩ := r u
    apply childCopy b (hdr.2.2.2.1 q b) e
    intro j m
    have := hdr.2.2.2.2.1 j (c m)
    exact h j (c m) (by omega)
  · intro u _
    cases b : f.share with
    | none => simp [b] at u
    | some q =>
      apply childCopy b (hdr.2.2.2.1 q b) e
      intro j m
      have l := hdr.2.2.2.1 q b j m
      simp [allowed,granted,b,show f.params+d-1-(f.params+d-1-j)=j by omega,m,l,
        show f.params+d-1-j < f.params+d by omega]

def Spine (D : Fams) (f : Decl) (n : List Nat) (g : Ctx) (xs : List Expr) :=
  let O := D.opened f n
  Types O.sig g (still (.fam f.name xs)) (.univ 0) ∧
  ∃ u, Hands O (over g) false ((declStill f).shape.indices.map fun _ => .index) xs u

theorem selfSmall (hdr : HeadW D f n)
    (e : (xs.map still).take f.params = paramVars f.params d)
    (h : Back n (f.params+d) g) (z : Spine D f n g xs) :
    SmallW (D.opened f n) g (.fam f.name xs) := by
  obtain ⟨j,u,p⟩ := z
  refine ⟨j,zero,.useFam (f:=(declStill f).header) ?_ p ?_⟩
  · simp [Fams.opened,Sig.data,Sig.find,Table.find,Decl.header,declStill]
  · change Filled _ g (if f.name = f.name then n else D.need f.name) (xs.map still)
    rw [ite_eq_left rfl]
    intro k m x a
    have l := hdr.2.2.2.2.1 k m
    rw [prefixAt e l,Option.some.injEq] at a
    subst x
    refine ⟨_,.refl,?_⟩
    rw [Yuta.Admission.copies]
    exact h k m (by omega)

def ObservedRow (D : Fams) (f : Decl) (n : List Nat) (res : List Expr) : Nat → Ctx → List Field → Prop
  | _,g,[] => Yuta.Decision.Total.earlier f.name (res.map still) = true ∧ Spine D f n g res
  | i,g,a::fs => QuietW f.name a ∧
      (match a with
      | .stored b => SmallW (D.opened f n) g b.ty ∧ ActualLog D f n i g b
      | .child m ix => Spine D f n g ix ∧ (Multi m → ∃ q, f.share = some q ∧ q ⊆ n)) ∧
      ObservedRow D f n res (i+1) (⟨(a.binding f.name).mode,still (a.binding f.name).ty⟩::g) fs

theorem stitch {res : List Expr} {fs : List Field} (ok : Tidy D.sig) (hdr : HeadW D f n)
    (uniform : uniformFields f.params d (fs.map Field.still) = true)
    (endEq : (res.map still).take f.params = paramVars f.params (d+fs.length))
    (h : Back n (f.params+d) g)
    (z : ObservedRow D f n res (f.params+d) g fs) :
    RowW (D.opened f n) f res (f.params+d) g fs := by
  induction fs generalizing g d with
  | nil => exact ⟨z.1,selfSmall hdr endEq h z.2⟩
  | cons a fs ih =>
    rw [ObservedRow.eq_def] at z
    obtain ⟨quiet,part,tail⟩ := z
    have next : ∀ b : Binder, Back n (f.params+(d+1)) (b::g) := by
      intro b
      apply h.push
      intro m
      have := hdr.2.2.2.2.1 _ m
      omega
    rw [List.length_cons,show d+(fs.length+1)=d+1+fs.length by omega] at endEq
    cases a with
    | stored b =>
      exact ⟨quiet,part.1,storedField ok hdr.1.2.1 quiet part.1 part.2,ih uniform endEq (next _) tail⟩
    | child m ix =>
      simp only [List.map_cons,Field.still,uniformFields,Bool.and_eq_true,beq_iff_eq] at uniform
      exact ⟨quiet,selfSmall hdr uniform.1 h part.1,childField hdr uniform.1 h part.2,
        ih uniform.2 endEq (next _) tail⟩

theorem paramsBound (hdr : HeadW D f n) : f.params ≤ f.shape.indices.length := by
  simpa [declStill] using uniformLength hdr.2.1

abbrev ctx (f : Decl) (n : List Nat) := paramCtx n 0 [] (f.shape.indices.take f.params)

def Observations (D : Fams) (f : Decl) (n : List Nat) :=
  ∀ row ∈ f.shape.rows, ObservedRow D f n row.result f.params (ctx f n) (row.fields.drop f.params)

theorem restoreData (ok : Tidy D.sig) (hdr : HeadW D f n)
    (rows : Observations D f n) : DataOK D f n := by
  refine ⟨hdr,fun r m => ?_⟩
  have h := uniformRow hdr.2.1 (row:=rowStill r) (List.mem_map.mpr ⟨r,m,rfl⟩)
  apply stitch (d:=0) ok hdr
  · simpa [rowStill,List.map_drop] using h.children
  · simpa [rowStill] using h.result
  · have ini : Back n 0 [] := by intro j _ l; omega
    simpa [Nat.min_eq_left (paramsBound hdr)] using ini.tel (f.shape.indices.take f.params)
  · exact rows r m

theorem dataFromLog (ok : Tidy D.sig) (j : HeadW D f (List.range f.params)) :
    ∃ r, holds (List.range f.params) r ∧ ∀ {n q}, n ⊆ List.range f.params →
      (∀ s, q = some s → ∀ i ∈ s, i < f.params) → holds n r →
      Observations D {f with share := q} n → DataOK D {f with share := q} n := by
  obtain ⟨r,v,k⟩ := headSupports ok j
  exact ⟨r,v,fun sub b m rows => restoreData ok (k sub b m) rows⟩

end Yuta.Admission.Requirements
