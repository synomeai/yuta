import K10.Zero.Rescan
import K10.Zero.Projection
import research.K76Link

/- Modular plan substitution for K10.Zero. Uses the actual scanner, emitter,
   and strict machine. No changes to the underlying checker. -/
namespace Yuta.Bridge
open K1 K10 K10.Z K10.UseTree K10.Z.Conv K10.Z.Rescan K10.Z.Transport
open K7 (Plan)
variable {n m p : Nat} {g : Ctx n} {h : Ctx m} {s : Sub n m} {M : Mat D m n}

abbrev Wiring (n m : Nat) := Fin n → Plan m

def renamePlan {n m : Nat} (r : Ren n m) : Plan n → Plan m
  | .missing => .missing
  | .var i => .var (r i)
  | .lam b t => .lam b (renamePlan (up r) t)
  | .app f x => .app (renamePlan r f) (renamePlan r x)
  | .pack b c x y => .pack b c (renamePlan r x) (renamePlan r y)
  | .split b c a t => .split b c (renamePlan r a) (renamePlan (up (up r)) t)

def liftW (w : Wiring n m) : Wiring (n+1) (m+1) :=
  Fin.cases (.var 0) (fun i => renamePlan Fin.succ (w i))

def wire {n m : Nat} (w : Wiring n m) : Plan n → Plan m
  | .missing => .missing
  | .var i => w i
  | .lam b t => .lam b (wire (liftW w) t)
  | .app f x => .app (wire w f) (wire w x)
  | .pack b c x y => .pack b c (wire w x) (wire w y)
  | .split b c a t => .split b c (wire w a) (wire (liftW (liftW w)) t)

theorem renameId (q : Plan n) : renamePlan id q = q := by
  induction q <;> simp [renamePlan,up_id, *]

theorem renameComp (r : Ren n m) (u : Ren m p) (q : Plan n) :
    renamePlan u (renamePlan r q) = renamePlan (u ∘ r) q := by
  induction q generalizing m p <;> simp [renamePlan,up_comp, *]

theorem wireRen (r : Ren n m) (q : Plan n) :
    wire (Plan.var ∘ r) q = renamePlan r q := by
  have e {i j} (a : Ren i j) : liftW (Plan.var ∘ a) = Plan.var ∘ up a := by
    funext x; cases x using Fin.cases <;> rfl
  induction q generalizing m <;> simp [wire,renamePlan, *]

theorem wireId (q : Plan n) : wire Plan.var q = q :=
  (wireRen id q).trans (renameId q)

theorem liftRen (w : Wiring n m) (r : Ren m p) :
    liftW (renamePlan r ∘ w) = renamePlan (up r) ∘ liftW w := by
  funext i; cases i using Fin.cases <;>
    simp [liftW,renamePlan,renameComp,up,Function.comp_def]

theorem renameWire (r : Ren m p) (w : Wiring n m) (q : Plan n) :
    renamePlan r (wire w q) = wire (renamePlan r ∘ w) q := by
  induction q generalizing m p <;> simp [wire,renamePlan,liftRen, *]

theorem wireRename (w : Wiring m p) (r : Ren n m) (q : Plan n) :
    wire w (renamePlan r q) = wire (w ∘ r) q := by
  have e {i j k} (v : Wiring j k) (a : Ren i j) : liftW (v ∘ a) = liftW v ∘ up a := by
    funext x; cases x using Fin.cases <;> rfl
  induction q generalizing m p <;> simp [wire,renamePlan, *]

theorem liftComp (u : Wiring m p) (w : Wiring n m) :
    liftW (wire u ∘ w) = wire (liftW u) ∘ liftW w := by
  funext i; cases i using Fin.cases
  · rfl
  · simp [liftW,renameWire,wireRename,Function.comp_def]

theorem wireComp (u : Wiring m p) (w : Wiring n m) (q : Plan n) :
    wire u (wire w q) = wire (wire u ∘ w) q := by
  induction q generalizing m p <;> simp [wire,liftComp, *]

-- A slot must have the chosen plan only where the scanner visits it.
def Slot (h : Ctx m) (x : Term m) (q : Plan m) :=
  ∀ ⦃p⦄ ⦃d : Ctx p⦄ ⦃ρ N a v r⦄, Shift h d ρ N → inferWith norm d (ren ρ x) = some a →
    scan d (ren ρ x) = some (v,r) → r = renamePlan ρ q

theorem slotVar (g : Ctx n) (i : Fin n) : Slot g (.var i) (.var i) := by
  intro p d ρ N a v r sh ty eq
  change some (UseTree.Tree.var (ρ i),Plan.var (ρ i)) = some (v,r) at eq
  exact (congrArg Prod.snd (Option.some.inj eq)).symm

theorem slotUp {x : Term m} {q : Plan m} (z : Slot h x q) (k : Mode) (a : Term m) :
    Slot (.bind h k a) (wk x) (renamePlan Fin.succ q) := by
  intro p d ρ N b v r sh ty eq
  unfold wk at *
  rw [ren_ren] at ty eq
  rw [renameComp]
  exact z (Shift.step sh) ty eq

variable {w : Wiring n m}
def Slots (h : Ctx m) (s : Sub n m) (w : Wiring n m) (x : UseTree.Tree n) :=
  ∀ j, (demand x j).get 0 ≠ 0 → Slot h (s j) (w j)

theorem Slots.underBinder {v : UseTree.Tree (n+1)} (z : Slots h s w (.bind v)) (k : Mode) (a : Term m) :
    Slots (.bind h k a) (under s) (liftW w) v := by
  intro i e
  cases i using Fin.cases with
  | zero => exact slotVar _ _
  | succ i => exact slotUp (z i (by rw [boundDemand]; exact e)) k a

theorem Slots.both {a b : UseTree.Tree n} (z : Slots h s w (.add a b)) :
    Slots h s w a ∧ Slots h s w b := by
  have nz (x y : Q) (p : x ≠ 0 ∨ y ≠ 0) : x + y ≠ 0 := by
    cases x <;> cases y <;> first | decide | contradiction | simp_all
  exact ⟨fun i e => z i (nz ((demand a i).get 0) ((demand b i).get 0) (.inl e)),
    fun i e => z i (nz ((demand a i).get 0) ((demand b i).get 0) (.inr e))⟩

theorem Slots.paid {a : UseTree.Tree n} {k : Mixed.Mode}
    (z : Slots h s w (.scale (.pass k) a)) : Slots h s w a := by
  intro i e
  apply z
  change (Mixed.hi k).get 0 * (demand a i).get 0 ≠ 0
  generalize (demand a i).get 0 = y at *
  cases k <;> cases y <;> first | decide | contradiction

def Match (h : Ctx m) (s : Sub n m) (w : Wiring n m) (a : Option (Result n)) (b : Option (Result m)) :=
  ∀ ⦃u q v r⦄, a = some (u,q) → b = some (v,r) → Slots h s w u → r = wire w q

theorem argMatch {x : Term n} {y : Term m} (k : Mode) (r : Match h s w (scan g x) (scan h y))
    {v q v' q'} (e : argument k (fun _ => scan g x) = some (v,q))
    (e' : argument k (fun _ => scan h y) = some (v',q'))
    (z : Slots h s w (.scale k v)) : q' = wire w q := by
  cases k with
  | index | copied => cases e; cases e'; rfl
  | pass => exact r e e' z.paid

-- Compare two actual successful scans. alignments come from typed substitution,
-- not from assuming that normalization commutes with a fixed fuel limit.
theorem comparePlans {t : Term n} {a : Term m}
    (mp : Maps g h s) (ty : inferWith norm h (sub s t) = some a) :
    Match h s w (scan g t) (scan h (sub s t)) := by
  induction t generalizing m with
  | univ | pi | sigma =>
    intro u q v r e e' _
    cases e; cases e'; rfl
  | var i =>
    intro u q v r e e' z
    cases e
    have y := z i (by simp only [demand,uses,eval,basis,ite_true]; decide)
      Shift.same (a := a) (v := v) (r := r) (by rw [ren_id]; exact ty) (by rw [ren_id]; exact e')
    rw [renameId] at y
    exact y
  | lam k b A t _ ih =>
    simp only [sub,inferWith] at ty
    split at ty <;> try contradiction
    rename_i ha ht
    intro u q v r e e' z
    simp only [sub,scan,Option.bind_eq_bind,Option.bind_eq_some_iff] at e e'
    obtain ⟨⟨x,p⟩,ex,_,_,_,_,e⟩ := e
    obtain ⟨⟨y,l⟩,ey,_,_,_,_,e'⟩ := e'
    cases e; cases e'
    have hh := ih (mp.lift b .refl) ht ex ey (Slots.underBinder z b _)
    simp [wire,hh]
  | app F X ih jh =>
    simp only [sub,inferWith] at ty
    split at ty <;> try contradiction
    rename_i k b A B C ef ex
    obtain ⟨_,tf,_⟩ := viewed (view := norm) (fun a => reduces 64 a) ef
    obtain ⟨_,tx,_⟩ := viewed (view := norm) (fun a => reduces 64 a) ex
    intro u q v r e e' z
    rw [scan] at e
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at e
    obtain ⟨a,ea,e⟩ := e
    split at e <;> try contradiction
    rename_i k' b' A' B'
    have roles := (aligns mp ea ef).piParts.2.1
    subst b'
    simp only [Option.bind_eq_some_iff] at e
    simp only [sub,scan,ef,Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff] at e'
    obtain ⟨⟨x,p⟩,hp,⟨y,l⟩,hl,e⟩ := e
    obtain ⟨⟨x',p'⟩,hp',⟨y',l'⟩,hl',e'⟩ := e'
    cases e; cases e'
    have f := ih mp tf hp hp' z.both.1
    have g' := argMatch b (jh mp tx) hl hl' z.both.2
    cases hb : live b <;> simp [wire,f,g']
  | pack S X Y _ ih jh =>
    simp only [sub,inferWith] at ty
    split at ty <;> try contradiction
    rename_i b c A B U V W es _ tx ty'
    intro u q v r e e' z
    rw [scan] at e
    split at e <;> try contradiction
    rename_i b' c' A' B' head
    have l := (reduces 64 S).subst s
    have rr := reduces 64 (sub s S)
    change Path (sub s S) (sub s (norm S)) at l
    change Path (sub s S) (norm (sub s S)) at rr
    rw [head] at l
    rw [es] at rr
    obtain ⟨rfl,rfl,_,_⟩ := (l.join.flip.trans rr.join).sigmaParts
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at e
    simp only [sub,scan,es,Option.bind_eq_bind,Option.bind_eq_some_iff] at e'
    obtain ⟨⟨x,p⟩,hp,⟨y,d⟩,hd,e⟩ := e
    obtain ⟨⟨x',p'⟩,hp',⟨y',d'⟩,hd',e'⟩ := e'
    cases e; cases e'
    have f := argMatch b' (ih mp tx) hp hp' z.both.1
    have g' := argMatch c' (jh mp ty') hd hd' z.both.2
    simp [wire,f,g']
  | split X R Y ih _ jh =>
    simp only [sub,inferWith] at ty
    split at ty <;> try contradiction
    rename_i b c A B ex
    split at ty <;> try contradiction
    rename_i _ ey
    obtain ⟨_,tx,_⟩ := viewed (view := norm) (fun a => reduces 64 a) ex
    intro u q v r e e' z
    rw [scan] at e
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at e
    obtain ⟨a,ea,e⟩ := e
    split at e <;> try contradiction
    rename_i b' c' A' B'
    obtain ⟨rfl,rfl,left,right⟩ := (aligns mp ea ex).sigmaParts
    simp only [Option.bind_eq_some_iff] at e
    simp only [sub,scan,ex,Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff] at e'
    obtain ⟨⟨x,p⟩,hp,⟨y,d⟩,hd,_,_,e⟩ := e
    obtain ⟨⟨x',p'⟩,hp',⟨y',d'⟩,hd',_,_,e'⟩ := e'
    cases e; cases e'
    have f := ih mp tx hp hp' z.both.1
    have g' := jh (liftMap (liftMap mp b' left) c' right) ey hd hd'
      ((z.both.2.underBinder b' A).underBinder c' B)
    simp [wire,f,g']

-- No oracle under extra binders is required. Apply comparePlans to renaming.
private theorem byRen (r : Ren n m) (a : Term n) :
    sub (Term.var ∘ r) a = ren r a := by
  have e := ren_sub r Term.var a
  rw [sub_id] at e
  exact e.symm

theorem slotFromScan {t : Term n} {x q} (e : scan g t = some (x,q)) : Slot g t q := by
  intro p d r N a v l sh ty sc
  have mp : Maps g d (Term.var ∘ r) := by
    intro i
    unfold AtType
    rw [byRen,← sh.preserves.ty]
    exact ⟨_,.var _,Path.refl.join⟩
  rw [← byRen] at ty sc
  rw [← wireRen]
  exact comparePlans mp ty e sc (fun _ _ => slotVar _ _)

def Inputs (h : Ctx m) (s : Sub n m) (w : Wiring n m) (M : Mat D m n) (x : UseTree.Tree n) :=
  ∀ i, (demand x i).get 0 ≠ 0 →
    ∃ v, scan h (s i) = some (v,w i) ∧ demand v = (fun j => M j i)

theorem Inputs.cols {x} (z : Inputs h s w M x) : Columns h s M x := by
  intro i e
  obtain ⟨v,l,r⟩ := z i e
  exact ⟨v,w i,l,r⟩

theorem Inputs.slots {x} (z : Inputs h s w M x) : Slots h s w x := by
  intro i e
  obtain ⟨v,l,_⟩ := z i e
  exact slotFromScan l

theorem fusion {t : Term n} {a : Term m} {x q}
    (original : scan g t = some (x,q)) (typed : Maps g h s)
    (upper : Upper g h M) (images : Inputs h s w M x)
    (targetType : inferWith norm h (sub s t) = some a) :
    ∃ y, scan h (sub s t) = some (y,wire w q) ∧ demand y = act M (demand x) := by
  obtain ⟨y,r,e,d⟩ := exactDemand original typed upper images.cols targetType
  have eq := comparePlans typed targetType original e images.slots
  exact ⟨y,eq ▸ e,d⟩

theorem full {t A : Term n} {a : Term m} {x q}
    (sourceType : inferWith norm g t = some A)
    (original : scan g t = some (x,q)) (budget : legal (modes g) (demand x))
    (typed : Maps g h s) (ok : safe (modes g) (modes h) M) (images : Inputs h s w M x)
    (targetType : inferWith norm h (sub s t) = some a) :
    Join (sub s A) a ∧ ∃ y, scan h (sub s t) = some (y,wire w q) ∧
      demand y = act M (demand x) ∧ legal (modes h) (demand y) := by
  obtain ⟨j,y,r,e,d,l⟩ := integrated sourceType original budget typed ok images.cols targetType
  have eq := comparePlans typed targetType original e images.slots
  exact ⟨j,y,eq ▸ e,d,l⟩

variable {σ : Sub n 0} {W : Wiring n 0} {t : Term n} {a : Term 0} {x : UseTree.Tree n} {q : Plan n}
def Providers (σ : Sub n 0) (W : Wiring n 0) (x : UseTree.Tree n) :=
  ∀ i, (demand x i).get 0 ≠ 0 → ∃ v, scan .nil (σ i) = some (v,W i)

-- Output plan is computed by wiring. The original rescan is a conclusion.
theorem checkedWire
    (original : scan g t = some (x,q)) (typed : Maps g .nil σ)
    (images : Providers σ W x) (targetType : inferWith norm .nil (sub σ t) = some a)
    (permission : contracts (sub σ t) = true) :
    check (sub σ t) = some (a,wire W q) := by
  have z : Inputs .nil σ W (fun i => Fin.elim0 i) x := by
    intro i e
    obtain ⟨v,b⟩ := images i e
    exact ⟨v,b,funext fun j => Fin.elim0 j⟩
  obtain ⟨y,e,_⟩ := fusion original typed (fun i => Fin.elim0 i) z targetType
  simp [check,guard,permission,targetType,e]

def linkCode (W : Wiring n 0) (q : Plan n) := K7.emit (K7.layout .nil) (wire W q)

theorem lower
    (original : scan g t = some (x,q)) (typed : Maps g .nil σ)
    (images : Providers σ W x) (targetType : inferWith norm .nil (sub σ t) = some a)
    (permission : contracts (sub σ t) = true) :
    executable (sub σ t) = linkCode W q := by
  simp [executable,checkedWire original typed images targetType permission,linkCode]

theorem machine
    (original : scan g t = some (x,q)) (typed : Maps g .nil σ)
    (images : Providers σ W x) (targetType : inferWith norm .nil (sub σ t) = some a)
    (permission : contracts (sub σ t) = true)
    (ready : Projection.ready (wire W q) = true) :
    ∃ c, executable (sub σ t) = some c ∧ linkCode W q = some c ∧
      ∀ (context : K7.Code → K7.Code) (fuel : Nat) (env : List K7.Value),
        (executable (sub σ t)).bind (fun f => K7.run fuel env (context f)) =
        (linkCode W q).bind (fun f => K7.run fuel env (context f)) := by
  obtain ⟨c,e⟩ := Projection.closed_ready
    (checkedWire original typed images targetType permission) ready
  have l := lower original typed images targetType permission
  exact ⟨c,e,l.symm.trans e,fun _ _ _ => by rw [l]⟩
end Yuta.Bridge

#print axioms Yuta.Bridge.full
#print axioms Yuta.Bridge.machine

namespace Yuta.Bridge
open K7 (Plan Layout Code emit)
variable {n m p : Nat}

-- Already closed code is never shifted. A local index, however, is shifted
-- only if the new binder has survived erasure.
inductive Ref where
  | localVar (address : Option Nat)
  | compiled (code : Option Code)
def Ref.output : Ref → Option Code
  | .localVar a => a.map .var
  | .compiled c => c
def bump (b : Bool) : Ref → Ref
  | .localVar a => .localVar (if b then a.map Nat.succ else a)
  | .compiled c => .compiled c
def extendRef (b : Bool) (e : Fin n → Ref) : Fin (n+1) → Ref :=
  Fin.cases (.localVar (if b then some 0 else none)) (fun i => bump b (e i))

def assemble {n : Nat} (e : Fin n → Ref) : Plan n → Option Code
  | .missing => none
  | .var i => (e i).output
  | .lam b t => do
    let c ← assemble (extendRef b e) t
    return if b then .lam c else c
  | .app f x => return .app (← assemble e f) (← assemble e x)
  | .pack b c x y => do
    let u ← if b then some <$> assemble e x else some none
    let v ← if c then some <$> assemble e y else some none
    return .pack u v
  | .split b c x t => return .split (← assemble e x) (← assemble (extendRef c (extendRef b e)) t)

theorem extendRen (a : Layout n) (b : Layout m) (r : K10.Z.Ren n m)
    (ok : ∀ i, b (r i) = a i) (k : Bool) :
    ∀ i, K7.extend k b (K10.Z.up r i) = K7.extend k a i := by
  intro i; cases i using Fin.cases <;> cases k <;>
    simp [K7.extend,K10.Z.up,ok]

theorem emitRen (a : Layout n) (b : Layout m) (r : K10.Z.Ren n m)
    (ok : ∀ i, b (r i) = a i) (q : Plan n) :
    emit b (renamePlan r q) = emit a q := by
  induction q generalizing m with
  | missing => rfl
  | var j => simp [emit,renamePlan,ok]
  | lam k t ih => simp only [emit,renamePlan,ih _ _ _ (extendRen a b r ok k)]
  | app _ _ l u => simp only [emit,renamePlan,l _ _ _ ok,u _ _ _ ok]
  | pack _ _ _ _ l u => simp only [emit,renamePlan,l _ _ _ ok,u _ _ _ ok]
  | split k d _ _ l u =>
    simp only [emit,renamePlan,l _ _ _ ok,u _ _ _ (extendRen _ _ _ (extendRen a b r ok k) d)]

-- A variable points either to a local slot or to a closed compiled module.
def Realizes (a : Layout m) (q : Plan m) : Ref → Prop
  | .localVar v => ∃ i, q = .var i ∧ a i = v
  | .compiled c => ∃ t : Plan 0, q = renamePlan (Fin.elim0 : K10.Z.Ren 0 m) t ∧
      emit (K7.layout .nil) t = c

theorem refOut {a : Layout m} {q : Plan m} {v : Ref} (h : Realizes a q v) :
    emit a q = v.output := by
  cases v with
  | localVar x => obtain ⟨i,rfl,rfl⟩ := h; rfl
  | compiled c =>
    obtain ⟨t,rfl,rfl⟩ := h
    exact emitRen _ _ _ (fun i => Fin.elim0 i) t

theorem liftRef {a : Layout m} {w : Wiring n m} {e : Fin n → Ref}
    (h : ∀ i, Realizes a (w i) (e i)) (k : Bool) :
    ∀ i, Realizes (K7.extend k a) (liftW w i) (extendRef k e i) := by
  intro i
  cases i using Fin.cases with
  | zero => exact ⟨0,rfl,by cases k <;> rfl⟩
  | succ i =>
    change Realizes _ (renamePlan Fin.succ (w i)) (bump k (e i))
    have hx := h i
    cases he : e i with
    | localVar x =>
      rw [he] at hx
      obtain ⟨j,hj,hv⟩ := hx
      rw [hj,← hv]
      exact ⟨j.succ,rfl,by cases k <;> simp [K7.extend]⟩
    | compiled c =>
      rw [he] at hx
      obtain ⟨t,ht,v⟩ := hx
      rw [ht,renameComp]
      have eq : (Fin.succ ∘ (Fin.elim0 : K10.Z.Ren 0 m)) =
          (Fin.elim0 : K10.Z.Ren 0 (m+1)) := funext fun j => Fin.elim0 j
      exact ⟨t,by rw [eq],v⟩

theorem modular (a : Layout m) (w : Wiring n m) (e : Fin n → Ref)
    (h : ∀ i, Realizes a (w i) (e i)) (q : Plan n) :
    emit a (wire w q) = assemble e q := by
  induction q generalizing m with
  | missing => rfl
  | var i => exact refOut (h i)
  | lam b _ ih => simp only [emit,wire,assemble,ih _ _ _ (liftRef h b)]
  | app _ _ l u => simp only [emit,wire,assemble,l _ _ _ h,u _ _ _ h]
  | pack _ _ _ _ l u => simp only [emit,wire,assemble,l _ _ _ h,u _ _ _ h]
  | split b c _ _ l u =>
    simp only [emit,wire,assemble,l _ _ _ h,u _ _ _ (liftRef (liftRef h b) c)]

def binaryLink (q : Plan n) (codes : Fin n → Option Code) :=
  assemble (fun i => .compiled (codes i)) q
def artifacts (W : Wiring n 0) := fun i => emit (K7.layout .nil) (W i)

theorem separate (q : Plan n) (W : Wiring n 0) :
    linkCode W q = binaryLink q (artifacts W) := by
  apply modular
  intro i
  have h : (Fin.elim0 : K10.Z.Ren 0 0) = id := funext fun j => Fin.elim0 j
  exact ⟨W i,by rw [h,renameId],rfl⟩
end Yuta.Bridge

namespace Yuta.Bridge
open K1 K10 K10.Z K10.Z.Conv
open K7 (Plan Code)
variable {n : Nat} {g : Ctx n} {σ : Sub n 0} {W : Wiring n 0}
    {t : Term n} {a : Term 0} {x : UseTree.Tree n} {q : Plan n}

-- The assembler uses the client plan and independently emitted providers.
-- No provider term is inspected by binaryLink. Type/permission checks remain.
theorem compileLink (original : scan g t = some (x,q)) (typed : Maps g .nil σ)
    (images : Providers σ W x) (targetType : inferWith norm .nil (sub σ t) = some a)
    (permission : contracts (sub σ t) = true) :
    executable (sub σ t) = binaryLink q (artifacts W) :=
  (lower original typed images targetType permission).trans (separate q W)

theorem runLink (original : scan g t = some (x,q)) (typed : Maps g .nil σ)
    (images : Providers σ W x) (targetType : inferWith norm .nil (sub σ t) = some a)
    (permission : contracts (sub σ t) = true) (ready : Projection.ready (wire W q) = true) :
    ∃ c, executable (sub σ t) = some c ∧ binaryLink q (artifacts W) = some c ∧
      ∀ (context : Code → Code) (fuel : Nat) (env : List K7.Value),
        (executable (sub σ t)).bind (fun f => K7.run fuel env (context f)) =
        (binaryLink q (artifacts W)).bind (fun f => K7.run fuel env (context f)) := by
  rw [← separate]
  exact machine original typed images targetType permission ready

namespace Loss
-- At plan level only. No claim that a single typed interface admits both.
def boundField : Plan 1 := .split true false (.var 0) (.var 1)
def imported : Plan 1 := .split false false (.var 0) (.var 2)
def slot0 : K7.Layout 1 := fun _ => some 0
def lib : Wiring 1 0 := fun _ => .lam true (.var 0)
theorem before : K7.emit slot0 boundField = K7.emit slot0 imported := rfl
theorem after : linkCode lib boundField ≠ linkCode lib imported := by
  intro h
  have eq : some (Code.split (.lam (.var 0)) (.var 0)) =
      some (Code.split (.lam (.var 0)) (.lam (.var 0))) := h
  cases eq

theorem noRawLinker :
    ¬∃ f : Option Code → (Fin 1 → Option Code) → Option Code,
      ∀ (p : Plan 1) (u : Wiring 1 0), f (K7.emit slot0 p) (artifacts u) = linkCode u p := by
  rintro ⟨f,h⟩
  apply after
  rw [← h,← h,before]

-- Strict evaluation consumes a different depth than syntactic inlining.
def identity : Code := .lam (.var 0)
theorem fuelDiff :
    K7.run 1 [.atom 73] (.var 0) = some (.atom 73) ∧
    K7.run 1 [.atom 73] (.app identity (.var 0)) = none ∧
    K7.run 2 [.atom 73] (.app identity (.var 0)) = some (.atom 73) :=
  ⟨rfl,rfl,rfl⟩
end Loss
end Yuta.Bridge

#print axioms Yuta.Bridge.compileLink
#print axioms Yuta.Bridge.runLink

namespace Yuta.Bridge.Effects
open Research.K76
variable {I : Type} {J : Interface I} {S V U : I → Type} {E Z : Type} {i : I}

-- run forgets the successful prefix on interpreter failure. Retain it.
abbrev Log (E Z : Type) := List E × Option Z
def front (e : E) (r : Log E Z) : Log E Z := (e :: r.1,r.2)
def audit (h : Handler J S V E Z) {i : I} : Comp J V i → S i → Log E Z
  | .ret v, s => ([],some (h.finish v s))
  | .ask c k, s =>
    match h.step c s with
    | none => ([],none)
    | some ⟨r,e,t⟩ => front e (audit h (k r) t)

def forget (l : Log E Z) : Option (List E × Z) := l.2.map (fun z => (l.1,z))
theorem faithful (h : Handler J S V E Z) (x : Comp J V i) (s : S i) :
    forget (audit h x s) = run h x s := by
  induction x with
  | ret => rfl
  | ask c k ih =>
    simp only [audit,run]
    cases h.step c s with
    | none => rfl
    | some v =>
      obtain ⟨r,e,t⟩ := v
      simp only [← ih r t,forget,front]
      cases (audit h (k r) t).2 <;> rfl

abbrev Exit (V S : I → Type) := Σ j, V j × S j
def stage (V : I → Type) (h : Handler J S U E Z) : Handler J S V E (Exit V S) :=
  ⟨h.step,fun {j} v u => ⟨j,v,u⟩⟩

def appendStage {A : Type} (r : Log E A) (k : A → Log E Z) : Log E Z :=
  match r.2 with
  | none => (r.1,none)
  | some a => (r.1 ++ (k a).1,(k a).2)

theorem frontStage {A : Type} (r : Log E A) (k : A → Log E Z) (e : E) :
    appendStage (front e r) k = front e (appendStage r k) := by
  cases r with
  | mk l b => cases b <;> rfl

-- Left-hand side builds a single interaction tree. Right-hand side executes
-- modules separately, passing the actual reply, indexed state and trace.
theorem auditBind (h : Handler J S U E Z) (x : Comp J V i)
    (k : ∀ j, V j → Comp J U j) (s : S i) :
    audit h (Research.K76.bind x k) s =
    appendStage (audit (stage V h) x s) (fun y => audit h (k y.1 y.2.1) y.2.2) := by
  induction x with
  | ret => rfl
  | ask c f ih =>
    simp only [audit,Research.K76.bind,stage]
    cases h.step c s with
    | none => rfl
    | some v =>
      obtain ⟨r,e,t⟩ := v
      exact (congrArg (front e) (ih r t)).trans (frontStage _ _ _).symm

theorem runBind (h : Handler J S U E Z) (x : Comp J V i)
    (k : ∀ j, V j → Comp J U j) (s : S i) :
    run h (Research.K76.bind x k) s =
    forget (appendStage (audit (stage V h) x s) (fun y => audit h (k y.1 y.2.1) y.2.2)) := by
  rw [← faithful,auditBind]

theorem replaceStage (h : Handler J S U E Z) (x y : Comp J V i)
    (eq : ∀ s, audit (stage V h) x s = audit (stage V h) y s)
    (k : ∀ j, V j → Comp J U j) (s : S i) :
    audit h (Research.K76.bind x k) s = audit h (Research.K76.bind y k) s := by
  rw [auditBind,auditBind,eq]

namespace Probe
inductive Op | read | abort
def api : Interface Unit where
  Cmd _ := Op
  Reply _ := Nat
  next _ _ := ()
abbrev N := fun _ : Unit => Nat
abbrev Pair := fun _ : Unit => Nat × Nat
def device : Handler api N Pair Nat ((Nat × Nat) × Nat) where
  step c s := match (show Op from c) with
    | .read => some ⟨s,s,s+1⟩
    | .abort => none
  finish v s := (v,s)
def askOne : Comp api N () := .ask Op.read fun x => .ret x
def twice : Comp api Pair () := Research.K76.bind askOne fun _ a =>
  .ask Op.read fun b => .ret (a,b)
def cached : Comp api Pair () := Research.K76.bind askOne fun _ a => .ret (a,a)
def stop : Comp api Pair () := .ask Op.abort fun a => .ret (a,a)
def late : Comp api Pair () := Research.K76.bind askOne fun _ _ => stop

theorem noMemo (s : Nat) :
    audit device twice s = ([s,s+1],some ((s,s+1),s+2)) ∧
    audit device cached s = ([s],some ((s,s),s+1)) := ⟨rfl,rfl⟩
theorem sameFailure (s : Nat) :
    run device late s = run device stop s ∧ audit device late s ≠ audit device stop s := by
  refine ⟨rfl,fun h => ?_⟩
  have e : [s] = [] := congrArg Prod.fst h
  contradiction
end Probe
end Yuta.Bridge.Effects
#print axioms Yuta.Bridge.Effects.auditBind

namespace Yuta.Bridge
open K1 K10 K10.Z K10.Z.Conv Research.K76 Effects
variable {n : Nat} {g : Ctx n} {σ : Sub n 0} {W : Wiring n 0}
    {t : Term n} {a : Term 0} {x : UseTree.Tree n} {q : K7.Plan n}
    {I : Type} {J : Interface I} {S V U : I → Type} {E Z : Type} {i : I}

theorem strictValue (f : Nat) (env : List K7.Value) (body provider : K7.Code) :
    K7.run (f+1) env (.app (.lam body) provider) =
    (K7.run f env provider).bind (fun v => K7.run f (v::env) body) := by
  cases f <;> simp [K7.run]

-- k is an explicit host adapter, not a compiler from Comp to Code.
theorem mixed (original : scan g t = some (x,q)) (typed : Maps g .nil σ)
    (images : Providers σ W x) (targetType : inferWith norm .nil (sub σ t) = some a)
    (permission : contracts (sub σ t) = true)
    (h : Handler J S U E Z) (first : Comp J V i)
    (k : K7.Code → ∀ j, V j → Comp J U j) (s : S i) :
    (executable (sub σ t)).map (fun c => audit h (Research.K76.bind first (k c)) s) =
    (binaryLink q (artifacts W)).map (fun c =>
      appendStage (audit (stage V h) first s) (fun y => audit h (k c y.1 y.2.1) y.2.2)) := by
  rw [compileLink original typed images targetType permission]
  cases binaryLink q (artifacts W) with
  | none => rfl
  | some c => exact congrArg some (auditBind h first (k c) s)
end Yuta.Bridge
#print axioms Yuta.Bridge.mixed

namespace Yuta.Bridge
-- Exact criterion for a summary to support all later experiments.
-- The image subtype avoids postulating outputs for unreachable summaries.
theorem factor {A B C D : Type} (save : A → B) (test : A → C → D) :
    (∃ link : {b // ∃ a, save a = b} → C → D,
      ∀ a c, link ⟨save a,a,rfl⟩ c = test a c) ↔
    (∀ a b, save a = save b → ∀ c, test a c = test b c) := by
  constructor
  · rintro ⟨link,h⟩ a b e c
    have z : (⟨save a,a,rfl⟩ : {b // ∃ a, save a = b}) = ⟨save b,b,rfl⟩ := Subtype.ext e
    rw [← h,← h,z]
  · intro h
    exact ⟨fun v => test (Classical.choose v.property),
      fun a c => h _ a (Classical.choose_spec (show ∃ b, save b = save a from ⟨a,rfl⟩)) c⟩

namespace Effects
open Research.K76
variable {I : Type} {J : Interface I} {S V U : I → Type} {E Z : Type} {i : I}
-- Full state disclosure at the final boundary makes the identity continuation a test.
theorem stageIff (h : Handler J S U E Z) (x y : Comp J V i) :
    (∀ s, audit (stage V h) x s = audit (stage V h) y s) ↔
    (∀ (k : ∀ j, V j → Comp J V j) (s : S i),
      audit (stage V h) (Research.K76.bind x k) s =
      audit (stage V h) (Research.K76.bind y k) s) := by
  constructor
  · exact fun eq k s => replaceStage (stage V h) x y eq k s
  · intro eq s
    have rightId (u : Comp J V i) : Research.K76.bind u (fun _ v => .ret v) = u := by
      clear eq x y s
      induction u with
      | ret => rfl
      | ask c f ih => exact congrArg (Comp.ask c) (funext ih)
    simpa only [rightId] using eq (fun _ v => .ret v) s
end Effects
end Yuta.Bridge
#print axioms Yuta.Bridge.factor
#print axioms Yuta.Bridge.Effects.stageIff
