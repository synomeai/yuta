import K10.Zero.Transport

namespace Yuta.K10.Z.Rescan
open K1 UseTree Transport Conv
variable {n m p : Nat} {g : Ctx n} {h : Ctx m} {s : Sub n m} {M : Mat D m n}

-- Uniqueness up to conversion. A split's result is fixed by its motive.
private theorem sameLevel {a b : Term n} {i j : Nat}
    (p : Path a (.univ i)) (q : Path b (.univ j)) (u : Join a b) : i = j := by
  have z := (p.join.flip.trans u).universe q
  have k := z.steps
  suffices e : (Term.univ i : Term n) = .univ j by cases e; rfl
  generalize v : Term.univ (n := n) j = t at k ⊢
  clear v
  generalize e : Term.univ (n := n) i = u at k
  induction k with
  | refl => rfl
  | cons step _ ih => cases e; cases step; exact ih rfl

theorem unique {t a b : Term n} (x : Typed g t a) (y : Typed g t b) : Join a b := by
  induction x with
  | lam _ _ _ _ ih =>
    cases y with
    | lam _ _ z =>
      obtain ⟨_,l,r⟩ := ih z
      exact ⟨_,.pi .refl l,.pi .refl r⟩
  | app _ u _ _ ih _ =>
    cases y with
    | app z v _ _ =>
      have e := (u.join.flip.trans (ih z)).trans v.join
      exact e.piParts.2.2.2.replace _
  | pi _ p _ q ih jh =>
    cases y with
    | pi x r z u =>
      rw [sameLevel p r (ih x),sameLevel q u (jh z)]
      exact Path.refl.join
  | sigma _ p _ q ih jh =>
    cases y with
    | sigma x r z u =>
      rw [sameLevel p r (ih x),sameLevel q u (jh z)]
      exact Path.refl.join
  | _ => cases y; exact Path.refl.join

theorem liftMap {a : Term n} {b : Term m} (w : Maps g h s) (k : Mode)
    (e : Join (sub s a) b) : Maps (.bind g k a) (.bind h k b) (under s) := by
  intro i
  cases i using Fin.cases with
  | zero =>
    change AtType _ (.var 0) (sub (under s) (wk a))
    rw [sub_wk]; exact ⟨_,.var _,(e.rename Fin.succ).flip⟩
  | succ i =>
    change AtType _ (wk (s i)) (sub (under s) (wk (lookup g i)))
    obtain ⟨_,z,q⟩ := w i
    rw [sub_wk]; exact ⟨_,z.rename (weaken _ _ _),q.rename Fin.succ⟩

def exposed (g : Ctx n) (x : Term n) := norm <$> inferWith norm g x

theorem aligns {x a : Term n} {b : Term m} (w : Maps g h s)
    (u : exposed g x = some a) (v : exposed h (sub s x) = some b) :
    Join (sub s a) b := by
  have comp : Computes norm := fun t => reduces 64 t
  obtain ⟨_,e,l⟩ := viewed comp u
  obtain ⟨_,f,r⟩ := viewed comp v
  obtain ⟨_,t,j⟩ := (sound comp e).substitute w
  exact ((l.subst s).join.flip.trans j.flip).trans ((unique t (sound comp f)).trans r.join)

def Upper (g : Ctx n) (h : Ctx m) (M : Mat D m n) :=
  Mixed.Below (act M (weight ∘ modes g)) (weight ∘ modes h)

theorem headAct (v : Mixed.Demand (n+1)) : act (Mixed.lift M) v 0 = v 0 := select v 0

theorem tailAct (v : Mixed.Demand (n+1)) (i : Fin m) :
    act (Mixed.lift M) v i.succ = act M (fun j => v j.succ) i := by
  change total (fun j => Fin.cases (0 : D) (M i) j * v j) = _
  rw [total]
  simp only [Fin.cases_zero,Fin.cases_succ,Rig.zm,Rig.za]
  rfl

theorem Upper.up (u : Upper g h M) (k : Mode) (a : Term n) (b : Term m) :
    Upper (.bind g k a) (.bind h k b) (Mixed.lift M) := by
  intro i c
  cases i using Fin.cases with
  | zero => rw [headAct]; exact Nat.le_refl _
  | succ i => rw [tailAct]; exact u i c

-- Extra binders above the codomain of a substitution. A variable image
-- has to scan only where it is actually visited (never in an index branch).
inductive Shift : {n m : Nat} → Ctx n → Ctx m → Ren n m → Mat D m n → Prop where
  | same : Shift G G id eye
  | step : Shift (.bind G k a) H r N →
      Shift G H (r ∘ Fin.succ) (fun i j => N i j.succ)

theorem Shift.var {r : Ren n m} (w : Shift g h r M) (j : Fin n) :
    (fun i => M i j) = (basis (r j) : Mixed.Demand m) := by
  induction w with
  | same => rfl
  | step _ ih => exact ih _

theorem Shift.preserves {r : Ren n m} (w : Shift g h r M) : Preserves g h r := by
  induction w with
  | same => exact .id _
  | step _ ih => exact (weaken _ _ _).comp ih

theorem Shift.upper {r : Ren n m} (w : Shift g h r M) : Upper g h M := by
  induction w with
  | same => intro i c; rw [identity]; exact Nat.le_refl _
  | @step n m g k a h r N _ ih =>
    intro i c
    apply Nat.le_trans _ (ih i c)
    unfold act
    rw [total]
    exact (show ∀ x y : Q, rank y ≤ rank (x+y) from by intro x y; cases x <;> cases y <;> decide) _ _

def Entry (g : Ctx n) (x : Term n) (v : Mixed.Demand n) :=
  ∀ ⦃p⦄ ⦃d : Ctx p⦄ ⦃ρ N a⦄, Shift g d ρ N → inferWith norm d (ren ρ x) = some a →
    ∃ y q, scan d (ren ρ x) = some (y,q) ∧ demand y = act N v

theorem variableEntry (g : Ctx n) (j : Fin n) : Entry g (.var j) (basis j) := by
  intro p d ρ N a w _
  refine ⟨.var (ρ j),.var (ρ j),rfl,?_⟩
  rw [act_basis,w.var]
  funext i
  simp [demand,uses,eval,basis,eq_comm]

theorem Entry.up {x : Term n} {v : Mixed.Demand n} (z : Entry g x v) (k : Mode) (a : Term n) :
    Entry (.bind g k a) (wk x) (Fin.cases 0 v) := by
  intro p d ρ N b w typ
  unfold wk at *
  rw [ren_ren] at *
  obtain ⟨u,q,h,e⟩ := z (Shift.step w) typ
  refine ⟨_,_,h,e.trans ?_⟩
  funext i
  unfold act
  rw [total]
  simp only [Fin.cases_zero,Fin.cases_succ,Rig.mc _ (0 : D),Rig.zm,Rig.za]

-- Formation-only substitutions need no value scan at undemanded slots.
def Images (h : Ctx m) (s : Sub n m) (M : Mat D m n) (x : UseTree.Tree n) :=
  ∀ j, (demand x j).get 0 ≠ 0 → Entry h (s j) (fun i => M i j)

theorem Images.up {v : UseTree.Tree (n+1)} (z : Images h s M (.bind v)) (k : Mode) (b : Term m) :
    Images (.bind h k b) (under s) (Mixed.lift M) v := by
  intro j hv
  cases j using Fin.cases with
  | zero =>
    have e : (fun i => Mixed.lift M i 0) = basis 0 := by
      funext i; cases i using Fin.cases <;> rfl
    rw [e]; exact variableEntry _ _
  | succ j =>
    have e : (fun i => Mixed.lift M i j.succ) = Fin.cases 0 (fun i => M i j) := by
      funext i; cases i using Fin.cases <;> rfl
    rw [e]; exact (z j (by rw [boundDemand]; exact hv)).up _ _

theorem Images.parts {a b : UseTree.Tree n} (z : Images h s M (.add a b)) :
    Images h s M a ∧ Images h s M b := by
  have nz (x y : Q) (p : x ≠ 0 ∨ y ≠ 0) : x + y ≠ 0 := by
    cases x <;> cases y <;> first | decide | contradiction | simp_all
  constructor
  · exact fun i e => z i (nz ((demand a i).get 0) ((demand b i).get 0) (.inl e))
  · exact fun i e => z i (nz ((demand a i).get 0) ((demand b i).get 0) (.inr e))

theorem Images.pass {a : UseTree.Tree n} {k : Mixed.Mode}
    (z : Images h s M (.scale (.pass k) a)) : Images h s M a := by
  intro i e
  apply z
  change (Mixed.hi k).get 0 * (demand a i).get 0 ≠ 0
  generalize (demand a i).get 0 = y at *
  cases k <;> cases y <;> first | decide | contradiction

def Transfer (h : Ctx m) (s : Sub n m) (M : Mat D m n) (a : Option (Result n)) (b : Option (Result m)) :=
  ∀ ⦃u p⦄, a = some (u,p) → Images h s M u →
    ∃ v q, b = some (v,q) ∧ demand v = act M (demand u)

theorem empty : Transfer h s M (some (.nil,.missing)) (some (.nil,.missing)) := by
  intro u p e _
  cases e
  refine ⟨_,_,rfl,?_⟩
  funext i
  simp only [act,demand,uses,eval,Rig.mc _ (0 : D),Rig.zm,totalZero]

theorem arg {x : Term n} {y : Term m} (k : Mode) (r : Transfer h s M (scan g x) (scan h y))
    {v p} (e : argument k (fun _ => scan g x) = some (v,p)) (z : Images h s M (.scale k v)) :
    ∃ v' q, argument k (fun _ => scan h y) = some (v',q) ∧ demand v' = act M (demand v) := by
  cases k with
  | index =>
    cases e
    refine ⟨.nil,.missing,rfl,?_⟩
    funext i
    simp only [act,demand,uses,eval,Rig.mc _ (0 : D),Rig.zm,totalZero]
  | pass => exact r e z.pass

theorem off {x : UseTree.Tree (n+1)} {y : UseTree.Tree (m+1)}
    (e : demand y = act (Mixed.lift M) (demand x)) :
    demand (.bind y) = act M (demand (.bind x)) := by
  funext i
  rw [boundDemand,e,tailAct]
  rw [show demand (.bind x) = (fun j => demand x j.succ) from funext (boundDemand x)]

theorem plus {x z : UseTree.Tree n} {y w : UseTree.Tree m}
    (a : demand y = act M (demand x)) (b : demand w = act M (demand z)) :
    demand (.add y w) = act M (demand (.add x z)) := by
  change (fun i => demand y i + demand w i) = act M (fun j => demand x j + demand z j)
  rw [act_add,a,b]

theorem times (k : Mode) {x : UseTree.Tree n} {y : UseTree.Tree m}
    (a : demand y = act M (demand x)) :
    demand (.scale k y) = act M (demand (.scale k x)) := by
  change (fun i => weight k * demand y i) = act M (fun j => weight k * demand x j)
  rw [act_scale,a]

theorem rescan {t : Term n} {a : Term m}
    (w : Maps g h s) (u : Upper g h M)
    (ty : inferWith norm h (sub s t) = some a) :
    Transfer h s M (scan g t) (scan h (sub s t)) := by
  induction t generalizing m with
  | univ | pi | sigma => exact empty
  | var j =>
    intro x p e z
    cases e
    change inferWith norm h (s j) = _ at ty
    obtain ⟨v,q,f,r⟩ := z j (by simp only [demand,uses,eval,basis,ite_true]; decide) Shift.same (a := a) (by simpa only [ren_id])
    rw [ren_id] at f
    rw [identity] at r
    refine ⟨_,_,f,?_⟩
    have bv : demand (.var j) = basis j := by
      funext i; simp [demand,uses,eval,basis,eq_comm]
    rw [bv,act_basis,r]
  | lam k b A t _ ih =>
    simp only [sub,inferWith] at ty
    split at ty <;> try contradiction
    rename_i ha ht
    intro x p e z
    rw [scan] at e
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at e
    obtain ⟨⟨v,r⟩,hv,_,ok,_,cap,e⟩ := e
    cases e
    simp [guard] at ok cap
    obtain ⟨v',r',f,d⟩ := ih (w.lift b .refl) (u.up b A _) ht hv (Images.up z b _)
    have k0 : accepts b (demand v' 0) = true := by rw [d,headAct]; exact ok
    have k1 : k = .many → ∀ i, (weight (modes h i)).get 0 = .many ∨
        (demand v' i.succ).get 0 = 0 := by
      intro hk
      have cc : capture (modes g) (demand (.bind v)) := by
        intro i; rw [boundDemand]
        by_cases hi : (weight (modes g i)).get 0 = .many
        · exact .inl hi
        · exact .inr (cap hk i hi)
      have nc := capture_preserved u cc
      rw [← off d] at nc
      intro i
      rw [← boundDemand]
      exact nc i
    refine ⟨.bind v',.lam (live b) r',?_,off d⟩
    simp [sub,scan,f,guard,k0]
    rw [ite_eq_left k1]
    rfl
  | app F X ih jh =>
    simp only [sub,inferWith] at ty
    split at ty <;> try contradiction
    rename_i k b A B C ef ex
    obtain ⟨_,tf,_⟩ := viewed (view := norm) (fun a => reduces 64 a) ef
    obtain ⟨_,tx,_⟩ := viewed (view := norm) (fun a => reduces 64 a) ex
    intro x p e z
    rw [scan] at e
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at e
    obtain ⟨a,ea,e⟩ := e
    split at e <;> try contradiction
    rename_i k' b' A' B'
    have link := aligns w ea ef
    have roles := link.piParts.2.1
    subst b'
    simp only [Option.bind_eq_some_iff] at e
    obtain ⟨⟨v,r⟩,hv,⟨l,q⟩,hl,e⟩ := e
    cases e
    obtain ⟨v',r',f,d⟩ := ih w u tf hv z.parts.1
    obtain ⟨l',q',a',j⟩ := arg b (jh w u tx) hl z.parts.2
    refine ⟨_,if live b then .app r' q' else r',?_,plus d (times b j)⟩
    simp only [sub,scan,ef,Option.bind_eq_bind,Option.bind_some,f,a']
    rfl

  | pack S X Y _ ih jh =>
    simp only [sub,inferWith] at ty
    split at ty <;> try contradiction
    rename_i b c A B U V W es _ tx ty'
    intro x p e z
    rw [scan] at e
    split at e <;> try contradiction
    rename_i b' c' A' B' head
    have l := (reduces 64 S).subst s
    have r := reduces 64 (sub s S)
    change Path (sub s S) (sub s (norm S)) at l
    change Path (sub s S) (norm (sub s S)) at r
    rw [head] at l
    rw [es] at r
    obtain ⟨rfl,rfl,_,_⟩ := (l.join.flip.trans r.join).sigmaParts
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at e
    obtain ⟨⟨v,p⟩,hv,⟨l,q⟩,hl,e⟩ := e
    cases e
    obtain ⟨v',p',f,d⟩ := arg b' (ih w u tx) hv z.parts.1
    obtain ⟨l',q',a',j⟩ := arg c' (jh w u ty') hl z.parts.2
    refine ⟨_,.pack (live b') (live c') p' q',?_,plus (times b' d) (times c' j)⟩
    simp only [sub,scan,es,Option.bind_eq_bind,Option.bind_some,f,a']
    rfl
  | split X R Y ih _ jh =>
    simp only [sub,inferWith] at ty
    split at ty <;> try contradiction
    rename_i b c A B ex
    split at ty <;> try contradiction
    rename_i _ ey
    obtain ⟨_,tx,_⟩ := viewed (view := norm) (fun a => reduces 64 a) ex
    intro x p e z
    rw [scan] at e
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at e
    obtain ⟨a,ea,e⟩ := e
    split at e <;> try contradiction
    rename_i b' c' A' B'
    obtain ⟨rfl,rfl,left,right⟩ := (aligns w ea ex).sigmaParts
    simp only [Option.bind_eq_some_iff] at e
    obtain ⟨⟨v,p⟩,hv,⟨l,q⟩,hl,_,ok,e⟩ := e
    cases e
    simp [guard] at ok
    obtain ⟨v',p',f,d⟩ := ih w u tx hv z.parts.1
    obtain ⟨l',q',a',j⟩ := jh (liftMap (liftMap w b' left) c' right)
      ((u.up b' A' A).up c' B' B) ey hl ((z.parts.2.up b' A).up c' B)
    have k0 : accepts c' (demand l' 0) = true := by rw [j,headAct]; exact ok.1
    have k1 : accepts b' (demand l' 1) = true := by
      change accepts b' (demand l' (Fin.succ 0)) = true
      rw [j,tailAct,headAct]
      exact ok.2
    refine ⟨_,.split (live b') (live c') p' q',?_,plus d (off (off j))⟩
    simp [sub,scan,ex,f,a',guard,k0,k1]

private theorem subRen (r : Ren n m) (a : Term n) :
    sub (Term.var ∘ r) a = ren r a := by
  have e := ren_sub r Term.var a
  rw [sub_id] at e
  exact e.symm

-- Discharge the weakening obligation using rescan itself for variables.
theorem entryOfScan {x : Term n} {t q} (e : scan g x = some (t,q)) :
    Entry g x (demand t) := by
  intro p d r N a w typ
  have mp : Maps g d (Term.var ∘ r) := by
    intro i
    unfold AtType
    rw [subRen,← w.preserves.ty]
    exact ⟨_,.var _,Path.refl.join⟩
  rw [← subRen] at typ
  have imgs : Images d (Term.var ∘ r) N t := by
    intro j _
    rw [w.var j]
    exact variableEntry _ _
  have z := rescan mp w.upper typ e imgs
  rwa [subRen] at z

-- Only hypotheses on the images themselves, no rescan or weakening oracle.
def Columns (h : Ctx m) (s : Sub n m) (M : Mat D m n) (x : UseTree.Tree n) :=
  ∀ i, (demand x i).get 0 ≠ 0 →
    ∃ v q, scan h (s i) = some (v,q) ∧ demand v = (fun j => M j i)

theorem exactDemand {t : Term n} {a : Term m} {x q}
    (original : scan g t = some (x,q)) (typed : Maps g h s)
    (upper : Upper g h M) (images : Columns h s M x)
    (targetType : inferWith norm h (sub s t) = some a) :
    ∃ y r, scan h (sub s t) = some (y,r) ∧ demand y = act M (demand x) := by
  apply rescan typed upper targetType original
  intro i p
  obtain ⟨_,_,e,l⟩ := images i p
  rw [← l]
  exact entryOfScan e

theorem integrated {t A : Term n} {a : Term m} {x q}
    (sourceType : inferWith norm g t = some A)
    (original : scan g t = some (x,q)) (budget : legal (modes g) (demand x))
    (typed : Maps g h s) (ok : safe (modes g) (modes h) M) (images : Columns h s M x)
    (targetType : inferWith norm h (sub s t) = some a) :
    Join (sub s A) a ∧ ∃ y r, scan h (sub s t) = some (y,r) ∧
      demand y = act M (demand x) ∧ legal (modes h) (demand y) := by
  have comp : Computes norm := fun t => reduces 64 t
  obtain ⟨_,u,v⟩ := (sound comp sourceType).substitute typed
  obtain ⟨y,r,e,f⟩ := exactDemand original typed (endpoints.mp ok).2 images targetType
  exact ⟨v.flip.trans (unique u (sound comp targetType)),y,r,e,f,f.symm ▸ ok _ budget⟩

theorem closed {t : Term n} {a : Term 0} {x q} {σ : Sub n 0}
    (original : scan g t = some (x,q)) (typed : Maps g .nil σ)
    (images : Columns .nil σ (fun i => Fin.elim0 i) x)
    (targetType : inferWith norm .nil (sub σ t) = some a)
    (permission : contracts (sub σ t) = true) :
    ∃ r, check (sub σ t) = some (a,r) := by
  obtain ⟨_,r,e,_⟩ := exactDemand original typed (fun i => Fin.elim0 i) images targetType
  exact ⟨r,by simp [check,guard,permission,targetType,e]⟩
end Yuta.K10.Z.Rescan
