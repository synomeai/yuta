import Yuta.Surface.Live
import Yuta.Kernel.OneContext.Placed
import Std.Data.String.ToNat

/-! Every case is compared. A case of `Reread` has constants for the fields of
the values that were opened. `Good θ` says that `θ` gives every constant a closed
term of its type, and that the equations of the case hold. When a value of data
or a pair is opened, a closed term has a constructor at its head, so one of the
shapes is good for some extension of `θ` (`shapesCover`). So whatever `θ` is, a
comparison that went through all cases made it in a case that is good for `θ`
(`Covered.good`). -/
namespace Surface.Reread
open UK2 UK2.Expr UK3
open _root_.Param (Sig Types Insts Declared Value Meet)
open OneContext.Many (erase eraseJoin)
open OneContext.Moves (Even Ev El Ty Vals Shut Front First SameTypes indicesFrom indicesAt fieldsAt resultAt)
open OneContext.Many (Each)

/-! ### Names of unknown values -/

theorem partInj {m n} (h : partName m = partName n) : m = n := by
  unfold partName at h
  exact Nat.repr_injective ((String.append_right_inj _).mp h)
theorem freshInj {m n} (h : freshName m = freshName n) : m = n := by
  unfold freshName at h
  exact Nat.repr_injective ((String.append_right_inj _).mp h)
theorem freshPart {m n} (h : freshName m = partName n) : False := by
  have h := congrArg String.toList h
  simp only [freshName,partName,String.toList_append] at h
  have h : (toString m).toList = 'p' :: 'a' :: 'r' :: 't' :: (toString n).toList := by simpa using h
  have d := Nat.isDigit_of_mem_toDigits (b := 10) (by omega) (by omega) (show 'p' ∈ Nat.toDigits 10 m by
    have : (toString m).toList = Nat.toDigits 10 m := by simp [toString,Nat.repr]
    rw [← this,h]; exact .head _)
  revert d; decide

/-- All three namespaces belong to the second reading. -/
def Plain (k : String) : Prop :=
  (∀ n, k ≠ freshName n) ∧ (∀ n, k ≠ partName n) ∧ ∀ n, k ≠ waitName n

theorem waitInj {m n} (h : waitName m = waitName n) : m = n := by
  unfold waitName at h
  exact Nat.repr_injective ((String.append_right_inj _).mp h)

theorem waitFresh {i j} (e : waitName i = freshName j) : False := by
  have p : (toString j).toList = 'f' :: 'n' :: (toString i).toList := by
    simpa [waitName,freshName] using congrArg String.toList e.symm
  have d := Nat.isDigit_of_mem_toDigits (b := 10) (by omega) (by omega)
    (show 'f' ∈ Nat.toDigits 10 j by
      have : (toString j).toList = Nat.toDigits 10 j := by simp [toString,Nat.repr]
      rw [← this,p]; exact .head _)
  revert d; decide

theorem waitPart {i j} (e : waitName i = partName j) : False := by
  have p := congrArg String.toList e
  simp [waitName,partName] at p

theorem notPlainWait (i : Nat) : ¬ Plain (waitName i) := fun p => p.2.2 i rfl

/-- `θ'` gives the constants in `L` the same values. -/
structure Ext (L : String → Prop) (θ θ' : SigMap) : Prop where
  fam : θ'.fam = θ.fam
  glob : ∀ k, L k → θ'.glob k = θ.glob k

variable {L L' M : String → Prop} {n m : Nat} {θ θ' η : SigMap}
theorem Ext.refl (L θ) : Ext L θ θ := ⟨rfl,fun _ _ => rfl⟩
theorem Ext.trans (h : Ext L θ θ') (k : Ext L' θ' η) (le : ∀ k, L k → L' k) : Ext L θ η :=
  ⟨k.fam.trans h.fam,fun x o => (k.glob x (le x o)).trans (h.glob x o)⟩
theorem Ext.mono (h : Ext L θ θ') (le : ∀ k, M k → L k) : Ext M θ θ' := ⟨h.fam,fun x o => h.glob x (le x o)⟩
theorem Ext.act (h : Ext L θ θ') {t n} (k : In L n t) : θ'.act t = θ.act t := actIn h.fam h.glob k
theorem Ext.acts (h : Ext L θ θ') {ts n} (k : Ins L n ts) : ts.map θ'.act = ts.map θ.act := actAll h.fam h.glob k
theorem Ext.agree (h : Ext L θ θ') {a b n m} (k : In L n a) (l : In L m b) : Agree θ' a b ↔ Agree θ a b := by
  unfold Agree; rw [h.act k,h.act l]

/-- The binders of a row or of a list of indices, each below the earlier ones. -/
def Tele (L : String → Prop) : Nat → Ctx → Prop
  | _,[] => True
  | n,b::bs => In L n b.ty ∧ Tele L (n+1) bs
theorem Tele.mono (h : ∀ k, L k → M k) : ∀ {bs n}, Tele L n bs → Tele M n bs
  | [],_,_ => trivial
  | _::_,_,k => ⟨k.1.mono h,k.2.mono h⟩
theorem Ext.tele (h : Ext L θ θ') : ∀ {bs n}, Tele L n bs → bs.map θ'.binder = bs.map θ.binder
  | [],_,_ => rfl
  | _::_,_,k => by rw [List.map_cons,List.map_cons,h.tele k.2]; simp only [SigMap.binder,h.act k.1]

/-! ### Good cases -/

abbrev Fams := List (String × Bool × Family)

/-- A row that the declaration `i` does not have builds another type. -/
def Sorted (v : View) (fs : Fams) : Prop := ∀ k b f ix i j (row : Row), fs.lookup k = some (b,f) → v.w.instOf k ix = some i →
  f.rows[j]? = some row → i.ctors.any (·.2 == j) = false →
  ∃ (p : Nat) (l : String) (a : Nat) (l' : String) (b : Nat), ix[p]? = some (.intro l a []) ∧ row.result[p]? = some (.intro l' b []) ∧ a ≠ b

/-- `compare` asks for `World.sorted` before it reads anything. -/
theorem sortedView {v : View} (h : v.w.sorted = true) : Sorted v v.w.env.families := by
  intro k b f ix i j row e m r n
  have e : UK2.family v.w.env k = .ok f := by unfold UK2.family; simp only [e]; rfl
  have mem := List.mem_of_find?_eq_some m
  have ok := List.find?_some m
  simp only [Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨rfl,pre⟩ := ok
  have a := List.all_eq_true.mp h i mem
  simp only [e] at a
  have b := List.all_eq_true.mp a (row,j) (List.mem_zipIdx_iff_getElem?.mpr r)
  simp only [n,Bool.false_or,List.any_eq_true] at b
  obtain ⟨⟨x,y⟩,z,q⟩ := b
  obtain ⟨p,l,z⟩ := List.getElem_of_mem z
  split at q
  · rename_i l₁ a l₂ b eq
    cases eq
    rw [List.getElem_zip] at z
    obtain ⟨tail,rfl⟩ := List.isPrefixOf_iff_prefix.mp pre
    simp only [List.length_zip] at l
    refine ⟨p,l₁,a,l₂,b,?_,?_,by simpa using q⟩
    · rw [List.getElem?_append_left (by omega),List.getElem?_eq_getElem (by omega)]; exact congrArg some (congrArg Prod.fst z)
    · rw [List.getElem?_eq_getElem (by omega)]; exact congrArg some (congrArg Prod.snd z)
  · cases q


/-- What the checked declarations look like. None of them has an unknown value. -/
structure Known (v : View) (fs : Fams) : Prop where
  bodies : ∀ k i t, v.bodies k = some (i,t) → Plain k ∧ In Plain 0 t
  defs : ∀ k t, v.w.defs.lookup k = some t → Plain k ∧ In Plain 0 t
  tables : ∀ k b f, fs.lookup k = some (b,f) → Tele Plain 0 (f.indices.map Binder.index) ∧
    ∀ r ∈ f.rows, Tele Plain 0 (r.fields.map (Field.binding k)) ∧ Ins Plain r.fields.length r.result
  sorted : Sorted v fs
  hidden : ∀ i ∈ v.w.insts, i.opaque_ = true → i.ctors = [] ∧ ∀ j ∈ v.w.insts, j.family = i.family → j.opaque_ = true
  once : ∀ p ∈ fs, fs.lookup p.1 = some p.2
  equal : ∀ k b f, fs.lookup k = some (b,f) → isEq k = true → (∀ i ∈ v.w.insts, i.family ≠ k) ∧
    ∃ types, types ≠ [] ∧ f = equalityShape types (types.getLast?.getD default)
  insts : ∀ i ∈ v.w.insts, ∀ b f, fs.lookup i.family = some (b,f) → Ins Plain 0 i.sort ∧ i.sort.length ≤ f.indices.length
  fns : ∀ k e f, (k,e) ∈ v.w.fns → e.state = .done f → Plain f.key ∧ In Plain 0 f.ty

/-- A type whose constructors are not known. -/
def Hidden (v : View) (k : String) : Prop := ∃ i ∈ v.w.insts, i.family = k ∧ i.opaque_ = true

/-- The fields and the results of the constructors, as `θ` reads them. -/
def rowsOf (θ : SigMap) (k : String) (f : Family) : List (Ctx × List Expr) :=
  f.rows.map fun r => ((r.fields.map (Field.binding k)).map θ.binder,r.result.map θ.act)
/-- What is left of them at the first arguments of `k`. -/
def rowsAt (θ : SigMap) (k : String) (g : Param.Decl) : List (Ctx × List Expr) :=
  g.shape.rows.map fun r => (fieldsAt g (θ.fam k).name (θ.fam k).args r,resultAt g (θ.fam k).args r)

/-- As many constructors, with fields and results that are the same by `E`. -/
def RowsBy (E : Expr → Expr → Prop) (xs ys : List (Ctx × List Expr)) : Prop :=
  xs.length = ys.length ∧ ∀ (j : Nat) (x y : Ctx × List Expr), xs[j]? = some x → ys[j]? = some y → Each E (x.1.map Binder.ty) (y.1.map Binder.ty) ∧ Each E x.2 y.2

/-- The kernel's family `g`, at the first arguments that `θ` gives, is `f`. For
a hidden type these may go on with some of the indices of `g`. -/
structure Stands (θ : SigMap) (s : Sig) (v : View) (k : String) (f : Family) (g : Param.Decl) : Prop where
  found : s.find (θ.fam k).name = some g
  front : Front s.fams g (θ.fam k).args
  size : ¬ Hidden v k → (θ.fam k).args.length = g.params
  rows : ¬ Hidden v k → RowsBy Ev (rowsAt θ k g) (rowsOf θ k f)
  indices : SameTypes (indicesFrom g (θ.fam k).args) ((f.indices.map Binder.index).map θ.binder)

theorem Stands.first {θ s v k f g} (S : Stands θ s v k f g) (shown : ¬ Hidden v k) : First s.fams g (θ.fam k).args := S.front.first (S.size shown)

theorem Stands.row {θ s v k f g} {j : Nat} {r : Row} (S : Stands θ s v k f g) (shown : ¬ Hidden v k) (tag : g.shape.rows[j]? = some r) :
    ∃ row, f.rows[j]? = some row ∧ SameTypes (fieldsAt g (θ.fam k).name (θ.fam k).args r) ((row.fields.map (Field.binding k)).map θ.binder) ∧
      Each Ev (resultAt g (θ.fam k).args r) (row.result.map θ.act) := by
  obtain ⟨len,e⟩ := S.rows shown
  simp only [rowsAt,rowsOf,List.length_map] at len
  obtain ⟨row,h⟩ : ∃ row, f.rows[j]? = some row := ⟨_,List.getElem?_eq_getElem (len ▸ (List.getElem?_eq_some_iff.mp tag).1)⟩
  exact ⟨row,h,e j (fieldsAt g (θ.fam k).name (θ.fam k).args r,resultAt g (θ.fam k).args r) ((row.fields.map (Field.binding k)).map θ.binder,row.result.map θ.act) (by rw [rowsAt,List.getElem?_map,tag]; rfl) (by rw [rowsOf,List.getElem?_map,h]; rfl)⟩
theorem Stands.tag {θ s v k f g} {j : Nat} {row : Row} (S : Stands θ s v k f g) (shown : ¬ Hidden v k) (tag : f.rows[j]? = some row) :
    ∃ r, g.shape.rows[j]? = some r ∧ SameTypes (fieldsAt g (θ.fam k).name (θ.fam k).args r) ((row.fields.map (Field.binding k)).map θ.binder) ∧
      Each Ev (resultAt g (θ.fam k).args r) (row.result.map θ.act) := by
  have len := (S.rows shown).1
  simp only [rowsAt,rowsOf,List.length_map] at len
  obtain ⟨r,h⟩ : ∃ r, g.shape.rows[j]? = some r := ⟨_,List.getElem?_eq_getElem (len ▸ (List.getElem?_eq_some_iff.mp tag).1)⟩
  obtain ⟨_,h',e⟩ := S.row shown h
  cases tag.symm.trans h'; exact ⟨r,h,e⟩

/-- `θ` is right about the declarations of `s`. -/
structure Right (θ : SigMap) (s : Sig) (v : View) (fs : Fams) : Prop where
  names : Bodies θ v.bodies
  defs : Defines θ v.w.defs
  tables : ∀ k b f, fs.lookup k = some (b,f) → ∃ g, Stands θ s v k f g
  insts : ∀ i ∈ v.w.insts, ∀ b f, fs.lookup i.family = some (b,f) →
    Vals s.fams [] ((f.indices.take i.sort.length).map fun a => θ.binder (.index a)) (i.sort.map θ.act)
  fns : ∀ k e f, (k,e) ∈ v.w.fns → e.state = .done f → El s.fams (θ.glob f.key) (θ.act f.ty)

theorem Right.ext {s v fs} (R : Right θ s v fs) (K : Known v fs) (p : ∀ k, Plain k → L k) (e : Ext L θ θ') (cl : θ'.Closed) : Right θ' s v fs := by
  have e := e.mono p
  refine ⟨⟨cl,fun k i t h => ?_⟩,fun k t h => ?_,fun k b f h => ?_,fun i m b f h => ?_,fun k x f m h => ?_⟩
  · obtain ⟨a,b⟩ := K.bodies k i t h
    rw [e.glob k a,e.act b]; exact R.names.body k i t h
  · obtain ⟨a,b⟩ := K.defs k t h
    exact (e.agree (n := 0) (a := .global k) a b).mpr (R.defs k t h)
  · obtain ⟨g,S⟩ := R.tables k b f h
    obtain ⟨ki,kr⟩ := K.tables k b f h
    refine ⟨g,by rw [e.fam]; exact S.found,by rw [e.fam]; exact S.front,by rw [e.fam]; exact S.size,fun o => ?_,by rw [e.fam,e.tele ki]; exact S.indices⟩
    rw [show rowsAt θ' k g = rowsAt θ k g by unfold rowsAt; rw [e.fam],show rowsOf θ' k f = rowsOf θ k f from List.map_congr_left fun x m => ?_]
    · exact S.rows o
    rw [e.tele (kr x m).1,e.acts (kr x m).2]
  · have := e.tele (K.tables _ b f h).1
    rw [List.map_map,List.map_map] at this
    rw [e.acts (K.insts i m b f h).1,List.map_take,show (f.indices.map fun a => θ'.binder (.index a)) = f.indices.map fun a => θ.binder (.index a) from this,← List.map_take]
    exact R.insts i m b f h
  · obtain ⟨a,b⟩ := K.fns k x f m h
    rw [e.glob _ a,e.act b]; exact R.fns k x f m h

/-- Neither external entries nor live names can claim an unallocated slot.
    Each registered waiting name has its own external entry. -/
structure Reserved (L : String → Prop) (c : Case) : Prop where
  live : ∀ n, L (waitName n) → n < c.waiting.length
  entries : ∀ g ∈ c.env.globals, ∀ n, g.name = waitName n → n < c.waiting.length
  table : ∀ f ∈ c.waiting, (∃ n, f.name = waitName n) ∧
    (⟨f.name,⟨reuse,f.type⟩,.external⟩ : UK2.Entry) ∈ c.env.globals

/-- A closure in the table belongs to this world, its name has a
    denotation, and every value it captured is still in scope. -/
def InScope (L : String → Prop) (v : View) (ws : List Waiting) : Prop :=
  ∀ f ∈ ws, L f.name ∧ f.view.w = v.w ∧ f.view.bodies = v.bodies ∧
    In L 0 f.type ∧ ∀ x ∈ f.view.vars, In L 0 x.2.1 ∧ In L 0 x.2.2

theorem InScope.mono {L M v ws} (h : InScope L v ws) (sub : ∀ k, L k → M k) :
    InScope M v ws := by
  intro f i
  obtain ⟨l,w,b,k,vars⟩ := h f i
  exact ⟨sub _ l,w,b,k.mono sub,fun x j => ⟨(vars x j).1.mono sub,(vars x j).2.mono sub⟩⟩

theorem InScope.view {L v v' ws} (h : InScope L v ws) (w : v'.w = v.w)
    (b : v'.bodies = v.bodies) : InScope L v' ws := by
  intro f i
  obtain ⟨l,u,r,k,vars⟩ := h f i
  exact ⟨l,u.trans w.symm,r.trans b.symm,k,vars⟩

/-- What a case is made of. The names in `L` have a value. -/
structure Made (L : String → Prop) (v : View) (c : Case) : Prop where
  known : Known v c.env.families
  plain : ∀ k, Plain k → L k
  fresh : ∀ n, L (freshName n) → n < c.next
  parts : ∀ n, L (partName n) → n < c.parts
  below : ∀ g ∈ c.env.globals, (∀ n, g.name = freshName n → n < c.next) ∧ ∀ n, g.name = partName n → n < c.parts
  facts : ∀ f ∈ c.facts, In L 0 f.1 ∧ In L 0 f.2
  typed : ∀ g ∈ c.env.globals, g.source = .external → L g.name → In L 0 g.binding.ty
  vars : ∀ x ∈ v.vars, In L 0 x.2.1 ∧ In L 0 x.2.2
  reserved : Reserved L c
  scope : InScope L v c.waiting

/-- Captured local values remain typed in the interpretation used to
    call a waiting function, even after the calling view has changed. -/
def Captured (s : Sig) (θ : SigMap) (ws : List Waiting) : Prop :=
  ∀ f ∈ ws, ∀ x ∈ f.view.vars, El s.fams (θ.act x.2.1) (θ.act x.2.2)

theorem Captured.ext {s v ws} (h : Captured s θ ws) (scope : InScope L v ws)
    (e : Ext L θ η) : Captured s η ws := by
  intro f i x j
  obtain ⟨kx,ka⟩ := (scope f i).2.2.2.2 x j
  rw [e.act kx,e.act ka]
  exact h f i x j

/-- `θ` gives every constant of the case a closed member of its type, and the
equations of the case hold. -/
structure Good (L : String → Prop) (θ : SigMap) (s : Sig) (v : View) (c : Case) : Prop where
  right : Right θ s v c.env.families
  facts : Holds θ c.facts
  typed : ∀ g ∈ c.env.globals, g.source = .external → L g.name → El s.fams (θ.glob g.name) (θ.act g.binding.ty)
  vars : ∀ x ∈ v.vars, El s.fams (θ.act x.2.1) (θ.act x.2.2)
  captured : Captured s θ c.waiting

theorem Good.fits {s v c} (g : Good L θ s v c) : Fits θ v c := ⟨g.right.names,g.right.defs,g.facts⟩
theorem familyOf {env : UK2.Env} {k f} (h : UK2.family env k = .ok f) : ∃ b, env.families.lookup k = some (b,f) := by
  unfold UK2.family at h
  cases q : env.families.lookup k with
  | none => simp only [q] at h; cases h
  | some p => simp only [q] at h; cases h; exact ⟨p.1,rfl⟩

section
variable {s : Sig} {v : View} {c d : Case}

theorem runSettle {t u} (h : settle t v c = .ok (u,d)) : d = c ∧ settleIn v.w.defs c.facts t = .ok u := by
  unfold settle at h
  obtain ⟨_,_,p,h⟩ := runBind.mp h; cases p
  obtain ⟨_,_,p,h⟩ := runBind.mp h; cases p
  obtain ⟨p,rfl⟩ := runOfE h
  exact ⟨rfl,p⟩
theorem Made.settles (m : Made L v c) {t u} (h : settle t v c = .ok (u,d)) (k : In L 0 t) : d = c ∧ In L 0 u := by
  obtain ⟨rfl,p⟩ := runSettle h
  exact ⟨rfl,settleIn' (fun k t e => (m.known.defs k t e).2.mono m.plain) m.facts p k⟩
theorem Good.settles (g : Good L θ s v c) {t u} (h : settle t v c = .ok (u,d)) : Agree θ t u := by
  obtain ⟨rfl,p⟩ := runSettle h
  exact settleSame g.fits.names.closed g.fits.defs g.fits.facts p

theorem Made.learn (m : Made L v c) {a b} (ka : In L 0 a) (kb : In L 0 b) : Made L v {c with facts := c.facts ++ [(a,b)]} :=
  ⟨m.known,m.plain,m.fresh,m.parts,m.below,fun f i => (List.mem_append.mp i).elim (m.facts f) fun i => by cases List.mem_singleton.mp i; exact ⟨ka,kb⟩,m.typed,m.vars,⟨m.reserved.live,m.reserved.entries,m.reserved.table⟩,m.scope⟩
theorem Good.learn (g : Good L θ s v c) {a b} (h : Agree θ a b) : Good L θ s v {c with facts := c.facts ++ [(a,b)]} :=
  ⟨g.right,fun f i => (List.mem_append.mp i).elim (g.facts f) fun i => by cases List.mem_singleton.mp i; exact h,g.typed,g.vars,g.captured⟩

/-- What learning an equation leaves alone. -/
def Beside (c d : Case) : Prop := d.parts = c.parts ∧ d.env = c.env ∧ d.next = c.next

theorem allTrue {α} {P : Case → Prop} {f : α → R Bool} : ∀ {xs : List α}, (∀ x ∈ xs, ∀ c r d, P c → f x v c = .ok (r,d) → r = true ∧ P d) →
    ∀ {c r d}, P c → xs.allM f v c = .ok (r,d) → r = true ∧ P d
  | [],_,_,_,_,p,h => by cases h; exact ⟨rfl,p⟩
  | x::xs,w,c,r,d,p,h => by
    rw [List.allM] at h
    obtain ⟨b,e,q,h⟩ := runBind.mp h
    obtain ⟨rfl,p⟩ := w x (.head _) _ _ _ p q
    exact allTrue (fun y m => w y (.tail _ m)) p h

theorem runUnreachable {α} {v c} : (unreachable : R α) v c = .error (.never c.waiting) ∨ ∃ m, (unreachable : R α) v c = .error (.wrong m) := .inl rfl
theorem unreachableOk {α} {v c} {r : α × Case} (e : (unreachable : R α) v c = .ok r) : False := by
  rcases runUnreachable (α := α) (v := v) (c := c) with q | ⟨_,q⟩ <;> rw [q] at e <;> cases e
theorem runError {α β} {x : R α} {f : α → R β} {v c e} (h : (x >>= f) v c = .error e) :
    x v c = .error e ∨ ∃ a d, x v c = .ok (a,d) ∧ f a v d = .error e := by
  change Except.bind (x v c) (fun p => f p.1 v p.2) = _ at h
  cases q : x v c with
  | error => rw [q] at h; exact .inl (by cases h; rfl)
  | ok p => rw [q] at h; exact .inr ⟨_,_,rfl,h⟩

theorem partsRun {k : String} : ∀ {fs seen c}, ∃ y, partsOf k fs seen v c = .ok y
  | [],_,_ => ⟨_,rfl⟩
  | f::fs,seen,c => by
    obtain ⟨y,h⟩ := partsRun (k := k) (fs := fs) (seen := .global (partName c.parts)::seen)
      (c := {c with parts := c.parts+1, env := {c.env with globals := ⟨partName c.parts,⟨reuse,UK2.subst seen (f.binding k).ty⟩,.external⟩ :: c.env.globals}})
    exact ⟨y,h⟩

/-- Two indices that are equal are never said to clash, and what is learned holds. -/
theorem agreeGood : ∀ {n a b c r d}, agree n a b v c = .ok (r,d) → Made L v c → Good L θ s v c → In L 0 a → In L 0 b →
    Agree θ a b → r = true ∧ Made L v d ∧ Good L θ s v d ∧ Beside c d := by
  intro n
  induction n with
  | zero => intro _ _ _ _ _ h; cases h
  | succ n ih =>
    intro a b c r d h m g ka kb e
    unfold agree at h
    obtain ⟨a',_,p,h₁⟩ := runBind.mp h
    clear h
    have ea := g.settles p
    obtain ⟨rfl,ka⟩ := m.settles p ka
    obtain ⟨b',c₂,q,h⟩ := runBind.mp h₁
    clear h₁
    have eb := g.settles q
    obtain ⟨rfl,kb⟩ := m.settles q kb
    have e := (ea.symm.trans e).trans eb
    split at h
    · cases h; exact ⟨rfl,m,g,rfl,rfl,rfl⟩
    split at h
    · rename_i k i xs l j ys _
      have w := e
      simp only [Agree,SigMap.act,erase] at w
      obtain ⟨same,rfl,w'⟩ := OneContext.Moves.Even.ofIntro w
      have w' := w'.drop (θ.fam k).args.length
      rw [← List.map_drop,← List.map_drop,List.drop_left,g.right.names.closed.alike _ _ same,List.drop_left] at w'
      have len := w'.size
      simp only [List.length_map] at len
      rw [ite_eq_right (by simp [len])] at h
      have := allTrue (P := fun e => (Made L v e ∧ Good L θ s v e) ∧ Beside c₂ e) (fun x z c' r d p q => by
        obtain ⟨i,q'⟩ := List.mem_iff_getElem?.mp z
        obtain ⟨p1,p2⟩ := List.getElem?_zip_eq_some.mp q'
        obtain ⟨u,m',g',b'⟩ := ih q p.1.1 p.1.2 (Ins.mem ka (List.mem_of_getElem? p1))
          (Ins.mem kb (List.mem_of_getElem? p2)) (w'.get (i := i) (by simp [p1]) (by simp [p2]))
        exact ⟨u,⟨m',g'⟩,b'.1.trans p.2.1,b'.2.1.trans p.2.2.1,b'.2.2.trans p.2.2.2⟩) ⟨⟨m,g⟩,rfl,rfl,rfl⟩ h
      exact ⟨this.1,this.2.1.1,this.2.1.2,this.2.2⟩
    · obtain ⟨_,_,p,h⟩ := runBind.mp h; cases p; cases h
      exact ⟨rfl,m.learn kb ka,g.learn e.symm,rfl,rfl,rfl⟩
    · obtain ⟨_,_,p,h⟩ := runBind.mp h; cases p; cases h
      exact ⟨rfl,m.learn ka kb,g.learn e,rfl,rfl,rfl⟩

/-- One more field. -/
theorem partGood {a x t} (h : part a v c = .ok (x,d)) (m : Made L v c) (g : Good L θ s v c) (k : In L 0 a) (j : El s.fams t (θ.act a)) (sh : Shut t) :
    ∃ L' θ', (∀ k, L k → L' k) ∧ Ext L θ θ' ∧ Made L' v d ∧ Good L' θ' s v d ∧ θ'.act x = t ∧ In L' 0 x ∧
      d.facts = c.facts ∧ d.env.families = c.env.families ∧ d.next = c.next := by
  unfold part known at h
  obtain ⟨_,_,p,h⟩ := runBind.mp h; cases p
  obtain ⟨_,_,p,h⟩ := runBind.mp h; cases p
  obtain ⟨_,_,p,h⟩ := runBind.mp h; cases p
  cases h
  have new : ¬ L (partName c.parts) := fun h => Nat.lt_irrefl _ (m.parts _ h)
  have ext : Ext L θ (SigMap.set θ (partName c.parts) t) := ⟨rfl,fun k o => setThere fun e => new (e ▸ o)⟩
  have cl := setClosed (k := partName c.parts) g.right.names.closed sh
  have sub : ∀ k, L k → L k ∨ k = partName c.parts := fun _ => .inl
  refine ⟨fun k => L k ∨ k = partName c.parts,_,sub,ext,⟨m.known,fun k p => .inl (m.plain k p),?_,?_,?_,?_,?_,fun x i => ⟨(m.vars x i).1.mono sub,(m.vars x i).2.mono sub⟩,?_,m.scope.mono sub⟩,
    ⟨g.right.ext m.known m.plain ext cl,?_,?_,fun x i => by rw [ext.act (m.vars x i).1,ext.act (m.vars x i).2]; exact g.vars x i, g.captured.ext m.scope ext⟩,by simp only [SigMap.act]; exact setHere ..,.inr rfl,rfl,rfl,rfl⟩
  · intro n h; exact h.elim (m.fresh n) fun e => (freshPart e).elim
  · intro n h
    rcases h with h | h
    · exact Nat.lt_succ_of_lt (m.parts n h)
    · cases partInj h; exact Nat.lt_succ_self _
  · intro e i
    cases i with
    | head => exact ⟨fun n e => (freshPart e.symm).elim,fun n e => by cases partInj e; exact Nat.lt_succ_self _⟩
    | tail _ i => exact ⟨(m.below e i).1,fun n h => Nat.lt_succ_of_lt ((m.below e i).2 n h)⟩
  · exact fun f i => ⟨(m.facts f i).1.mono sub,(m.facts f i).2.mono sub⟩
  · intro e i x l
    cases i with
    | head => exact k.mono sub
    | tail _ i =>
      rcases l with l | l
      · exact (m.typed e i x l).mono sub
      · exact (Nat.lt_irrefl _ ((m.below e i).2 _ l)).elim
  · refine ⟨fun n p => p.elim (m.reserved.live n) (fun e => (waitPart e).elim),?_,?_⟩
    · intro x i n e
      cases i with
      | head => exact (waitPart e.symm).elim
      | tail _ i => exact m.reserved.entries _ i n e
    · intro f i
      exact ⟨(m.reserved.table _ i).1,.tail _ (m.reserved.table _ i).2⟩
  · exact fun f i => (ext.agree (m.facts f i).1 (m.facts f i).2).mpr (g.facts f i)
  · intro e i x l
    cases i with
    | head => rw [ext.act k,setHere]; exact j
    | tail _ i =>
      rcases l with l | l
      · rw [ext.act (m.typed e i x l),ext.glob _ l]; exact g.typed e i x l
      · exact (Nat.lt_irrefl _ ((m.below e i).2 _ l)).elim

theorem partsGood {k : String} : ∀ {fs seen c L θ out xs}, partsOf k fs seen v c = .ok (out,d) → Made L v c → Good L θ s v c →
    Tele Plain seen.length (fs.map (Field.binding k)) → Ins L 0 seen →
    Vals s.fams (seen.map θ.act) (fs.map fun f => θ.binder (f.binding k)) xs → (∀ x ∈ xs, Shut x) →
    ∃ L' θ', (∀ k, L k → L' k) ∧ Ext L θ θ' ∧ Made L' v d ∧ Good L' θ' s v d ∧ out.map θ'.act = xs.reverse ++ seen.map θ.act ∧ Ins L' 0 out ∧
      d.facts = c.facts ∧ d.env.families = c.env.families ∧ d.next = c.next ∧ out.length = seen.length + fs.length
  | [],seen,c,L,θ,out,xs,h,m,g,_,ks,j,_ => by
    cases h
    cases xs with
    | nil => exact ⟨L,θ,fun _ h => h,.refl _ _,m,g,by simp,ks,rfl,rfl,rfl,rfl⟩
    | cons => exact j.elim
  | f::fs,seen,c,L,θ,out,xs,h,m,g,kf,ks,j,sh => by
    cases xs with
    | nil => exact j.elim
    | cons x xs =>
    obtain ⟨j,r⟩ := j
    unfold partsOf at h
    obtain ⟨y,e,p,h⟩ := runBind.mp h
    have cl := g.right.names.closed
    have kt : In L 0 (UK2.subst seen (f.binding k).ty) := In.subst (by rw [Nat.zero_add]; exact kf.1.mono m.plain) ks
    obtain ⟨L₁,θ₁,w₁,e₁,m₁,g₁,ay,ky,ef,ev,en⟩ := partGood p m g kt (by rw [SigMap.actSub cl]; exact j) (sh _ (.head _))
    obtain ⟨L₂,θ₂,w₂,e₂,m₂,g₂,ao,ko,ef',ev',en',len⟩ := partsGood (xs := xs) h m₁ g₁ kf.2 ⟨ky,ks.mono w₁⟩ (by
        rw [List.map_cons,ay,e₁.acts ks]
        have := (e₁.mono m.plain).tele kf.2
        rw [List.map_map,List.map_map] at this
        exact this.symm ▸ r) fun x m => sh x (.tail _ m)
    exact ⟨L₂,θ₂,fun k h => w₂ k (w₁ k h),e₁.trans e₂ w₁,m₂,g₂,by rw [ao,List.map_cons,ay,e₁.acts ks]; simp,ko,ef'.trans ef,ev'.trans ev,en'.trans en,
      by rw [len]; simp; omega⟩

/-- Learning from two indices never says by itself that the shape is impossible. -/
theorem agreeSays : ∀ {n a b c}, agree n a b v c ≠ .error .impossible := by
  have plain : ∀ {t c}, settle t v c ≠ .error .impossible := by
    intro t c h
    unfold settle at h
    rcases runError h with h | ⟨_,_,p,h⟩
    · cases h
    cases p
    rcases runError h with h | ⟨_,_,p,h⟩
    · cases h
    cases p
    unfold ofE at h
    cases q : settleIn v.w.defs c.facts t with
    | ok => rw [q] at h; cases h
    | error => rw [q] at h; cases h
  have all : ∀ {f : Expr × Expr → R Bool}, (∀ x c, f x v c ≠ .error .impossible) → ∀ {xs : List (Expr × Expr)} {c}, (xs.allM f : R Bool) v c ≠ .error .impossible := by
    intro f w xs
    induction xs with
    | nil => intro c h; cases h
    | cons x xs ih =>
      intro c h
      rw [List.allM] at h
      rcases runError h with h | ⟨b,_,_,h⟩
      · exact w _ _ h
      · cases b
        · cases h
        · exact ih h
  intro n
  induction n with
  | zero => intro _ _ _ h; cases h
  | succ n ih =>
    intro a b c h
    unfold agree at h
    rcases runError h with h | ⟨a',_,_,h₁⟩
    · exact plain h
    rcases runError h₁ with h | ⟨b',_,_,h₂⟩
    · exact plain h
    split at h₂
    · cases h₂
    split at h₂
    · split at h₂
      · cases h₂
      · exact all (fun x c => ih) h₂
    · cases h₂
    · cases h₂
theorem agreesSays {n} {g : Expr × Expr → Expr} : ∀ {xs : List (Expr × Expr)} {c}, (xs.allM (fun p => agree n p.1 (g p)) : R Bool) v c ≠ .error .impossible := by
  intro xs
  induction xs with
  | nil => intro c h; cases h
  | cons x xs ih =>
    intro c h
    rw [List.allM] at h
    rcases runError h with h | ⟨b,_,_,h⟩
    · exact agreeSays h
    · cases b
      · cases h
      · exact ih h

theorem runLearn {a b : Expr} {r} (h : learn a b v c = .ok (r,d)) : d = {c with facts := c.facts ++ [(a,b)]} := by
  unfold learn at h; cases h; rfl

/-- Every function that waits has a member of its type, whatever the values that
were unknown where it was read. The kernel term has such a function in its place. -/
def Filled (s : Sig) (ws : List Waiting) : Prop := ∀ w ∈ ws, ∀ L θ, Made L w.view ⟨w.start,[]⟩ → Good L θ s w.view ⟨w.start,[]⟩ →
  Ty s.fams (θ.act w.type) → ∃ u, Shut u ∧ El s.fams u (θ.act w.type)

/-- The value `t`, which `x` wants to open, is a member of its type. -/
def Opens (s : Sig) (x : R Unit) (v : View) (L : String → Prop) (θ : SigMap) : Prop := ∀ L' θ' c t a ws, c.waiting = [] → (∀ k, L k → L' k) → Ext L θ θ' →
  Made L' v c → Good L' θ' s v c → x v c = .error (.open_ t a ws) → Filled s ws → In L' 0 t ∧ In L' 0 a ∧ El s.fams (θ'.act t) (θ'.act a)

theorem Good.shut (g : Good L θ s v c) {t} (h : In L 0 t) : Shut (θ.act t) := fun r => actedIn g.right.names.closed r h

/-- **One of the shapes of a closed value is good.** -/
theorem shapesCover (D : Declared s) (full : s.holes = []) (m : Made L v c) (g : Good L θ s v c) {t a r} (kt : In L 0 t) (ka : In L 0 a)
    (j : El s.fams (θ.act t) (θ.act a)) (q : shapes t a v c = .ok r)
    (fine : ∀ x ∈ r.1, x v c = .error .impossible ∨ ∃ e, x v c = .ok ((),e)) :
    ∃ x ∈ r.1, ∃ e L' θ', x v c = .ok ((),e) ∧ (∀ k, L k → L' k) ∧ Ext L θ θ' ∧ Made L' v e ∧ Good L' θ' s v e ∧ e.next = c.next := by
  have cl := g.right.names.closed
  unfold shapes at q
  split at q
  · rename_i u w A B
    cases q
    simp only [SigMap.act] at j
    obtain ⟨x,y,sx,sy,st,jx,jy⟩ := j.pair (g.shut kt) (θ.act (.sigma u w A B)) (g.shut ka)
    refine ⟨_,.head _,?_⟩
    rcases fine _ (.head _) with bad | ⟨e,ok⟩
    · exfalso
      revert bad
      simp only [part,known]
      intro h; cases h
    · obtain ⟨u,c1,p,h₁⟩ := runBind.mp ok
      obtain ⟨w,c2,q,h₂⟩ := runBind.mp h₁
      obtain ⟨L₁,θ₁,w₁,e₁,m₁,g₁,ax,kx,_,_,n₁⟩ := partGood p m g ka.1 jx sx
      have kB : In L₁ 0 (UK2.subst [u] B) := In.subst (xs := [u]) (ka.2.mono w₁) ⟨kx,trivial⟩
      obtain ⟨L₂,θ₂,w₂,e₂,m₂,g₂,ay,ky,_,_,n₂⟩ := partGood q m₁ g₁ kB (by
        rw [SigMap.actSub g₁.right.names.closed,List.map_cons,List.map_nil,ax,e₁.act ka.2]; exact jy) sy
      have eT := e₁.trans e₂ w₁
      have wT := fun k h => w₂ k (w₁ k h)
      cases runLearn h₂
      refine ⟨_,L₂,θ₂,ok,wT,eT,m₂.learn (kt.mono wT) ⟨ka.mono wT,kx.mono w₂,ky⟩,g₂.learn ?_,n₂.trans n₁⟩
      unfold Agree
      rw [eT.act kt]
      simp only [SigMap.act,erase,ay,e₂.act kx,ax]
      simpa only [OneContext.Moves.Ev,erase] using st
  · rename_i k ix
    obtain ⟨_,_,p,q₁⟩ := runBind.mp q; cases p
    obtain ⟨f,_,p,q₂⟩ := runBind.mp q₁
    obtain ⟨found,e⟩ := runOfE p
    rw [e] at q₂
    obtain ⟨_,_,p,q₃⟩ := runBind.mp q₂; cases p
    cases hi : v.w.instOf k ix with
    | none => rw [show (World.instOf v.w k ix) = none from hi] at q₃; cases q₃
    | some inst =>
      rw [show (World.instOf v.w k ix) = some inst from hi] at q₃
      dsimp only at q₃
      split at q₃
      · cases q₃
      rename_i open_
      have q₃ : _ = r := Except.ok.inj q₃
      subst q₃
      have shown : ¬ Hidden v k := by
        rintro ⟨i,mi,rfl,o⟩
        have mem := List.mem_of_find?_eq_some hi
        have here := List.find?_some hi
        simp only [Bool.and_eq_true,beq_iff_eq] at here
        exact open_ ((m.known.hidden i mi o).2 inst mem here.1)
      obtain ⟨b,found⟩ := familyOf found
      obtain ⟨_,plain⟩ := m.known.tables k b f found
      obtain ⟨G,S⟩ := g.right.tables k b f found
      simp only [SigMap.act] at j
      obtain ⟨j,row',xs,tag,sx,st,args,land⟩ := j.dataAt D full S.found (S.first shown) (g.shut kt) (fun x i => by
        obtain ⟨x,i',rfl⟩ := List.mem_map.mp i; exact g.shut (Ins.mem ka i'))
      obtain ⟨row,tag,fe,re⟩ := S.row shown tag
      have args := args.retype fe
      have land := Ev.back re land
      have mem := List.mem_of_getElem? tag
      obtain ⟨kf,kr⟩ := plain row mem
      have known_ : inst.ctors.any (·.2 == j) = true := by
        cases b' : inst.ctors.any (·.2 == j) with
        | true => rfl
        | false =>
          exfalso
          obtain ⟨p,l,a,l',b,h1,h2,ne⟩ := m.known.sorted k b f ix inst j row found hi tag b'
          have := land.get (i := p) (by simp [h1]; rfl) (by simp [h2]; rfl)
          simp only [OneContext.Moves.Ev,SigMap.act,List.map_nil,UK2.subst,mapVars,erase] at this
          exact ne (OneContext.Moves.Even.ofIntro this).2.1
      have mm : shapeOf t k ix row j ∈ f.rows.zipIdx.filterMap fun (row,j) => if !inst.ctors.any (·.2 == j) then none else some (shapeOf t k ix row j) :=
        List.mem_filterMap.mpr ⟨(row,j),List.mem_of_getElem? (i := j) (by simp [tag]),by dsimp only; rw [known_]; rfl⟩
      refine ⟨_,mm,?_⟩
      have here := fine _ mm
      have size : xs.length = row.fields.length := by simpa using args.length
      have runs : ∀ {out d}, partsOf k row.fields [] v c = .ok (out,d) → ∃ L' θ', (∀ k, L k → L' k) ∧ Ext L θ θ' ∧ Made L' v d ∧ Good L' θ' s v d ∧
          out.map θ'.act = xs.reverse ∧ Ins L' 0 out ∧ d.next = c.next ∧ out.length = row.fields.length := fun h => by
        obtain ⟨L',θ',a,b,c,d,e,f,_,_,g,h⟩ := partsGood (xs := xs) h m g kf trivial (by
          rw [List.map_nil]
          rwa [List.map_map] at args) sx
        exact ⟨L',θ',a,b,c,d,by simpa using e,f,g,by simpa using h⟩
      have index : ∀ {out L' θ'}, (∀ k, L k → L' k) → Ext L θ θ' → θ'.Closed → out.map θ'.act = xs.reverse → Ins L' 0 out → out.length = row.fields.length →
          ∀ p ∈ ix.zip row.result, In L' 0 p.1 ∧ In L' 0 (UK2.subst out p.2) ∧ Agree θ' p.1 (UK2.subst out p.2) := by
        intro out L' θ' w e cl' ao ko len p i
        obtain ⟨i,q⟩ := List.mem_iff_getElem?.mp i
        obtain ⟨p1,p2⟩ := List.getElem?_zip_eq_some.mp q
        have k1 := Ins.mem ka (List.mem_of_getElem? p1)
        have k2 := kr.mem (List.mem_of_getElem? p2)
        refine ⟨k1.mono w,In.subst (by rw [Nat.zero_add,len]; exact k2.mono fun k h => w k (m.plain k h)) ko,?_⟩
        unfold Agree
        rw [e.act k1,SigMap.actSub cl',ao,(e.mono m.plain).act k2]
        exact land.get (i := i) (by simp [p1]) (by simp [p2])
      unfold shapeOf at here ⊢
      -- The indices never clash.
      have after : ∀ {out d r e}, partsOf k row.fields [] v c = .ok (out,d) →
          ((ix.zip row.result).allM (fun (i,r) => agree Reread.deep i (UK2.subst out r)) : R Bool) v d = .ok (r,e) →
          r = true ∧ ∃ L' θ', (∀ k, L k → L' k) ∧ Ext L θ θ' ∧ Made L' v e ∧ Good L' θ' s v e ∧ e.next = c.next ∧ out.map θ'.act = xs.reverse ∧ Ins L' 0 out := by
        intro out d r e h q
        obtain ⟨L',θ',w,x,m',g',ao,ko,n',len⟩ := runs h
        have good := index w x g'.right.names.closed ao ko len
        obtain ⟨u,⟨m'',g''⟩,b⟩ := allTrue (P := fun e => (Made L' v e ∧ Good L' θ' s v e) ∧ Beside d e) (fun p i c' r d' z q => by
          obtain ⟨k1,k2,a⟩ := good p i
          obtain ⟨u,m'',g'',b⟩ := agreeGood q z.1.1 z.1.2 k1 k2 a
          exact ⟨u,⟨m'',g''⟩,b.1.trans z.2.1,b.2.1.trans z.2.2.1,b.2.2.trans z.2.2.2⟩) ⟨⟨m',g'⟩,rfl,rfl,rfl⟩ q
        exact ⟨u,L',θ',w,x,m'',g'',b.2.2.trans n',ao,ko⟩
      rcases here with bad | ⟨e,ok⟩
      · exfalso
        obtain ⟨⟨out,d₁⟩,p⟩ := partsRun (v := v) (k := k) (fs := row.fields) (seen := []) (c := c)
        rcases runError bad with h | ⟨_,_,p',h₁⟩
        · rw [p] at h; cases h
        cases p.symm.trans p'
        rcases runError h₁ with h | ⟨yes,d₂,q,h₂⟩
        · exact agreesSays (g := fun p => UK2.subst out p.2) h
        obtain ⟨rfl,_⟩ := after p q
        rw [ite_eq_left rfl] at h₂
        cases h₂
      · obtain ⟨out,d₁,p,h₁⟩ := runBind.mp ok
        obtain ⟨yes,d₂,q,h₂⟩ := runBind.mp h₁
        obtain ⟨rfl,L',θ',w,x,m',g',n',ao,ko⟩ := after p q
        rw [ite_eq_left rfl] at h₂
        cases runLearn h₂
        refine ⟨_,L',θ',ok,w,x,m'.learn (kt.mono w) ko.reverse,g'.learn ?_,n'⟩
        unfold Agree
        rw [x.act kt]
        simp only [SigMap.act,x.fam,List.map_reverse,ao,List.reverse_reverse]
        exact st
  · cases q

/-- The numbers for the unknown values of a reading start anew. -/
theorem Made.again (m : Made L v d) (h : d.next = c.next) : Made L v {d with next := c.next} := by
  have : {d with next := c.next} = d := by obtain ⟨⟨_,_,_,_⟩,_⟩ := d; cases h; rfl
  rw [this]; exact m

/-- Steps that leave the functions that wait and the types as they are. -/
def Steady {α} (x : R α) : Prop := ∀ v c r d, x v c = .ok (r,d) → d.waiting = c.waiting ∧ d.env.families = c.env.families
theorem Steady.pure {α} (r : α) : Steady (pure r) := fun _ _ _ _ q => by cases q; exact ⟨rfl,rfl⟩
theorem Steady.stop {α e} : Steady (throw e : R α) := fun _ _ _ _ q => by cases q
theorem Steady.bind {α β} {x : R α} {f : α → R β} (h : Steady x) (k : ∀ r, Steady (f r)) : Steady (x >>= f) := fun v c r d q => by
  obtain ⟨_,_,a,b⟩ := runBind.mp q
  exact ⟨(k _ _ _ _ _ b).1.trans (h _ _ _ _ a).1,(k _ _ _ _ _ b).2.trans (h _ _ _ _ a).2⟩
theorem Steady.settle (t) : Steady (settle t) := fun _ _ _ _ q => by rw [(runSettle q).1]; exact ⟨rfl,rfl⟩
theorem Steady.learn (a b) : Steady (learn a b) := fun _ _ _ _ q => by cases runLearn q; exact ⟨rfl,rfl⟩
theorem Steady.part (a) : Steady (part a) := fun _ _ _ _ q => by cases q; exact ⟨rfl,rfl⟩
theorem Steady.allM {α} {f : α → R Bool} (h : ∀ x, Steady (f x)) : ∀ xs : List α, Steady (xs.allM f)
  | [] => .pure _
  | x::xs => by rw [List.allM]; exact (h x).bind fun b => by cases b; exact .pure _; exact Steady.allM h xs
theorem Steady.agree : ∀ n a b, Steady (agree n a b)
  | 0,_,_ => .stop
  | n+1,a,b => by
    unfold Reread.agree
    refine (Steady.settle _).bind fun a => (Steady.settle _).bind fun b => ?_
    split
    · exact .pure _
    · split
      · split
        · exact .pure _
        · exact .allM (fun x => Steady.agree n _ _) _
      · exact Steady.bind (.learn _ _) fun _ => .pure _
      · exact Steady.bind (.learn _ _) fun _ => .pure _
theorem Steady.partsOf (k) : ∀ fs seen, Steady (partsOf k fs seen)
  | [],_ => .pure _
  | f::fs,seen => (Steady.part _).bind fun _ => Steady.partsOf k fs _
theorem Steady.shapeOf (t k ix row j) : Steady (shapeOf t k ix row j) := (Steady.partsOf _ _ _).bind fun _ => (Steady.allM (fun _ => .agree _ _ _) _).bind fun b => by
  split
  · exact .learn _ _
  · exact .stop
theorem shapesSatisfy {P : R Unit → Prop} {t a r}
    (pair : ∀ b c s u, P (do
      let x ← part s
      let y ← part (UK2.subst [x] u)
      learn t (.pack (.sigma b c s u) x y)))
    (ctor : ∀ k ix r j, P (shapeOf t k ix r j))
    (q : shapes t a v c = .ok r) : ∀ x ∈ r.1, P x := by
  unfold shapes at q
  split at q
  · cases q
    intro x i
    cases List.mem_singleton.mp i
    exact pair _ _ _ _
  · rename_i k ix
    obtain ⟨_,_,p,q₁⟩ := runBind.mp q; cases p
    obtain ⟨f,_,p,q₂⟩ := runBind.mp q₁
    obtain ⟨_,rfl⟩ := runOfE p
    obtain ⟨_,_,p,q₃⟩ := runBind.mp q₂; cases p
    cases hi : v.w.instOf k ix with
    | none => rw [show (World.instOf v.w k ix) = none from hi] at q₃; cases q₃
    | some inst =>
      rw [show (World.instOf v.w k ix) = some inst from hi] at q₃
      dsimp only at q₃
      split at q₃
      · cases q₃
      have q₃ : _ = r := Except.ok.inj q₃
      subst q₃
      intro x i
      obtain ⟨⟨row,j⟩,_,e⟩ := List.mem_filterMap.mp i
      dsimp only at e
      split at e
      · cases e
      · cases e; exact ctor _ _ _ _
  · cases q

theorem shapesSteady {t a r} (q : shapes t a v c = .ok r) : ∀ x ∈ r.1, Steady x :=
  shapesSatisfy (P := Steady)
    (fun _ _ _ _ => (Steady.part _).bind fun _ => (Steady.part _).bind fun _ => .learn _ _)
    (fun _ _ _ _ => .shapeOf _ _ _ _ _) q

/-- Keeping a table changes no previous obligations. This is the precise
    additional typing obligation for a fixed interpretation and live set. -/
theorem Good.keep_iff (g : Good L θ s v c) (ws : List Waiting) :
    Good L θ s v (c.keep ws) ↔ Captured s θ ws ∧
    ∀ f ∈ ws.take (ws.length - c.waiting.length), L f.name →
      El s.fams (θ.glob f.name) (θ.act f.type) := by
  constructor
  · intro h
    refine ⟨h.captured,?_⟩
    intro f mem l
    exact h.typed ⟨f.name,⟨reuse,f.type⟩,.external⟩
      (List.mem_append_left _ (List.mem_map.mpr ⟨f,mem,rfl⟩)) rfl l
  · rintro ⟨captured,added⟩
    refine ⟨g.right,g.facts,?_,g.vars,captured⟩
    intro x mem ext l
    rcases List.mem_append.mp mem with m|m
    · obtain ⟨f,i,rfl⟩ := List.mem_map.mp m
      exact added f i l
    · exact g.typed x m ext l

theorem Made.keep (m : Made L v c) (ws : List Waiting) (names : Reserved L (c.keep ws)) (scope : InScope L v ws)
    (added : ∀ f ∈ ws.take (ws.length - c.waiting.length),
      ((∀ n, f.name ≠ freshName n) ∧ ∀ n, f.name ≠ partName n) ∧ In L 0 f.type) : Made L v (c.keep ws) := by
  refine ⟨m.known,m.plain,m.fresh,m.parts,?_,m.facts,?_,m.vars,names,scope⟩
  · intro x mem
    rcases List.mem_append.mp mem with h|h
    · obtain ⟨f,i,rfl⟩ := List.mem_map.mp h
      exact ⟨fun n e => ((added f i).1.1 n e).elim,fun n e => ((added f i).1.2 n e).elim⟩
    · exact m.below x h
  · intro x mem ext l
    rcases List.mem_append.mp mem with h|h
    · obtain ⟨f,i,rfl⟩ := List.mem_map.mp h
      exact (added f i).2
    · exact m.typed x h ext l

#print axioms Good.keep_iff
#print axioms Made.keep

/-- The stored functions can be interpreted before opening the next value.
    The interpretation may be extended, but must preserve all earlier live
    constants. The table predicate is stable under passage to a shape. -/
def InterpretsOpen (s : Sig) (x : R Unit) (v : View) (L : String → Prop) (θ : SigMap)
    (T : List Waiting → Prop) : Prop :=
  ∀ L' θ' c t a ws, T c.waiting → (∀ k, L k → L' k) → Ext L θ θ' →
    Made L' v c → Good L' θ' s v c → x v c = .error (.open_ t a ws) →
    ∃ M η, T ws ∧ (∀ k, L' k → M k) ∧ Ext L' θ' η ∧
      Made M v (c.keep ws) ∧ Good M η s v (c.keep ws) ∧
      In M 0 t ∧ In M 0 a ∧ El s.fams (η.act t) (η.act a)

/-- A comparison may keep functions across a split. Only the interpretation
    of the retained case, and not the history of how it arose, is needed. -/
theorem Covered.withTable (D : Declared s) (full : s.holes = []) {x : R Unit} {T : List Waiting → Prop}
    (start : T c.waiting) (o : InterpretsOpen s x v L θ T)
    (h : Covered x v c) (m : Made L v c) (g : Good L θ s v c) :
    ∃ e L' θ', (T e.waiting ∧ e.env.families = c.env.families) ∧ (∀ k, L k → L' k) ∧
      Ext L θ θ' ∧ Made L' v e ∧ Good L' θ' s v e ∧
      ((∃ r, x v e = .ok r) ∨ ∃ ws, x v e = .error (.never ws)) := by
  obtain ⟨e,⟨L',θ',st,w,x,m',g'⟩,r⟩ := Covered.found (P := fun e => ∃ L' θ',
      (T e.waiting ∧ e.env.families = c.env.families) ∧ (∀ k, L k → L' k) ∧
      Ext L θ θ' ∧ Made L' v e ∧ Good L' θ' s v e)
    (fun e t a ws ss d ⟨L',θ',st,w,ext,m',g'⟩ q z f => by
      obtain ⟨M,η,tab,sub,ex,mk,gk,kt,ka,j⟩ := o L' θ' e t a ws st.1 w ext m' g' q
      obtain ⟨y,i,e',L'',η',run,w',ext',m'',g'',n⟩ := shapesCover D full mk gk kt ka j z f
      have keep := shapesSteady z y i _ _ _ _ run
      have le := fun k p => sub k (w k p)
      have tab' : T e'.waiting := keep.1.symm ▸ (show T (e.keep ws).waiting from tab)
      exact ⟨y,i,e',run,L'',η',⟨tab',keep.2.trans st.2⟩,fun k p => w' k (le k p),
        (ext.trans ex w).trans ext' le,m''.again n,⟨g''.right,g''.facts,g''.typed,g''.vars,g''.captured⟩⟩)
    h ⟨L,θ,⟨start,rfl⟩,fun _ h => h,.refl _ _,m,g⟩
  exact ⟨e,L',θ',st,w,x,m',g',r⟩

/-- **Every closed case is compared.** Whatever closed terms `θ` gives to the
constants, a comparison that went through all cases made it in a case that is
good for `θ`, extended to the fields of the values that were opened. There `x`
holds, or it says that the case is contradictory. -/
theorem Covered.good (D : Declared s) (full : s.holes = []) {x : R Unit} (still : c.waiting = []) (o : Opens s x v L θ)
    (clean : ∀ c t a ws, c.waiting = [] → x v c = .error (.open_ t a ws) → ws = []) (h : Covered x v c) (m : Made L v c) (g : Good L θ s v c) :
    ∃ e L' θ', (e.waiting = [] ∧ e.env.families = c.env.families) ∧ (∀ k, L k → L' k) ∧ Ext L θ θ' ∧ Made L' v e ∧ Good L' θ' s v e ∧ ((∃ r, x v e = .ok r) ∨ ∃ ws, x v e = .error (.never ws)) := by
  refine Covered.withTable D full (T := (· = [])) still ?_ h m g
  intro L' θ' e t a ws st w ext m' g' q
  obtain rfl := clean e t a ws st q
  have keep : e.keep [] = e := by
    cases e with | mk frame ws => change ws = [] at st; subst ws; rfl
  rw [keep]
  exact ⟨L',θ',rfl,fun _ p => p,.refl _ _,m',g',o L' θ' e t a [] st w ext m' g' q (fun _ i => by cases i)⟩
end
#print axioms Covered.withTable
#print axioms Covered.good
/-- The successful branch of a comparison that leaves no waiting names.
    Requests and contradictions are handled by the reading itself. -/
structure Rests (s : Sig) (v : View) (body : Syn) (a : Expr) : Prop where
  done : ∀ c r d, c.waiting = [] → check deep body a v c = .ok (r,d) → d.waiting = []


end Surface.Reread
