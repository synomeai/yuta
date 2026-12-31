import Live

/-! Copyability at the typed interface. Erasure and copyability are
independent: a linear argument may still have a copyable type. -/
namespace Arena.Ports
open UK2 UK3 OneContext Yuta.Memory Param
open YutaUsage (Grant)
variable {s : Sig} {g : Ctx} {t A : Expr} {b : Book} {i : Nat}
  {v : Value} {D : Fams} {m : Grant} {r : Rho}

-- Reuse the checker's inferred type and normalization proof.
def flag (ok : (flat s).Ready) (ctx : Formed s g) (t : Expr) : Option Bool :=
  match Generate.answer ok ctx t with
  | .no _ => none
  | .yes a _ u => some (OneContext.copies s (marks g) (M1.Total.nf a (typeSN ok.sig ctx u)))

theorem exactFlag (ok : (flat s).Ready) (ctx : Formed s g) (j : Types s g t A) :
    flag ok ctx t = some true ↔ Copyable s (marks g) A := by
  unfold flag
  cases Generate.answer ok ctx t with
  | no bad => exact (bad ⟨_,j⟩).elim
  | yes a h u =>
    have path := M1.Total.reaches (typeSN ok.sig ctx u)
    have join := (typeUnique j h).trans path.1.join
    simp only [Option.some.injEq]
    constructor
    · intro yes
      exact Copyable.join ⟨_,.refl,yes⟩ join.symm
    · intro cp
      obtain ⟨_,red,test⟩ := cp.join join
      rwa [← red.stable path.2] at test

theorem present (ok : (flat s).Ready) (ctx : Formed s g) (j : Has s g t) :
    ∃ z, flag ok ctx t = some z := by
  unfold flag
  cases Generate.answer ok ctx t with
  | no bad => exact (bad j).elim
  | yes => exact ⟨_,rfl⟩

-- A positive guarantee in an open context survives instantiation.
-- A negative answer can become positive after substitution.
theorem instantiate {σ : Sub} (ok : (flat s).Ready) (ctx : Formed s g)
    (j : Types s g t A) (img : Images s σ (marks g) (marks []))
    (h : flag ok ctx t = some true) :
    Copyable s (marks []) (UK3.run σ A) := ((exactFlag ok ctx j).mp h).sub img

theorem points (ok : (flat s).Ready) (book : SoundBook s b) (pt : Points b (.ptr i) t) :
    ∃ z, flag ok .nil t = some z ∧ (z = true ↔ shareAt s b.ty i) := by
  obtain ⟨_,_,_,j⟩ := pt.lookup book
  obtain ⟨z,eq⟩ := present ok .nil ⟨_,j⟩
  exact ⟨z,eq,by simpa only [shareAt,eq,Option.some.injEq] using exactFlag ok .nil j⟩


-- The descriptor is a compiler result, not a bit carried by a box.
structure Port where
  mode : Grant
  copyable : Bool
  deriving Repr, DecidableEq

def read (ok : (flat s).Ready) (ctx : Formed s g) (m : Grant) (t : Expr) : Option Port :=
  if m.live then (flag ok ctx t).map (Port.mk m) else none

def fields (ok : (flat s).Ready) (ctx : Formed s g) (ms : List Grant) (xs : List Expr) :=
  (ms.zip xs).filterMap fun z => read ok ctx z.1 z.2

def matchesSlot (s : Sig) (b : Book) (p : Port) (x : Yuta.Memory.Slot) :=
  p.mode = x.mode ∧ ∀ i, x.val = .ptr i → (p.copyable = true ↔ shareAt s b.ty i)

theorem slot {x} (ok : (flat s).Ready) (book : SoundBook s b)
    (pt : Points b v t) (j : Has s [] t) (live : m.live = true) (eq : x = Slot.mk m v) :
    ∃ p, read ok .nil m t = some p ∧ matchesSlot s b p x := by
  obtain ⟨z,h⟩ := present ok .nil j
  subst x
  refine ⟨⟨m,z⟩,by simp [read,live,h],rfl,?_⟩
  intro i ptr
  change v = .ptr i at ptr
  subst v
  obtain ⟨y,w,f⟩ := points ok book pt
  cases h.symm.trans w
  exact f

inductive Layout (s : Sig) (b : Book) : List Port → List Yuta.Memory.Slot → Prop where
  | nil : Layout s b [] []
  | cons {p x ps xs} : matchesSlot s b p x → Layout s b ps xs → Layout s b (p::ps) (x::xs)

theorem fieldPorts {ms fs ts} (ok : (flat s).Ready) (book : SoundBook s b)
    (j : ∀ t ∈ ts, Has s [] t) (fsAt : FieldsAt b ms fs ts) :
    Layout s b (fields ok .nil ms ts) fs := by
  induction fsAt with
  | nil => exact .nil
  | skip off _ ih =>
    simpa [fields,read,off] using ih (fun t m => j t (.tail _ m))
  | keep live pt _ ih =>
    obtain ⟨p,eq,h⟩ := slot ok book pt (j _ (.head _)) live rfl
    simp only [fields,List.zip_cons_cons,List.filterMap_cons,eq]
    exact .cons h (ih (fun t m => j t (.tail _ m)))

theorem argument {vs} (ok : (flat s).Ready) (book : SoundBook s b) (j : Has s [] t)
    (arg : Argument b m t vs) :
    Layout s b (read ok .nil m t).toList (paintValues [m] vs) := by
  cases arg with
  | off off => simp [read,off,paintValues]; exact .nil
  | on live pt =>
    obtain ⟨p,eq,h⟩ := slot ok book pt j live rfl
    simp only [eq,Option.toList_some,paintValues,List.filter_cons,live,ite_true]
    exact .cons h .nil

-- Captures are indexed by their original binder. Never compress indices
-- before asking Tree.reads, even when an earlier binder was erased.
def captures (ok : (flat s).Ready) (ctx : Formed s g) (body : Tree) (i : Nat) : Option Port := do
  let arg ← g[i]?
  if body.reads (i+1) then read ok ctx arg.mode (.var i) else none

theorem capture {σ : Sub} {u body} (ok : (flat s).Ready) (ctx : Formed s g)
    (stock : Stock s b g σ r u (fun i => Tree.reads body (i+1)))
    (hit : body.reads (i+1) = true) :
    ∃ x a z, r[i]? = some (some x) ∧ g[i]? = some a ∧ x.mode = a.mode ∧
      captures ok ctx body i = some ⟨x.mode,z⟩ ∧
      (z = true ↔ Copyable s (marks g) (lift (i+1) a.ty)) ∧ Points b x.val (σ i) := by
  obtain ⟨x,a,m,n,mode,live,pt,_⟩ := stock.read i hit
  have typed : Types s g (.var i) (lift (i+1) a.ty) := .var n
  obtain ⟨z,eq⟩ := present ok ctx ⟨_,typed⟩
  exact ⟨x,a,z,m,n,mode,by simp [captures,n,hit,read,← mode,live,eq],
    by simpa only [eq,Option.some.injEq] using exactFlag ok ctx typed,pt⟩


theorem stable {y} (ok : (flat s).Ready) (j : Has s [] t) (p : Star t y) :
    flag ok .nil t = flag ok .nil y := by
  obtain ⟨A,h⟩ := j
  have u := multiType ok.sig.tidy h p
  obtain ⟨x,l⟩ := present ok .nil ⟨_,h⟩
  obtain ⟨z,r⟩ := present ok .nil ⟨_,u⟩
  have eq := (exactFlag ok .nil h).trans (exactFlag ok .nil u).symm
  rw [l,r] at eq ⊢
  cases x <;> cases z <;> simp_all

theorem returned {y} (ok : (flat s).Ready) (j : Has s [] t)
    (red : Star t y) (book : SoundBook s b) (pt : Points b (.ptr i) y) :
    flag ok .nil t = some true ↔ shareAt s b.ty i := by
  obtain ⟨_,_,_,ty⟩ := pt.lookup book
  rw [stable ok j red]
  exact exactFlag ok .nil ty

-- The type of the application includes the actual dependent substitution.
theorem application {vs} (tab : Tabled D) (j : Has D.sig [] t)
    (ev : Applied D b v vs t) :
    ∃ c y w, Ext b c ∧ SoundBook D.sig c ∧ Star t w ∧ Points c y w ∧
      Apply (shareAt D.sig c.ty) b.objs v vs c.objs y ∧
      ∀ i, y = .ptr i → (flag (Generate.ready tab) .nil t = some true ↔ shareAt D.sig c.ty i) := by
  obtain ⟨c,y,w,ext,book,red,pt,run⟩ := ev
  refine ⟨c,y,w,ext,book,red,pt,run _ _ (.refl _),?_⟩
  rintro i rfl
  exact returned _ j red book pt

theorem actualCapture {σ : Sub} {u f x} (ok : (flat s).Ready) (book : SoundBook s b)
    (maps : Maps s σ g []) (st : Stock s b g σ r u f)
    (hit : (selectEnv f r)[i]? = some (some x)) :
    ∃ p, read ok .nil x.mode (σ i) = some p ∧ matchesSlot s b p x ∧
      (x.mode = reuse → p.copyable = true ∨ x.val = .unit) := by
  obtain ⟨a,lookup,_,live,pt,permit,_⟩ := st.captured hit
  obtain ⟨p,eq,m⟩ := slot (x := x) ok book pt ⟨_,maps _ _ lookup⟩ live rfl
  refine ⟨p,eq,m,fun reuseEq => ?_⟩
  cases e : x.val with
  | ptr j => exact .inl ((m.2 _ e).mpr (permit reuseEq _ e))
  | unit => exact .inr rfl
  | moved => have h := pt.1; rw [e] at h; cases h

theorem fieldSource {ms fs ts ys} (ok : (flat s).Ready) (book : SoundBook s b)
    (j : ∀ t ∈ ts, Has s [] t) (red : Compute.Stars ts ys) (fsAt : FieldsAt b ms fs ys) :
    Layout s b (fields ok .nil ms ts) fs := by
  induction red generalizing ms fs with
  | nil => cases fsAt; exact .nil
  | cons p _ ih =>
    cases fsAt with
    | skip off rest =>
      simpa [fields,read,off] using ih (fun _ m => j _ (.tail _ m)) rest
    | keep live pt rest =>
      obtain ⟨_,ty⟩ := j _ (.head _)
      obtain ⟨port,h,m⟩ := slot ok book pt ⟨_,multiType ok.sig.tidy ty p⟩ live rfl
      unfold read at h
      rw [← stable ok ⟨_,ty⟩ p] at h
      simp only [fields,List.zip_cons_cons,List.filterMap_cons,read,h]
      exact .cons m (ih (fun _ mem => j _ (.tail _ mem)) rest)

theorem arguments {ts xs ms} (tab : Tabled D) (j : ∀ x ∈ xs, Has D.sig [] x)
    (ev : ArgsResult D xs b r ts ms) :
    ∃ c vs, EvalArgs (shareAt D.sig c.ty) b.objs r ts c.objs (burn ts.reads r) vs ∧
      vs.length = (ms.filter Grant.live).length ∧
      Layout D.sig c (fields (Generate.ready tab) .nil ms xs) (paintValues ms vs) := by
  obtain ⟨c,vs,ys,_,book,red,len,fs,run⟩ := ev
  exact ⟨c,vs,run _ _ (.refl _),len,fieldSource _ book j red fs⟩


-- A callable summary keeps source indices for the retained environment.
structure Interface where
  input : Option Port
  output : Option Bool
  environment : List (Nat × Port)
  deriving Repr, DecidableEq

def function {k src} (ok : (flat s).Ready) (ctx : Formed s g)
    (h : Has s g (.lam k m A src)) : Interface :=
  let inner := Generate.extend (m := m) ctx (Generate.lamInv h).1
  let body := (Generate.build ok inner src (Generate.lamInv h).2).val
  ⟨read ok inner m (.var 0),flag ok inner src,
   (List.range g.length).filterMap fun i => (captures ok ctx body i).map (i,·)⟩

theorem functionIn {k src} (ok : (flat s).Ready) (ctx : Formed s g)
    (h : Has s g (.lam k m A src)) (live : m.live = true) :
    (function ok ctx h).input = some ⟨m,true⟩ ↔
      Copyable s (marks (⟨m,A⟩::g)) (lift 1 A) := by
  have j : Types s (⟨m,A⟩::g) (.var 0) (lift 1 A) := .var (b := ⟨m,A⟩) rfl
  rw [← exactFlag ok (Generate.extend ctx (Generate.lamInv h).1) j]
  simp [function,read,live]

theorem functionOut {k src B} (ok : (flat s).Ready) (ctx : Formed s g)
    (h : Has s g (.lam k m A src)) (j : Types s (⟨m,A⟩::g) src B) :
    (function ok ctx h).output = some true ↔ Copyable s (marks (⟨m,A⟩::g)) B :=
  exactFlag ok (Generate.extend ctx (Generate.lamInv h).1) j

theorem functionsCapture {k src p} (ok : (flat s).Ready) (ctx : Formed s g)
    (h : Has s g (.lam k m A src)) :
    (i,p) ∈ (function ok ctx h).environment ↔ i < g.length ∧
      captures ok ctx (Generate.build ok (Generate.extend ctx (Generate.lamInv h).1)
        src (Generate.lamInv h).2).val i = some p := by
  simp [function,List.mem_filterMap]

-- At the actual call, the dependent codomain is instantiated with x.
def call (ok : (flat s).Ready) (ctx : Formed s g) (fn x : Expr) :=
  (read ok ctx (Generate.binder ok ctx fn).val x,flag ok ctx (.app fn x))

theorem callAt {fn x k B T} (ok : (flat s).Ready) (ctx : Formed s g)
    (fnTy : Types s g fn T) (pi : Join T (.pi k m A B))
    (actual : Insts s g [] [⟨m,A⟩] [x]) :
    (call ok ctx fn x).1 = read ok ctx m x ∧
    ((call ok ctx fn x).2 = some true ↔ Copyable s (marks g) (UK2.subst [x] B)) :=
  ⟨by simp [call,(Generate.binder ok ctx fn).property fnTy pi],
    exactFlag ok ctx (.app fnTy pi actual)⟩

theorem checked {d t ty r} (gen : Prepared d t ty r) :
    ∃ a v y b, Derived d.fams.sig r a v y ∧ SoundBook d.fams.sig b ∧
      Eval (shareAt d.fams.sig b.ty) [] [] r b.objs [] v ∧
      ∀ i, v = .ptr i →
        (flag (Generate.ready d.log.tabled) .nil (Generate.Entry d t) = some true ↔
          shareAt d.fams.sig b.ty i) := by
  obtain ⟨a,v,y,_,_,_,_,_,red,_,_,_,ev⟩ := detailed gen
  obtain ⟨b,book,pt,eval,rec,path⟩ := ev
  refine ⟨a,v,y,b,⟨b,book,pt,eval,rec,path⟩,book,eval,?_⟩
  rintro i rfl
  exact returned _ (input gen.2.1 gen.1).has red book pt


#print axioms exactFlag
#print axioms callAt
#print axioms application
#print axioms argument
#print axioms actualCapture
#print axioms arguments
#print axioms checked
-- Inspect one typed source boundary. Reuse the mode computations from
-- Generate, including the modes of erased fields.
inductive Boundary where
  | closure (ports : Interface)
  | invoke (input : Option Port) (output : Option Bool)
  | data (slots : List Port)
  | value (output : Option Bool)
  deriving Repr, DecidableEq

def describe (ok : (flat s).Ready) (ctx : Formed s g) :
    (x : Expr) → Has s g x → Boundary
  | .lam .., h => .closure (function ok ctx h)
  | .app f x, _ => .invoke (call ok ctx f x).1 (call ok ctx f x).2
  | .pack a x y, h =>
    let bc := (Generate.pairModes ok ctx a (packNeeds h).1).val
    .data (fields ok ctx [bc.1,bc.2] [x,y])
  | .intro k i xs, _ =>
    let ms := (do
      let f ← s.find k
      let row ← f.shape.rows[i]?
      return Generate.modes k row).getD []
    .data (fields ok ctx ms xs)
  | x, _ => .value (flag ok ctx x)

def inspect (ok : (flat s).Ready) (ctx : Formed s g) (x : Expr) : Option Boundary :=
  match Generate.answer ok ctx x with
  | .yes _ j _ => some (describe ok ctx x ⟨_,j⟩)
  | .no _ => none

theorem inspectTyped (ok : (flat s).Ready) (ctx : Formed s g) (j : Has s g t) :
    inspect ok ctx t = some (describe ok ctx t j) := by
  unfold inspect
  cases Generate.answer ok ctx t with
  | yes => rfl
  | no bad => exact (bad j).elim

theorem introLayout {k i xs f row ts ms} (tab : Tabled D)
    (j : Has D.sig [] (.intro k i xs)) (key : D.sig.find k = some f)
    (tag : f.shape.rows[i]? = some row) (modes : ms = Generate.modes k row)
    (ev : ArgsResult D xs b r ts ms) :
    ∃ ps c vs, describe (Generate.ready tab) .nil (.intro k i xs) j = .data ps ∧
      EvalArgs (shareAt D.sig c.ty) b.objs r ts c.objs (burn ts.reads r) vs ∧
      Layout D.sig c ps (paintValues ms vs) := by
  obtain ⟨c,vs,run,_,lay⟩ := arguments tab (Generate.fieldsInv j key tag) ev
  exact ⟨_,c,vs,by simp [describe,key,tag,modes],run,lay⟩

theorem packLayout {a x y l n L R ts} (tab : Tabled D)
    (j : Has D.sig [] (.pack a x y)) (sigma : Join a (.sigma l n L R))
    (ev : ArgsResult D [x,y] b r ts [l,n]) :
    ∃ ps c vs, describe (Generate.ready tab) .nil (.pack a x y) j = .data ps ∧
      EvalArgs (shareAt D.sig c.ty) b.objs r ts c.objs (burn ts.reads r) vs ∧
      Layout D.sig c ps (paintValues [l,n] vs) := by
  obtain ⟨_,_,_,_,_,u,v⟩ := (packNeeds j).2
  have h : ∀ z ∈ [x,y], Has D.sig [] z := by
    intro z mem
    simp at mem
    rcases mem with rfl | rfl
    · exact ⟨_,u⟩
    · exact ⟨_,v⟩
  obtain ⟨c,vs,run,_,lay⟩ := arguments tab h ev
  have eq := (Generate.pairModes (Generate.ready tab) .nil a (packNeeds j).1).property sigma
  exact ⟨_,c,vs,by simp [describe,← eq],run,lay⟩

#print axioms introLayout
#print axioms packLayout
end Arena.Ports
