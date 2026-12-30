import Projection

/-! Construct the existing erased Tree from checked expressions.
Only the term, context and signature survive Lean proof erasure.
The public entry points are derive (after checking) and generate (checked here).
-/
namespace Generate
open UK2 UK3 Yuta.Memory Param
open YutaUsage (Mode)

variable {s : Sig} {g : Ctx}

-- The result is ordinary data. Its specification is proof-only. Contexts
-- may differ by conversion, in particular under dependent split.
abbrev Output (s : Sig) (g : Ctx) (t : Expr) :=
  { r : Tree // ∀ {h z}, Aligned h g → TreeAt (flat s) h t z → z = r }

def args (ms : List Mode) (xs : List Expr)
    (go : ∀ x ∈ xs, Output s g x) :
    { rs : Trees // ∀ {h zs}, Aligned h g → ArgsOf (flat s) h ms xs zs → zs = rs } :=
  match ms, xs with
  | [], _ => ⟨.nil,by intro h z a e; cases e; rfl⟩
  | _::_, [] => ⟨.nil,by intro h z a e; cases e⟩
  | m::ms, x::xs =>
    let rest := args ms xs (fun y i => go y (.tail _ i))
    if live : m.live then
      let head := go x (.head _)
      ⟨.cons head.val rest.val,by
        intro h z a e
        cases e with
        | skip off => simp [live] at off
        | keep _ p q => rw [head.property a p,rest.property a q]⟩
    else
      ⟨rest.val,by
        intro h z a e
        cases e with
        | skip _ q => exact rest.property a q
        | keep on => contradiction⟩

def modes (k : String) (r : Row) := (r.fields.map (Field.binding k)).map Binder.mode

def arms (k : String) (cs : Cases) (go : ∀ z ∈ cs, Output s g z.2.2) :
    { rs : Methods // ∀ {h zs}, Aligned h g → MethodsOf (flat s) h k cs zs → zs = rs } :=
  match cs with
  | [] => ⟨.nil,by intro h z a e; cases e; rfl⟩
  | ((row,_),bits,_)::cs =>
    let head := go _ (.head _)
    let rest := arms k cs (fun z i => go z (.tail _ i))
    ⟨.cons (modes k row) bits head.val rest.val,by
      intro h z a e
      cases e with
      | cons p q => rw [head.property a p,rest.property a q]; rfl⟩

def answer (ok : (flat s).Ready) (w : Formed s g) (t : Expr) : Answer s g t :=
  let q := Param.walk ok w t
  cast (congrArg (Answer s g) (q.eq.trans (flatAct s t))) q.ans

def binder (ok : (flat s).Ready) (w : Formed s g) (t : Expr) :
    { m : Mode // ∀ {a k b x y}, Types s g t a → Join a (.pi k b x y) → b = m } := by
  cases answer ok w t with
  | no bad => exact ⟨.index,fun j _ => (bad ⟨_,j⟩).elim⟩
  | yes a j u =>
    have sn := typeSN ok.sig w u
    have path := M1.Total.reaches sn
    refine ⟨match M1.Total.nf a sn with | .pi _ m .. => m | _ => .index,?_⟩
    intro ty k b x y jt v
    obtain ⟨_,left,right⟩ := (v.symm.trans (typeUnique jt j)).trans path.1.join
    obtain ⟨_,_,eq,_,_⟩ := left.pi
    rw [right.stable path.2,eq]

def pairModes (ok : (flat s).Ready) (w : Formed s g) (t : Expr) (u : TypeOf s g t) :
    { bc : Mode × Mode // ∀ {b c x y}, Join t (.sigma b c x y) → (b,c) = bc } := by
  have sn := typeSN ok.sig w u
  have path := M1.Total.reaches sn
  refine ⟨match M1.Total.nf t sn with | .sigma b c .. => (b,c) | _ => (.index,.index),?_⟩
  intro b c x y v
  obtain ⟨_,left,right⟩ := v.symm.trans path.1.join
  obtain ⟨_,_,eq,_,_⟩ := left.sigma
  rw [right.stable path.2,eq]

theorem lamInv {k m a t} (h : Has s g (.lam k m a t)) :
    TypeOf s g a ∧ Has s (⟨m,a⟩::g) t := needs h.choose_spec

theorem appInv {f x} (h : Has s g (.app f x)) : Has s g f ∧ Has s g x := by
  obtain ⟨_,_,_,_,p,q⟩ := needs h.choose_spec
  exact ⟨⟨_,p⟩,⟨_,q⟩⟩

theorem fieldsInv {k i xs f row} (h : Has s g (.intro k i xs))
    (key : s.find k = some f) (tag : f.shape.rows[i]? = some row) :
    ∀ x ∈ xs, Has s g x := by
  obtain ⟨_,_,e,r,a⟩ := declNeeds h
  cases e.symm.trans key
  cases r.symm.trans tag
  exact instHas a

theorem elimInv {k p m bs x f} (h : Has s g (.elim k p m bs x))
    (key : s.find k = some f) :
    Has s g x ∧ ∀ z ∈ f.shape.rows.zipIdx.zip (p.zip bs), Has s g z.2.2 := by
  obtain ⟨_,_,_,e,_,_,q,_,_,_,r⟩ := declNeeds h
  cases e.symm.trans key
  exact ⟨⟨_,q⟩,armsHave r⟩

theorem extend {a m} (w : Formed s g) (ty : TypeOf s g a) :
    Formed s (⟨m,a⟩::g) := .cons w ty.choose_spec

def build (ok : (flat s).Ready) : {g : Ctx} → Formed s g → (t : Expr) → Has s g t → Output s g t
  | _,_,.var i,_ => ⟨.var i,by intro h z a e; cases e; rfl⟩
  | _,_,.univ _,_ | _,_,.pi ..,_ | _,_,.sigma ..,_ | _,_,.fam ..,_ | _,_,.global _,_ =>
    ⟨.imm,by intro h z a e; cases e <;> rfl⟩
  | _,w,.lam k m a t,h =>
    let body := build ok (extend (m := m) w (lamInv h).1) t (lamInv h).2
    ⟨.fn k m a t body.val,by
      intro g z al e
      cases e with
      | lam b =>
        rw [flatAct] at b
        rw [body.property (al.push (.refl _)) b]⟩
  | _,w,.app f x,h =>
    let m := binder ok w f
    let fn := build ok w f (appInv h).1
    let xs := args [m.val] [x] (fun y i => build ok w y (by
      simp only [List.mem_singleton] at i; exact i.symm ▸ (appInv h).2))
    ⟨.call fn.val xs.val,by
      intro g z al e
      cases e with
      | app j v a b =>
        rw [flatAct] at j
        rw [m.property (al.move ok.sig.tidy j) v] at b
        rw [fn.property al a,xs.property al b]⟩
  | _,w,.pack a x y,h =>
    let bc := pairModes ok w a (packNeeds h).1
    let xs := args [bc.val.1,bc.val.2] [x,y] (fun z i => build ok w z (by
      obtain ⟨_,_,_,_,_,u,v⟩ := (packNeeds h).2
      simp at i; rcases i with rfl|rfl; exact ⟨_,u⟩; exact ⟨_,v⟩))
    ⟨.pair bc.val.1 bc.val.2 xs.val,by
      intro g z al e
      cases e with
      | pack j a =>
        rw [flatAct] at j
        have eq := (bc.property j).symm
        have l := congrArg Prod.fst eq
        have r := congrArg Prod.snd eq
        dsimp only at l r
        rw [← l,← r] at a ⊢
        rw [xs.property al a]⟩
  | _,w,.split x m t,h =>
    match opens ok.sig w (answer ok w x) with
    | .no bad => (bad (splitPair h)).elim
    | .yes b c _ _ j ty _ =>
      let x' := build ok w x ⟨_,j⟩
      let t' := build ok (pairScope w ty) t ⟨_,(splitNeeds ok.sig j h).2⟩
      ⟨.split b c x'.val t'.val,by
        intro g z al e
        cases e with
        | split j' v p q =>
          rw [flatAct] at j'
          obtain ⟨rfl,rfl,l,r⟩ := (v.symm.trans (typeUnique (al.move ok.sig.tidy j') j)).sigma
          rw [x'.property al p,t'.property ((al.push l).push r) q]⟩
  | _,w,.intro k i xs,h =>
    match key : s.find k with
    | none => False.elim (by obtain ⟨_,_,e,_⟩ := declNeeds h; rw [key] at e; contradiction)
    | some f =>
      match tag : f.shape.rows[i]? with
      | none => False.elim (by
          obtain ⟨_,_,e,r,_⟩ := declNeeds h
          cases e.symm.trans key; rw [tag] at r; contradiction)
      | some row =>
        let ms := modes k row
        let rs := args ms xs (fun x i => build ok w x (fieldsInv h key tag x i))
        ⟨.node k i ms rs.val,by
          intro g z al e
          cases e with
          | intro eq t a =>
            cases eq.symm.trans key
            cases t.symm.trans tag
            rw [rs.property al a]; rfl⟩
  | _,w,.elim k p m bs x,h =>
    match key : s.find k with
    | none => False.elim (by obtain ⟨_,_,_,e,_⟩ := declNeeds h; rw [key] at e; contradiction)
    | some f =>
      let sub := elimInv h key
      let arg := build ok w x sub.1
      let branches := arms k (f.shape.rows.zipIdx.zip (p.zip bs))
        (fun z i => build ok w z.2.2 (sub.2 z i))
      ⟨.dispatch k arg.val branches.val,by
        intro g z al e
        cases e with
        | elim eq _ _ q r =>
          cases eq.symm.trans key
          rw [arg.property al q,branches.property al r]⟩
termination_by _ _ t => sizeOf t
decreasing_by
  all_goals first
    | (decreasing_tactic; done)
    | (simp_all; omega)
    | (have := List.sizeOf_lt_of_mem i; simp_wf; omega)
    | (simp at i; rcases i with rfl|rfl <;> decreasing_tactic)
    | skip
  have e : z.2.2 ∈ bs := (List.of_mem_zip (List.of_mem_zip i).2).2
  exact Nat.lt_trans (List.sizeOf_lt_of_mem e) (by simp_wf; omega)

-- The graph of a function on source derivations. No new inductive rules.
def Derives (ok : (flat s).Ready) (w : Formed s g) (t : Expr) (h : Has s g t)
    (u : Uses) (r : Tree) := Spends (flat s) g t u ∧ r = (build ok w t h).val

theorem source_iff {t u} (ok : (flat s).Ready) (w : Formed s g) (h : Has s g t) :
    Spends (flat s) g t u ↔ ∃ r, Derives ok w t h u r ∧ ∀ z, Derives ok w t h u z → z = r := by
  exact ⟨fun sp => ⟨_,⟨sp,rfl⟩,fun _ e => e.2⟩,fun ⟨_,e,_⟩ => e.1⟩

theorem paid_iff {t u r} (closed : (flat s).slots = []) (ok : (flat s).Ready)
    (w : Formed s g) (h : Has s g t) (sp : Spends (flat s) g t u) :
    Paid (flat s) g t r u ↔ Derives ok w t h u r := by
  constructor
  · intro p
    exact ⟨sp,(build ok w t h).property (fun _ _ k => ⟨_,k,.refl _⟩) p.tree⟩
  · rintro ⟨_,rfl⟩
    obtain ⟨r,p⟩ := erasePaid closed sp
    exact (build ok w t h).property (fun _ _ k => ⟨_,k,.refl _⟩) p.tree ▸ p

def unify (ok : (flat s).Ready) (w : Formed s g) (t : Expr) (typed : Has s g t)
    (sp : ∃ u, Spends (flat s) g t u) (closed : (flat s).slots = []) :
    {r : Tree // ∃ u, Spends (flat s) g t u ∧ Paid (flat s) g t r u} :=
  ⟨(build ok w t typed).val,by
    obtain ⟨u,p⟩ := sp
    exact ⟨u,p,(paid_iff closed ok w typed p).mpr ⟨p,rfl⟩⟩⟩

open OneContext (Fams Tabled Whole scope)

theorem ready {D : Fams} (tab : Tabled D) : (flat D.sig).Ready :=
  ⟨tab.table.2.ready,fun _ _ h => by simp [flat,Column.slot?,tab.table.2.closed] at h,
    fun _ _ => by simp [flat,Sig.hole?,tab.table.2.closed]⟩

abbrev Entry (d : Surface.Kernel) (t : Expr) :=
  (scope d.module.items).at_ (d.entry t)

-- The old entry point is the reflexive case. Subject reduction supplies
-- the usage derivation at any other cut, with no second acceptance check.
theorem atCut {d : Surface.Kernel} {t ty e} (ok : d.accepts t ty = true)
    (whole : Whole d.module.items) (path : Star (Entry d t) e) :
    Checked d.fams e ∧ ∃ u, Param.Spends (Param.flat d.fams.sig) [] e u := by
  unfold Surface.Kernel.accepts at ok
  have checked := (Bool.and_eq_true _ _ |>.mp ok).2
  split at checked
  · rename_i accepted _
    obtain ⟨_,yes⟩ := accepted.2.2
    rw [d.module.eq] at yes
    obtain ⟨typed,sh,u,spent,_⟩ := d.module.built.safe d.log.tabled.table.2 yes path
    rw [OneContext.wholeCtx whole] at typed sh spent
    exact ⟨⟨⟨_,typed⟩,sh⟩,u,spent⟩
  · contradiction

theorem facts (d : Surface.Kernel) {t ty} (ok : d.accepts t ty = true)
    (whole : Whole d.module.items) :
    Has d.fams.sig [] (Entry d t) ∧ ∃ u, Spends (flat d.fams.sig) [] (Entry d t) u := by
  obtain ⟨ck,sp⟩ := atCut ok whole .refl
  exact ⟨ck.has,sp⟩

def deriveAt {d : Surface.Kernel} {t ty : Expr} (ok : d.accepts t ty = true)
    (whole : Whole d.module.items) (e : Expr) (path : Star (Entry d t) e) :
    {r : Tree // ∃ u, Spends (flat d.fams.sig) [] e u ∧ Paid (flat d.fams.sig) [] e r u} :=
  let facts := atCut ok whole path
  unify (ready d.log.tabled) .nil _ facts.1.has facts.2
    (by simp [flat,d.log.tabled.table.2.closed])

def derive (d : Surface.Kernel) (t ty : Expr) (ok : d.accepts t ty = true)
    (whole : Whole d.module.items) :
    {r : Tree // ∃ u, Spends (flat d.fams.sig) [] (Entry d t) u ∧
      Paid (flat d.fams.sig) [] (Entry d t) r u} := by
  exact deriveAt ok whole _ .refl

def generate (d : Surface.Kernel) (t ty : Expr) : Option Tree :=
  if h : d.module.items.all (·.body.isSome) then
    if ok : d.accepts t ty then some (derive d t ty ok (List.all_eq_true.mp h)).val else none
  else none

theorem generates {d t ty r} : generate d t ty = some r ↔
    Whole d.module.items ∧ d.accepts t ty = true ∧
      ∃ u, Spends (flat d.fams.sig) [] (Entry d t) u ∧
      Paid (flat d.fams.sig) [] (Entry d t) r u := by
  unfold generate
  split
  · rename_i all
    have whole : Whole d.module.items := List.all_eq_true.mp all
    split
    · rename_i ok
      let out := derive d t ty ok whole
      constructor
      · intro e
        cases e
        exact ⟨whole,ok,out.property⟩
      · rintro ⟨_,_,u,sp,paid⟩
        obtain ⟨v,_,p⟩ := out.property
        let b := build (ready d.log.tabled) .nil _ (facts d ok whole).1
        have uniq : ∀ {z}, TreeOf d.fams.sig (Entry d t) z → z = b.val :=
          fun z => b.property (fun _ _ k => ⟨_,k,.refl _⟩) z
        exact congrArg some ((uniq p.tree).trans (uniq paid.tree).symm)
    · simp_all
  · rename_i bad
    exact ⟨nofun,fun h => (bad (List.all_eq_true.mpr h.1)).elim⟩

theorem accepted (d : Surface.Kernel) (t ty : Expr) :
    (generate d t ty).isSome = true ↔ Whole d.module.items ∧ d.accepts t ty = true := by
  unfold generate Whole
  rw [← List.all_eq_true]
  split
  · rename_i h
    rw [and_iff_right h]
    split <;> simp_all
  · rename_i bad; exact ⟨nofun,fun h => (bad h.1).elim⟩

theorem tree_iff {t u r} (closed : (flat s).slots = []) (ok : (flat s).Ready)
    (w : Formed s g) (h : Has s g t) (sp : Spends (flat s) g t u) :
    TreeAt (flat s) g t r ↔ Derives ok w t h u r := by
  refine ⟨fun e => ⟨sp,?_⟩,fun e => ((paid_iff closed ok w h sp).mpr e).tree⟩
  exact (build ok w t h).property (fun _ _ k => ⟨_,k,.refl _⟩) e

theorem erase_iff {t u f} (closed : (flat s).slots = []) (ok : (flat s).Ready)
    (w : Formed s g) (h : Has s g t) (sp : Spends (flat s) g t u) :
    Erase (flat s) g t f ↔ ∃ r, Derives ok w t h u r ∧ r.lower = f := by
  simp only [Common.factor,tree_iff closed ok w h sp]

theorem safe {d t ty r} (gen : generate d t ty = some r) :
    Guarantees d.fams.sig (Entry d t) r.lower.program ∧
    (∀ p, Compiles d.fams.sig (Entry d t) p ↔ p = r.lower.program) := by
  obtain ⟨whole,ok,_,_,paid⟩ := generates.mp gen
  have comp : Compiles d.fams.sig (Entry d t) r.lower.program :=
    ⟨_,paid.tree.lower,rfl⟩
  exact ⟨(d.memory ok whole).2 _ comp,fun _ =>
    ⟨fun p => compiled_unique d.log.tabled.table.2.ready.tidy p comp,by rintro rfl; exact comp⟩⟩

-- The weight of an erased binder can be nonzero on the logical axis.
-- PaidArgs.skip does not certify the hidden argument's source bill.
theorem skipped (d : Column) (g : Ctx) :
    let m := Mode.pass .erased
    let u := plus (times m.weight (delta 0)) zero
    PaidArgs d g [m] [.univ 0] .nil u ∧ ¬ Actuals d g [m] [.univ 0] u := by
  dsimp only
  refine ⟨.skip rfl .nil,fun bad => ?_⟩
  generalize e : plus _ _ = bill at bad
  cases bad with
  | cons use rest =>
    cases use rfl
    cases rest
    have h := congrFun e 0
    have bad : (1 : YutaUsage.Q) = 0 := congrArg (fun x => x.get 0) h
    cases bad

-- Expose both results of the same checked entry, with the same normal form.
theorem agreement {d t ty r} (gen : generate d t ty = some r) :
    ∃ nf n h v w, (∃ k, ∀ m ≥ k, computeAt m (Entry d t) = .ok nf) ∧
      Yuta.Memory.run n (init r.lower.program) = .done h v ∧
      Represents d.fams.sig r.lower.program h v w ∧ Star w nf ∧
      Projection.Displays d.fams d.module.items (d.entry t) h v := by
  obtain ⟨whole,ok,_⟩ := generates.mp gen
  obtain ⟨nf,_,_,all⟩ := Projection.fromChecker d ok whole
  obtain ⟨_,comp,n,h,v,w,done,rep,path,shown⟩ :=
    (all (Entry d t) .refl).2 _ (((safe gen).2 _).mpr rfl)
  exact ⟨nf,n,h,v,w,comp,done,rep,path,shown⟩

#print axioms source_iff
#print axioms paid_iff
#print axioms generates
#print axioms agreement
#print axioms accepted
#print axioms erase_iff
#print axioms safe
#print axioms skipped

end Generate
