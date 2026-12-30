import Direct
import Unique

/-! Runtime use as a linear transfer of rights. All accounting is in proofs. -/
namespace Arena.Conserve
open UK2 UK3 OneContext Yuta.Memory Yuta.Memory.Model Arena.Flow
open scoped Classical
variable {s : Param.Sig} {g : Ctx} {b : Book} {σ : Sub} {r : Rho}
  {u v : Uses} {l m : Yuta.Memory.ReadsAt} {f : Nat → List Nat}
  {a : History} {t : Expr} {tree : Tree} {D : Fams}

-- Only one linear runtime use moves a right. No inspection of Tree or Op.
noncomputable def due (f : Nat → List Nat) (u : Uses) : Rho → List Nat
  | [] => []
  | x::xs =>
    (match x with
     | some y => if y.mode = linear ∧ (u 0).get 1 = 1 then part f y.val else []
     | none => []) ++ due f (tail u) xs

noncomputable def rights (f : Nat → List Nat) (r : Rho) := held f (r.filterMap id)

def Ready (f : Nat → List Nat) (r : Rho) (u : Uses) (l : Yuta.Memory.ReadsAt) :=
  ∀ i, l i = true → ∃ x, r[i]? = some (some x) ∧
    ((x.mode = linear ∧ (u i).get 1 = 1) ∨ (x.mode = reuse ∧ part f x.val = []))

theorem ready (q : Stock s b g σ r u l) (empty : ∀ i, shareAt s b.ty i → f i = []) :
    Ready f r u l := by
  intro i hit
  obtain ⟨x,_,lookup,_,_,live,_,permit,one⟩ := q.read i hit
  refine ⟨x,lookup,?_⟩
  rcases show x.mode = linear ∨ x.mode = reuse from by
    cases h : x.mode with
    | pass p => cases p <;> simp [h,YutaUsage.Mode.live] at live <;> first | exact .inl rfl | exact .inr rfl
    | _ => simp [h,YutaUsage.Mode.live] at live
    with lin | sh
  · exact .inl ⟨lin,one lin⟩
  · rw [sh] at permit
    refine .inr ⟨sh,?_⟩
    cases h : x.val with
    | ptr i => exact empty i (permit rfl i h)
    | _ => rfl

@[simp] theorem rightsNone {xs} : rights f (none::xs) = rights f xs := rfl
@[simp] theorem rightsSome {x xs} : rights f (some x::xs) = part f x.val ++ rights f xs := rfl

-- Proof-side normal form for the remaining slots. The read set itself is
-- not determined when a budget is saturated, but a move requires exactly one.
noncomputable def residual (u : Uses) (r : Rho) : Rho :=
  burn (fun i => decide ((u i).get 1 = 1)) r

-- This identity needs no heap, typing, or interpretation of a shared slot.
theorem budget (f : Nat → List Nat) (u : Uses) (r : Rho) :
    (due f u r ++ rights f (residual u r)).Perm (rights f r) := by
  induction r generalizing u with
  | nil => exact .refl _
  | cons x xs ih =>
    have rest := ih (tail u)
    have step : residual u (x::xs) =
        (if decide ((u 0).get 1 = 1) then x.map retire else x) :: residual (tail u) xs := rfl
    rw [step]
    cases x with
    | none => simpa [due] using rest
    | some y =>
      have keep : (due f (tail u) xs ++ (part f y.val ++ rights f (residual (tail u) xs))).Perm
          (part f y.val ++ rights f xs) := by
        rw [← List.append_assoc]
        exact List.perm_append_comm.append_right _ |>.trans
          (by rw [List.append_assoc]; exact rest.append_left _)
      by_cases lin : y.mode = linear
      · by_cases one : (u 0).get 1 = 1
        · have gone : part f (tomb y.val) = [] := by cases y.val <;> rfl
          simpa [due,lin,one,retire,gone,List.append_assoc] using rest.append_left (part f y.val)
        · simpa [due,one] using keep
      · simpa [due,lin,retire] using keep

theorem Ready.burn_eq (ok : Ready f r u l) (mask : Mask u l) :
    burn l r = residual u r := by
  apply List.ext_getElem?
  intro i
  rw [residual,burn_at,burn_at]
  by_cases one : (u i).get 1 = 1
  · simp [one,(mask i).2 one]
  cases hit : l i with
  | false => simp [one]
  | true =>
    obtain ⟨x,get,choice⟩ := ok i hit
    have sh := (choice.resolve_left (fun lin => one lin.2)).1
    simp [one,get,retire,sh,reuse,linear]

theorem burn_eq (mask : Mask u l) (st : Stock s b g σ r u l) :
    burn l r = residual u r :=
  (ready (f := fun _ => []) st (fun _ _ => rfl)).burn_eq mask

theorem selectedDue (mask : Mask u l) (ok : Ready f r u l) :
    rights f (selectEnv l r) = due f u r := by
  induction r generalizing u l with
  | nil => rfl
  | cons x xs ih =>
    have eq := ih (u := tail u) (l := fun i => l (i+1))
      (fun i => mask (i+1)) (fun i => ok (i+1))
    cases hit : l 0 with
    | false =>
      have ne := mt (mask 0).2 (by simp [hit])
      cases x <;> simp [selectEnv,due,hit,eq,ne]
    | true =>
      obtain ⟨y,get,h⟩ := ok 0 hit
      simp at get
      subst x
      rcases h with ⟨lin,one⟩ | ⟨sh,zero⟩
      · simp [selectEnv,due,hit,eq,lin,one]
      · simp [selectEnv,due,hit,eq,sh,zero,linear,reuse]

theorem transfer (mask : Mask u l) (ok : Ready f r u l) :
    rights f (selectEnv l r) = due f u r ∧
    (due f u r ++ rights f (burn l r)).Perm (rights f r) :=
  ⟨selectedDue mask ok,by rw [ok.burn_eq mask]; exact budget f u r⟩

-- One application of Stock.read supplies the side conditions for every
-- use of the transfer law, including reuse slots that survive burn.
theorem ofStock (mask : Mask u l) (st : Stock s b g σ r u l)
    (empty : ∀ i, shareAt s b.ty i → f i = []) :
    rights f (selectEnv l r) = due f u r ∧
    (due f u r ++ rights f (burn l r)).Perm (rights f r) :=
  transfer mask (ready st empty)

-- One proof for any ticket interpretation, independent of the heap layout.
theorem fromSpends (tab : Tabled D) (ctx : Param.Formed D.sig g) (j : Param.Has D.sig g t)
    (sp : Param.Spends (Param.flat D.sig) g t u)
    (stock : Stock D.sig b g σ r u (Generate.build (Generate.ready tab) ctx t j).val.reads)
    (empty : ∀ i, shareAt D.sig b.ty i → f i = []) :
    let tr := (Generate.build (Generate.ready tab) ctx t j).val
    rights f (selectEnv tr.reads r) = due f u r ∧
      (due f u r ++ rights f (burn tr.reads r)).Perm (rights f r) := by
  have paid := (Generate.paid_iff (by simp [Param.flat,tab.table.2.closed])
    (Generate.ready tab) ctx j sp (r := (Generate.build (Generate.ready tab) ctx t j).val)).mpr ⟨sp,rfl⟩
  exact ofStock paid.tracks stock empty

theorem residual_plus (left : Mask u l) (right : Mask v m)
    (q : Stock s b g σ r (plus u v) (fun i => l i || m i)) :
    residual (plus u v) r = residual v (residual u r) := by
  rw [← burn_eq (fun i => (left i).add (right i)) q,burn_or,
      ← burn_eq left (q.first left),burn_eq right (q.second left right)]

-- Cancellation of the common residual works for any valuation of slots.
-- Only identifying the selected slots with private rights needs shareAt.
theorem plusDue (left : Mask u l) (right : Mask v m)
    (q : Stock s b g σ r (plus u v) (fun i => l i || m i)) :
    (due f (plus u v) r).Perm (due f u r ++ due f v (burn l r)) := by
  rw [burn_eq left (q.first left)]
  have total := budget f (plus u v) r
  rw [residual_plus left right q] at total
  apply (List.perm_append_right_iff (rights f (residual v (residual u r)))).mp
  rw [List.append_assoc]
  exact total.trans (((budget f v (residual u r)).append_left _).trans (budget f u r)).symm

theorem unaffected (mask : Mask u m)
    (overlap : ∀ i, l i = true → m i = true →
      ∃ x, r[i]? = some (some x) ∧ x.mode = reuse) :
    due f u (burn l r) = due f u r := by
  induction r generalizing u l m with
  | nil => rfl
  | cons x xs ih =>
    have eq := ih (u := tail u) (l := fun i => l (i+1)) (m := fun i => m (i+1))
      (fun i => mask (i+1)) (fun i => overlap (i+1))
    cases h : l 0 with
    | false => simp [burn,h,due,eq]
    | true =>
      by_cases one : (u 0).get 1 = 1
      · obtain ⟨y,get,mode⟩ := overlap 0 h ((mask 0).2 one)
        simp at get
        subst x
        simp [burn,h,due,eq,Yuta.Memory.retire,mode,linear,reuse]
      · cases x <;> simp [burn,h,due,eq,one]

-- A common read cannot be linear: its runtime weight would be saturated.
-- Thus each side can take its private rights from the original environment.
theorem siblings (left : Mask u l) (right : Mask v m)
    (q : Stock s b g σ r (plus u v) (fun i => l i || m i)) :
    (∀ i, l i = true → m i = true → ∃ x, r[i]? = some (some x) ∧ x.mode = reuse) ∧
    ∀ f, (due f (plus u v) r).Perm (due f u r ++ due f v r) := by
  have both : ∀ i, l i = true → m i = true →
      ∃ x, r[i]? = some (some x) ∧ x.mode = reuse := by
    intro i a b
    obtain ⟨x,get,h⟩ := ready (f := fun _ => []) q (fun _ _ => rfl) i (by simp [a])
    refine ⟨x,get,(h.resolve_left ?_).1⟩
    intro lin
    have ne₁ := mt (left i).1 (by simp [a])
    have ne₂ := mt (right i).1 (by simp [b])
    have add : ∀ a b : YutaUsage.Q, a ≠ 0 → b ≠ 0 → a + b ≠ 1 := by
      intro a b; cases a <;> cases b <;> decide
    exact add _ _ ne₁ ne₂ lin.2
  exact ⟨both,fun f => by rw [← unaffected (f := f) right both]; exact plusDue left right q⟩

theorem residual_reuse (u : Uses) (r : Rho) : residual (times reuse.weight u) r = r := by
  apply List.ext_getElem?
  intro i
  have ne : (times reuse.weight u i).get 1 ≠ 1 := by
    change YutaUsage.Q.many * (u i).get 1 ≠ 1
    cases (u i).get 1 <;> decide
  simp [residual,burn_at,ne]

-- Scaling by reuse cannot take even one private ticket from the environment.
theorem reuseDue (f : Nat → List Nat) (u : Uses) (r : Rho) :
    due f (times reuse.weight u) r = [] := by
  have eq := (budget f (times reuse.weight u) r).length_eq
  simpa [residual_reuse] using eq

-- Reads are repeatable: the original environment is literally unchanged.
def Borrow (f : Nat → List Nat) (r : Rho) (l : Yuta.Memory.ReadsAt) :=
  burn l r = r ∧ rights f (selectEnv l r) = []

theorem borrow (stock : Stock s b g σ r u l)
    (empty : ∀ i, shareAt s b.ty i → f i = [])
    (no : ∀ i x, g[i]? = some x → x.mode = linear → (u i).get 1 ≠ 1) :
    Borrow f r l := by
  have safe : ∀ i, l i = true → ∃ x, r[i]? = some (some x) ∧
      x.mode = reuse ∧ part f x.val = [] := by
    intro i hit
    obtain ⟨x,y,get,bind,mode,_⟩ := stock.read i hit
    obtain ⟨z,eq,h⟩ := ready stock empty i hit
    cases get.symm.trans eq
    exact ⟨_,get,h.resolve_left (fun p => no i y bind (mode.symm.trans p.1) p.2)⟩
  constructor
  · apply List.ext_getElem?
    intro i
    rw [burn_at]
    split
    · rename_i hit
      obtain ⟨x,get,sh,_⟩ := safe i hit
      simp [get,retire,sh,reuse,linear]
    · rfl
  · apply List.flatMap_eq_nil_iff.mpr
    intro v mem
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp mem
    obtain ⟨z,hz,e⟩ := List.mem_filterMap.mp hx
    change z = some x at e
    subst z
    obtain ⟨i,atI⟩ := List.mem_iff_getElem?.mp hz
    obtain ⟨hit,get⟩ := selected atI
    obtain ⟨_,eq,_,done⟩ := safe i hit
    cases get.symm.trans eq
    exact done

theorem reuseArgument (stock : Stock s b g σ r (times reuse.weight u) l)
    (empty : ∀ i, shareAt s b.ty i → f i = []) : Borrow f r l := by
  apply borrow stock empty
  intro i _ _ _
  change YutaUsage.Q.many * (u i).get 1 ≠ 1
  cases (u i).get 1 <;> decide

theorem manyCapture {d : Param.Column} (stock : Stock s b g σ r u l)
    (cap : Capture (Param.resources d g) u)
    (empty : ∀ i, shareAt s b.ty i → f i = []) : Borrow f r l := by
  apply borrow stock empty
  intro i y hit lin one
  have get : (Param.resources d g)[i]? = some y := by
    rw [Param.resources,List.getElem?_append_left (List.getElem?_eq_some_iff.mp hit).choose,hit]
  rcases cap i _ get with many | zero
  · rw [lin] at many; contradiction
  · have ord := (u i).ordered 0 1 (by decide)
    rw [one,zero] at ord
    contradiction


-- The region has the sole authority over shared allocations. The list is
-- logical allocation history, including cells already physically recycled.
noncomputable def region (share : Nat → Prop) (n : Nat) :=
  (List.range n).filter fun i => !decide (¬share i)

variable {share : Nat → Prop} {c : Config} {past : List Nat}

def AllOnce (share : Nat → Prop) (f : Nat → List Nat) (c : Config) (past : List Nat) :=
  (past ++ held f c.stack ++ region share c.history.length).Perm (List.range c.history.length)

theorem allIff : AllOnce share f c past ↔ Balance share f c past := by
  have split : (issued share c.history.length ++ region share c.history.length).Perm
      (List.range c.history.length) := List.filter_append_perm _ _
  constructor
  · exact fun h => (List.perm_append_right_iff _).mp (List.Perm.trans h split.symm)
  · exact fun h => (List.Perm.append_right _ h).trans split

theorem once (h : AllOnce share f c past) :
    (past ++ held f c.stack ++ region share c.history.length).Nodup :=
  List.Perm.nodup (List.Perm.symm h) List.nodup_range

-- Even the result of copying a reuse pointer into a LINEAR operand
-- carries no second right. There is one logical owner in the region.
theorem alias {i : Nat} (law : Law share a f) (slots : SlotsOK share c.stack)
    (valid : Valid c) (mem : (⟨reuse,.ptr i⟩ : Slot) ∈ c.stack) :
    f i = [] ∧ i ∈ region share c.history.length ∧
    held f (⟨linear,.ptr i⟩::c.stack) = held f c.stack := by
  have sh := slots _ mem rfl i rfl
  have lt := valid.2 i (List.mem_map.mpr ⟨_,mem,rfl⟩)
  exact ⟨law.shared _ sh,by simp [region,sh,lt],by simp [part,law.shared _ sh]⟩

def Conserved (p : Program) (a : History) (share : Nat → Prop) (f : Nat → List Nat) :=
  Law share a f ∧ ∀ c, Trace p.blocks (start p) c →
    (∃ past, AllOnce share f c past) ∧
    (∀ i, (⟨reuse,.ptr i⟩ : Slot) ∈ c.stack →
      f i = [] ∧ i ∈ region share c.history.length ∧
      held f (⟨linear,.ptr i⟩::c.stack) = held f c.stack)

theorem path {p w v} (rec : Records share p w a)
    (run : Path share p.blocks (start p) ⟨a,[⟨linear,v⟩],[]⟩) :
    ∃ f, Conserved p a share f := by
  have ok : Valid (start p) := by simp [Valid,start,Ordered,Below,vals]
  obtain ⟨lawF,law⟩ := Flow.derive (invariant run.trace ok).1 rec
  refine ⟨lawF,law,?_⟩
  intro c tr
  obtain ⟨_,valid,slots,past,h⟩ := Uniqueness.suffix run rfl law ok (by simp [start,SlotsOK])
    (past := []) (by simp [Balance,issued,held,vals,start]) tr
  exact ⟨⟨past,allIff.mpr h⟩,fun _ mem => alias law slots valid mem⟩

-- Use exactly the Paid tree of the source usage judgment. No history,
-- owner list or mask is built by the evaluator.
theorem checked {d t ty tree} (gen : Prepared d t ty tree) :
    let p := tree.lower.program
    ∃ a v y b f, SoundBook d.fams.sig b ∧ Points b v y ∧
      Eval (shareAt d.fams.sig b.ty) [] [] tree b.objs [] v ∧
      Path (shareAt d.fams.sig b.ty) p.blocks (start p) ⟨a,[⟨linear,v⟩],[]⟩ ∧
      Conserved p a (shareAt d.fams.sig b.ty) f := by
  obtain ⟨a,v,y,_,_,_,_,_,_,_,_,_,b,book,points,ev,rec,run⟩ := Arena.detailed gen
  obtain ⟨f,h⟩ := path rec run
  exact ⟨a,v,y,b,f,book,points,ev,run,h⟩


-- An open term with a closing substitution. The same Spends gives the
-- executable tree, the exact debit and the actual post-evaluation Rho.
theorem evaluateOpen (tab : Tabled D) (ctx : Param.Formed D.sig g) (j : Param.Has D.sig g t)
    (sp : Param.Spends (Param.flat D.sig) g t u)
    (stock : Stock D.sig b g σ r u (Generate.build (Generate.ready tab) ctx t j).val.reads)
    (maps : Param.Maps D.sig σ g []) (book : SoundBook D.sig b)
    (ck : Checked D (UK3.run σ t)) :
    let tr := (Generate.build (Generate.ready tab) ctx t j).val
    ∃ b' v w, Ext b b' ∧ SoundBook D.sig b' ∧ Star (UK3.run σ t) w ∧ Points b' v w ∧
      Eval (shareAt D.sig b'.ty) b.objs r tr b'.objs (burn tr.reads r) v ∧
      ∀ f, (∀ i, shareAt D.sig b'.ty i → f i = []) →
        rights f (selectEnv tr.reads r) = due f u r ∧
        (due f u r ++ rights f (burn tr.reads r)).Perm (rights f r) := by
  have paid := (Generate.paid_iff (by simp [Param.flat,tab.table.2.closed])
    (Generate.ready tab) ctx j sp (r := (Generate.build (Generate.ready tab) ctx t j).val)).mpr ⟨sp,rfl⟩
  obtain ⟨_,typed⟩ := ck.has
  have task := (fullEval tab (tab.table.2.ready.strong .nil typed)).1
  obtain ⟨b',v,w,ext,sound,red,pt,future⟩ := task rfl paid maps stock book ck
  exact ⟨b',v,w,ext,sound,red,pt,future _ _ (.refl _),
    fun _ empty => fromSpends tab ctx j sp (stock.ext ext) empty⟩

open Arena.Pop
-- In the actual sparse machine a reusable load changes only the operand
-- stack and instruction pointer. Even the region return does nothing here.
theorem copyStep (s : Param.Sig) (bs : Blocks) (store : Store)
    (xs : List Slot) (i : Nat) (v : Value) (ops : List Op)
    (hit : xs[i]? = some ⟨reuse,v⟩) :
    advanceWith (Live.retire s) bs ⟨store,xs,.load i::ops⟩ =
      some ⟨store,⟨linear,v⟩::xs,ops⟩ := by
  cases xs with
  | nil => simp at hit
  | cons x xs => simp [Pop.advanceWith,dispatch,hit,Live.retire,reclaim]

open Research.Ownership AutoRegion.Authority.Ledger

-- Lifetime belongs to the returned store. Any readable alias names the
-- same physical generation. Once the result is surrendered, none remain.
def Scoped (store : Store) (v : Value) :=
  ∃ a h tickets, Live.Sound ⟨a,[⟨linear,v⟩],[]⟩ store ∧
    Owner.Tracks store h tickets ∧
    (∀ i, Flow.ReadsAt a [⟨linear,v⟩] i → tickets i = some (h i).gen) ∧
    ∀ dec : DecidablePred (Has store),
      Research.Ownership.Valid (@AutoRegion.Authority.Ledger.retire h (Has store) dec) noneHeld noneHeld

theorem scopedOf {store v sig p t} (owned : OwnedStore store)
    (rep : Live.ResultOf sig p store v t) : Scoped store v := by
  obtain ⟨h,l,own⟩ := owned
  obtain ⟨a,cov,_⟩ := rep
  refine ⟨a,h,l,cov,own,?_,Owner.close own⟩
  intro i read
  obtain ⟨x,get,_⟩ := (Live.exactGuard cov).lookup i read
  obtain ⟨k,eq⟩ := (own.2 i).mp ⟨x,get⟩
  rw [Owner.same own] at eq ⊢
  unfold active at eq ⊢
  cases e : (h i).value <;> simp [e] at eq ⊢


theorem scopedResult {d t ty n passes store v}
    (hit : Live.execute d t ty n passes = some (store,v)) : Scoped store v := by
  obtain ⟨owned,_,_,_,_,rep,_⟩ := Live.success hit
  exact scopedOf owned rep

-- Exact cost of a newly bound variable. Linear transfers the incoming
-- rights even when they are empty (a linear operand may itself be a loan).
theorem binder {mode x} (bound : Bound s b mode t x) (fits : YutaUsage.Fits mode (u 0))
    (empty : ∀ i, shareAt s b.ty i → f i = []) :
    due f u (x::r) = held f x.toList ++ due f (tail u) r := by
  cases bound with
  | skip => rfl
  | @keep val on _ allow =>
    by_cases lin : mode = linear
    · subst mode
      have one : (u 0).get 1 = 1 := by rw [fits.exact rfl]; rfl
      simp [due,one,show held f [] = [] from rfl]
    · have sh : mode = Yuta.Memory.reuse := by
        cases mode with
        | pass p => cases p <;> first | contradiction | rfl
        | _ => contradiction
      have z : part f val = [] := by
        cases val with
        | ptr i => exact empty _ (allow sh i rfl)
        | _ => rfl
      simp [due,lin,z,show held f [] = [] from rfl]

-- A linear result of a reuse load is not authority to free the object:
-- the old slot alone still makes it readable after consuming the result.
theorem stillBorrowed {store : Store} {i : Nat} (ok : Live.Sound c store)
    (mem : (⟨reuse,.ptr i⟩ : Slot) ∈ c.stack) :
    ¬ Live.Sound c (Live.release store i) := fun bad =>
  (Live.releaseIff ok).mp bad (.root (List.mem_map.mpr ⟨_,mem,rfl⟩))

-- Direct emission followed by the existing sparse evaluator. The immediate
-- release policy here is Live.retire, not a scan of the tree or program.
def execute (d : Surface.Kernel) (t ty : Expr) (n : Nat) : Option (Store × Value) := do
  let p ← Direct.compile d t ty
  evaluateWith (Live.retire d.fams.sig) p n

theorem agreement (d : Surface.Kernel) (t ty : Expr) (n : Nat) :
    execute d t ty n = Live.execute d t ty n 0 := by
  unfold execute Live.execute Live.runUsing
  rw [Direct.compile_eq]
  unfold Generate.generate Residual.compile
  split
  · split <;> rfl
  · rfl

theorem direct {d t ty p} (hit : Direct.compile d t ty = some p) :
    ∃ u tree a v b f,
      Param.Spends (Param.flat d.fams.sig) [] (Generate.Entry d t) u ∧
      Paid (Param.flat d.fams.sig) [] (Generate.Entry d t) tree u ∧
      tree.lower.program = p ∧ SoundBook d.fams.sig b ∧
      Path (shareAt d.fams.sig b.ty) p.blocks (start p) ⟨a,[⟨linear,v⟩],[]⟩ ∧
      Conserved p a (shareAt d.fams.sig b.ty) f := by
  rw [Direct.compile_eq,Option.map_eq_some_iff] at hit
  obtain ⟨tree,gen,rfl⟩ := hit
  obtain ⟨_,_,u,sp,paid⟩ := Generate.generates.mp gen
  obtain ⟨a,v,_,b,f,book,_,_,run,h⟩ := checked (Arena.prepared gen)
  exact ⟨u,tree,a,v,b,f,sp,paid,rfl,book,run,h⟩

-- Any certified reduction cut can use this result, including direct emission.
theorem successFrom {d t ty r n store v} (gen : Prepared d t ty r)
    (hit : evaluateWith (Live.retire d.fams.sig) r.lower.program n = some (store,v)) :
    Scoped store v ∧ ∃ w nf, Live.ResultOf d.fams.sig r.lower.program store v w ∧
      Star (Generate.Entry d t) w ∧ Star w nf ∧
      (∃ k, ∀ m ≥ k, UK2.computeAt m (Generate.Entry d t) = .ok nf) := by
  obtain ⟨owned,w,nf,rep,rest⟩ := (Live.checked gen).result hit
  exact ⟨scopedOf owned rep,w,nf,rep,rest⟩

theorem success {d t ty n store v} (hit : execute d t ty n = some (store,v)) :
    Scoped store v ∧ ∃ p w nf, Direct.compile d t ty = some p ∧
      Live.ResultOf d.fams.sig p store v w ∧
      Star (Generate.Entry d t) w ∧ Star w nf ∧
      (∃ k, ∀ m ≥ k, UK2.computeAt m (Generate.Entry d t) = .ok nf) := by
  unfold execute at hit
  cases h : Direct.compile d t ty with
  | none => simp [h] at hit
  | some p =>
    simp only [h] at hit
    rw [Direct.compile_eq,Option.map_eq_some_iff] at h
    obtain ⟨r,gen,rfl⟩ := h
    obtain ⟨scope,w,nf,rest⟩ := successFrom (Arena.prepared gen) hit
    exact ⟨scope,_,w,nf,rfl,rest⟩

theorem terminates (d : Surface.Kernel) (t ty : Expr) :
    (∃ s v n, ∀ m ≥ n, execute d t ty m = some (s,v)) ↔
      Whole d.module.items ∧ d.accepts t ty = true := by
  simp only [agreement]
  exact Live.terminates d t ty 0


-- A compact entry environment (e.g. a closure body) has exactly the
-- selected slots. On return the old slots contain only loans or tombs.
theorem cleared {ys : Stack} (stock : Stock s b g σ r u l)
    (empty : ∀ i, shareAt s b.ty i → f i = [])
    (layout : Layout (Yuta.Memory.dense (selectEnv l r)) (burn l (selectEnv l r)) ys)
    (size : ys.length = ((selectEnv l r).filterMap id).length) :
    held f ys = [] := by
  apply List.flatMap_eq_nil_iff.mpr
  intro v mem
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp mem
  obtain ⟨j,get⟩ := List.mem_iff_getElem?.mp hx
  have lt := (List.getElem?_eq_some_iff.mp get).choose
  rw [size] at lt
  obtain ⟨y,eq,hy⟩ := layout.cover ((dense_segment _).covers _ lt)
  cases get.symm.trans eq
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hy
  rw [burn_at] at hi
  cases z : (selectEnv l r)[i]? with
  | none => simp [z] at hi
  | some o =>
    cases o with
    | none => simp [z] at hi
    | some t =>
      obtain ⟨hit,h⟩ := selected z
      obtain ⟨w,e,can⟩ := ready stock empty i hit
      cases h.symm.trans e
      simp [hit,z] at hi
      subst x
      rcases can with ⟨lin,_⟩ | ⟨sh,no⟩
      · simp [Yuta.Memory.retire,lin]
        cases t.val <;> rfl
      · simp [Yuta.Memory.retire,sh,no,linear,Yuta.Memory.reuse]

-- At the machine boundary the debit from Spends is the exact initial
-- operand budget. The rest of the caller's rights are an arbitrary frame.
theorem fragment {b' : Book} {p : Program} {bs : Blocks} {val}
    (sp : Param.Spends (Param.flat D.sig) g t u)
    (tab : Tabled D) (ctx : Param.Formed D.sig g) (j : Param.Has D.sig g t)
    (same : tree = (Generate.build (Generate.ready tab) ctx t j).val)
    (stock : Stock D.sig b' g σ r u tree.reads)
    (typed : SoundBook D.sig b')
    (ev : Eval (shareAt D.sig b'.ty) b.objs (selectEnv tree.reads r)
      tree b'.objs (burn tree.reads (selectEnv tree.reads r)) val)
    (rel : Corresponds (shareAt D.sig b'.ty) p b.objs a)
    (win : Window p bs (tree.lower.code (Yuta.Memory.dense (selectEnv tree.reads r)) bs).2)
    (ok : Ordered a) (low : Below ((selectEnv tree.reads r).filterMap id) a.length) :
    let share := shareAt D.sig b'.ty
    let startC : Config := ⟨a,(selectEnv tree.reads r).filterMap id,
      (tree.lower.code (Yuta.Memory.dense (selectEnv tree.reads r)) bs).1⟩
    ∃ z ys f, Law share z f ∧ held f startC.stack = due f u r ∧ held f ys = [] ∧
      ∀ frame, (frame ++ due f u r).Perm (issued share a.length) →
        ∃ last, Audit share f p.blocks startC frame ⟨z,⟨linear,val⟩::ys,[]⟩ last ∧
          (last ++ part f val ++ region share z.length).Perm (List.range z.length) := by
  have slots : SlotsOK (shareAt D.sig b'.ty) ((selectEnv tree.reads r).filterMap id) := by
    intro x mem
    obtain ⟨y,h,e⟩ := List.mem_filterMap.mp mem
    change y = some x at e
    subst y
    obtain ⟨i,get⟩ := List.mem_iff_getElem?.mp h
    obtain ⟨_,_,_,_,_,allow,_⟩ := stock.captured get
    exact allow
  obtain ⟨z,ys,link,layout,fix,_,run⟩ :=
    ev.simulate p _ bs win a _ [] rel (dense_segment _).toLayout slots
  rw [List.append_nil] at run
  have ord := (invariant run.trace ⟨ok,low⟩).1
  obtain ⟨f,law⟩ := Flow.derive ord link.records
  have cost : rights f (selectEnv tree.reads r) = due f u r := by
    subst tree
    exact (fromSpends tab ctx j sp stock law.shared).1
  have done := cleared stock law.shared layout fix.size
  refine ⟨z,ys,f,law,cost,done,?_⟩
  intro frame bal
  rw [← cost] at bal
  obtain ⟨_,last,audit,endBal⟩ := Flow.translate (past := frame) typed.typed link.records law run slots bal
  refine ⟨last,audit,?_⟩
  simpa [AllOnce,temps,done] using allIff.mpr endBal


#print axioms fromSpends
#print axioms budget
#print axioms burn_eq
#print axioms residual_plus
#print axioms plusDue
#print axioms siblings
#print axioms binder
#print axioms reuseArgument
#print axioms manyCapture
#print axioms evaluateOpen
#print axioms fragment
#print axioms direct
#print axioms copyStep
#print axioms scopedResult
#print axioms stillBorrowed
#print axioms success
#print axioms terminates
end Arena.Conserve
