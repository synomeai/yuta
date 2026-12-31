import Partition

/-! No result masks. Only the existing erased reads in Stock and Eval.
All ticket lists are logical witnesses. The only extra choice made below
is how to present the pre-existing vs newly issued tickets in the proof. -/
namespace Arena.PaidRights
open UK2 UK3 OneContext Yuta.Memory Yuta.Memory.Model Arena.Flow Arena.Pop
open Conserve (due rights residual)
open Partition (pick)
open Research.Ownership (Join active noneHeld)
open scoped Classical
variable {s : Param.Sig} {g : Ctx} {b : Book} {σ : Sub} {r : Rho}
  {u v : Uses} {l : Yuta.Memory.ReadsAt} {f : Nat → List Nat}
  {a : History} {t : Expr} {tree : Tree} {D : Fams} {S : Scope}
  {F : Uses → Uses} {L : Owner.Tickets}

-- A larger bill may change a grade only to many. A linear slot cannot
-- acquire that grade in a budgeted placed context.
theorem widen (h : Within u v) (hi : Usage.Upper (Param.frame s g) v)
    (q : Stock s b g σ r u l) (m : Mask u l) :
    Stock s b g σ r v l ∧ Mask v l := by
  constructor
  · refine ⟨q.size,?_⟩
    intro i read
    obtain ⟨x,y,get,atY,mode,live,pt,allow,one⟩ := q.read i read
    refine ⟨x,y,get,atY,mode,live,pt,allow,?_⟩
    intro lin
    have atF : (Param.frame s g)[i]? = some y := by
      unfold Param.frame Param.resources
      rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp atY).choose,atY]
    have cap := hi i y atF
    rw [← mode,lin] at cap
    have limit : YutaUsage.rank ((v i).get 1) ≤ 1 :=
      Nat.le_trans ((v i).ordered 0 1 (by decide)) cap
    exact ((h i 1).2 limit).symm.trans (one lin)
  · intro i
    constructor
    · intro e
      apply (m i).1
      exact ((h i 1).2 (by rw [e]; decide)).trans e
    · intro e
      apply (m i).2
      exact ((h i 1).2 (by rw [e]; decide)).trans e

theorem exactDebit (p : Paid (Param.flat s) g t tree u)
    (h : Within u v) (hi : Usage.Upper (Param.frame s g) v)
    (q : Stock s b g σ r u tree.reads)
    (empty : ∀ i, shareAt s b.ty i → f i = []) :
    due f v r = due f u r ∧ residual v r = residual u r ∧
    rights f (selectEnv tree.reads r) = due f v r := by
  obtain ⟨q',m⟩ := widen h hi q p.tracks
  have x := (Conserve.ofStock p.tracks q empty).1
  have y := (Conserve.ofStock m q' empty).1
  exact ⟨y.symm.trans x,(Conserve.burn_eq m q').symm.trans
    (Conserve.burn_eq p.tracks q),y⟩

-- Every rule of Paid is covered by Paid.tracks, including recursive arms.
-- The very same rights are split out of the actual tracked generations.
theorem physical {c : Config} {store : Store} {mem : Owner.Memory} {rest : Stack}
    (p : Paid (Param.flat s) g t tree u) (h : Within u v)
    (hi : Usage.Upper (Param.frame s g) v) (q : Stock s b g σ r u tree.reads)
    (law : Law (shareAt s b.ty) a f) (parts : Partition.Parts (shareAt s b.ty) f c store)
    (stk : c.stack = r.filterMap id ++ rest) (track : Owner.Tracks store mem L) :
    Join (pick L (held f c.stack)) (Partition.common (shareAt s b.ty) L) (active mem) ∧
    Join (pick L (rights f r)) (pick L (held f rest)) (pick L (held f c.stack)) ∧
    Join (pick L (due f v r)) (pick L (rights f (burn tree.reads r))) (pick L (rights f r)) ∧
    rights f (selectEnv tree.reads r) = due f v r := by
  obtain ⟨eq,_,selected⟩ := exactDebit p h hi q law.shared
  refine ⟨parts.cover track,Partition.frame parts stk,?_,selected⟩
  rw [eq,Conserve.burn_eq p.tracks q]
  exact Partition.byUsage u (Partition.input parts stk)

-- Pays supplies the bound; erasePaid follows each Paid constructor. No
-- result judgement, guessed selector or extra compiler pass is required.
theorem placed (tab : Tabled D) (j : Param.Has D.sig S.ctx (S.at_ t))
    (bill : Admit D S true t v) (pay : OneContext.Pays D S F)
    (src : Usage.Upper S.frame v) (dst : Usage.Upper (Param.frame D.sig S.ctx) (F v)) :
    ∃ u z, Param.Spends (Param.flat D.sig) S.ctx (S.at_ t) u ∧
      Paid (Param.flat D.sig) S.ctx (S.at_ t) z u ∧ Within u (F v) ∧
      ∀ {b σ r f}, Stock D.sig b S.ctx σ r u z.reads →
        (∀ i, shareAt D.sig b.ty i → f i = []) →
        due f (F v) r = due f u r ∧ residual (F v) r = residual u r ∧
        rights f (selectEnv z.reads r) = due f (F v) r := by
  obtain ⟨u,sp,le⟩ := bill.pays tab.table.2.ready rfl j pay src dst
  obtain ⟨z,p⟩ := erasePaid (by simp [Param.flat,tab.table.2.closed]) sp
  exact ⟨u,z,sp,p,le,fun q empty => exactDebit p le dst q empty⟩

-- For a fixed runtime environment, a linear resource cannot be charged
-- by both sides. Shared inputs do not create a second private ticket.
theorem siblings {x y : Uses} {z : Tree} {t' : Expr}
    (p : Paid (Param.flat s) g t tree u) (p' : Paid (Param.flat s) g t' z v)
    (h : Within u x) (h' : Within v y)
    (hi : Usage.Upper (Param.frame s g) (plus x y))
    (q : Stock s b g σ r (plus u v) (fun i => tree.reads i || z.reads i))
    (nd : (rights f r).Nodup) :
    Join (pick L (due f x r)) (pick L (due f y r)) (pick L (due f (plus x y) r)) ∧
    ∀ i, tree.reads i = true → z.reads i = true →
      ∃ slot, r[i]? = some (some slot) ∧ slot.mode = reuse := by
  obtain ⟨st,_⟩ := widen (Usage.add h h') hi q (fun i => (p.tracks i).add (p'.tracks i))
  have ml := (widen h hi.left (q.first p.tracks) p.tracks).2
  have mr := (widen h' hi.right (q.second p.tracks p'.tracks) p'.tracks).2
  obtain ⟨over,perm⟩ := Conserve.siblings ml mr st
  exact ⟨Partition.split (List.nodup_append.mp
    ((Conserve.budget f (plus x y) r).nodup_iff.mpr nd)).1 (perm f),over⟩

variable {sh : Nat → Prop} {bs : Blocks} {c d : Config} {frame last : List Nat}

theorem audited (run : Audit sh f bs c frame d last) :
    Balance sh f d last ∧ c.history.length ≤ d.history.length ∧
    ∃ spent, last = frame ++ spent := by
  induction run with
  | done bal => exact ⟨bal,Nat.le_refl _,[],by simp⟩
  | @next c₀ _ _ _ _ _ step _ ih =>
    obtain ⟨bal,le,spent,e⟩ := ih
    refine ⟨bal,Nat.le_trans ?_ le, spend sh f c₀ ++ spent,?_⟩
    · cases step <;> simp
    · rw [e,List.append_assoc]

-- Restrict the proof ledger to the initial tickets. This filter is never
-- run on the machine. Even new private cells can be spent before return.
noncomputable def old (ids xs : List Nat) := xs.filter (fun i => decide (i ∈ ids))

private theorem restrict {ids x y : List Nat}
    (start : (frame ++ ids).Perm (issued sh c.history.length))
    (finish : ((frame ++ x) ++ y).Perm (issued sh d.history.length))
    (le : c.history.length ≤ d.history.length) :
    ids.Perm (old ids x ++ old ids y) ∧ ids.Nodup := by
  have nd := List.nodup_append.mp (start.nodup_iff.mpr (List.Pairwise.filter _ List.nodup_range))
  have n := finish.nodup_iff.mpr (List.Pairwise.filter _ List.nodup_range)
  rw [List.append_assoc] at n
  refine ⟨?_,nd.2.1⟩
  unfold old
  rw [← List.filter_append]
  apply (List.perm_ext_iff_of_nodup nd.2.1
    (List.Pairwise.filter _ (List.nodup_append.mp n).2.1)).mpr
  intro i
  simp only [List.mem_filter,decide_eq_true_eq]
  refine ⟨fun h => ⟨?_,h⟩,And.right⟩
  have early := start.subset (List.mem_append.mpr (Or.inr h))
  have late : i ∈ issued sh d.history.length := by
    simp only [issued,List.mem_filter,List.mem_range] at early ⊢
    exact ⟨Nat.lt_of_lt_of_le early.1 le,early.2⟩
  have mem := finish.symm.subset late
  rw [List.append_assoc] at mem
  exact (List.mem_append.mp mem).resolve_left (fun e => nd.2.2 i e i h rfl)

theorem returnSplit {ids : List Nat} {ys : Stack} {z : History} {v : Value}
    (run : Audit sh f bs c frame ⟨z,⟨linear,v⟩::ys,[]⟩ last)
    (clear : held f ys = [])
    (start : (frame ++ ids).Perm (issued sh c.history.length)) :
    ∃ spent, last = frame ++ spent ∧
      ids.Perm (old ids spent ++ old ids (part f v)) ∧
      ∀ tickets : Owner.Tickets,
        Join (pick tickets (old ids spent)) (pick tickets (old ids (part f v)))
          (pick tickets ids) := by
  obtain ⟨bal,le,x,e⟩ := audited run
  unfold Balance at bal
  simp only [e,Flow.heldCons,clear,List.append_nil] at bal
  obtain ⟨perm,nd⟩ := restrict (c := c) (d := ⟨z,⟨linear,v⟩::ys,[]⟩) start bal le
  exact ⟨x,e,perm,fun _ => Partition.split nd perm⟩

-- Compose the existing executable fragment proof with the placed source
-- debit. The caller supplies the usual closing environment, correspondence,
-- compiled blocks and valid ownership frame. No result support is an input.
theorem handoff (tab : Tabled D) (ctx : Param.Formed D.sig S.ctx)
    (j : Param.Has D.sig S.ctx (S.at_ t)) (bill : Admit D S true t v)
    (pay : OneContext.Pays D S F)
    (src : Usage.Upper S.frame v) (dst : Usage.Upper (Param.frame D.sig S.ctx) (F v)) :
    let z := (Generate.build (Generate.ready tab) ctx (S.at_ t) j).val
    ∃ u, Paid (Param.flat D.sig) S.ctx (S.at_ t) z u ∧ Within u (F v) ∧
      ∀ {b b' : Book} {σ r} {p : Program} {bs : Blocks} {val} {a : History},
      Stock D.sig b' S.ctx σ r u z.reads → SoundBook D.sig b' →
      Eval (shareAt D.sig b'.ty) b.objs (selectEnv z.reads r)
        z b'.objs (burn z.reads (selectEnv z.reads r)) val →
      Corresponds (shareAt D.sig b'.ty) p b.objs a →
      Window p bs (z.lower.code (Yuta.Memory.dense (selectEnv z.reads r)) bs).2 →
      Ordered a → Below ((selectEnv z.reads r).filterMap id) a.length →
      let share := shareAt D.sig b'.ty
      let startC : Config := ⟨a,(selectEnv z.reads r).filterMap id,
        (z.lower.code (Yuta.Memory.dense (selectEnv z.reads r)) bs).1⟩
      ∃ hist ys f, Law share hist f ∧
        held f startC.stack = due f (F v) r ∧ residual (F v) r = burn z.reads r ∧
        ∀ frame, (frame ++ due f (F v) r).Perm (issued share a.length) →
          ∃ spent, Audit share f p.blocks startC frame
            ⟨hist,⟨linear,val⟩::ys,[]⟩ (frame ++ spent) ∧
            let ids := due f (F v) r
            ids.Perm (old ids spent ++ old ids (part f val)) ∧
            ∀ tickets : Owner.Tickets,
              Join (pick tickets (old ids spent)) (pick tickets (old ids (part f val)))
                (pick tickets ids) := by
  obtain ⟨u,z,sp,paid,le,debit⟩ := placed tab j bill pay src dst
  have same := ((Generate.paid_iff (by simp [Param.flat,tab.table.2.closed])
    (Generate.ready tab) ctx j sp).mp paid).2
  subst z
  refine ⟨u,paid,le,?_⟩
  intro b b' σ r p bs val a stock typed ev rel win ord low
  obtain ⟨hist,ys,f,law,cost,clear,run⟩ :=
    Conserve.fragment sp tab ctx j rfl stock typed ev rel win ord low
  obtain ⟨eq,res,_⟩ := debit stock law.shared
  refine ⟨hist,ys,f,law,cost.trans eq.symm,
    res.trans (Conserve.burn_eq paid.tracks stock).symm,?_⟩
  intro frame bal
  obtain ⟨last,audit,_⟩ := run frame (by rwa [← eq])
  obtain ⟨spent,rfl,perm,joins⟩ := returnSplit audit clear bal
  exact ⟨spent,audit,perm,joins⟩

-- When composing still-abstract substitutions, no operand read masks are
-- available. It suffices that a linear runtime slot cannot be billed many.
def Capacity (r : Rho) (u : Uses) : Prop :=
  ∀ i x, r[i]? = some (some x) → x.mode = linear → YutaUsage.rank ((u i).get 1) ≤ 1

theorem capacity (hi : Usage.Upper (Param.frame s g) u)
    (matchSlot : ∀ (i : Nat) (x : Slot), r[i]? = some (some x) → x.mode = linear →
      ∃ b : Binder, g[i]? = some b ∧ b.mode = linear) : Capacity r u := by
  intro i x get lin
  obtain ⟨y,atY,m⟩ := matchSlot i x get lin
  have cap := hi i y (by
    unfold Param.frame Param.resources
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp atY).choose,atY])
  rw [m] at cap
  exact Nat.le_trans ((u i).ordered 0 1 (by decide)) cap

theorem addDue (lim : Capacity r (plus u v)) :
    (due f (plus u v) r).Perm (due f u r ++ due f v r) := by
  induction r generalizing u v with
  | nil => exact .refl _
  | cons x xs ih =>
    have rest := ih (u := tail u) (v := tail v) (fun i => lim (i+1))
    have shift : tail (plus u v) = plus (tail u) (tail v) := rfl
    cases x with
    | none => simpa [due,shift] using rest
    | some x =>
      by_cases lin : x.mode = linear
      · have cap := lim 0 x rfl lin
        change YutaUsage.rank ((u 0).get 1 + (v 0).get 1) ≤ 1 at cap
        have casesQ : ∀ a b : YutaUsage.Q, YutaUsage.rank (a+b) ≤ 1 →
            (a = 0 ∧ b = 0 ∧ a+b = 0) ∨ (a = 1 ∧ b = 0 ∧ a+b = 1) ∨
            (a = 0 ∧ b = 1 ∧ a+b = 1) := by
          intro a b; cases a <;> cases b <;> decide
        have e : ((plus u v) 0).get 1 = (u 0).get 1 + (v 0).get 1 := rfl
        rcases casesQ _ _ cap with ⟨a,b,d⟩|⟨a,b,d⟩|⟨a,b,d⟩
        · simpa [due,shift,lin,e.trans d,a,b] using rest
        · simpa [due,shift,lin,e.trans d,a,b,List.append_assoc] using rest.append_left (part f x.val)
        · simp [due,shift,lin,e.trans d,a,b]
          exact (rest.append_left _).trans (by
            rw [← List.append_assoc,← List.append_assoc]
            exact List.perm_append_comm.append_right _)
      · simpa [due,shift,lin] using rest

theorem joinDue (lim : Capacity r (plus u v)) (nd : (rights f r).Nodup) :
    Join (pick L (due f u r)) (pick L (due f v r)) (pick L (due f (plus u v) r)) :=
  Partition.split (List.nodup_append.mp
    ((Conserve.budget f (plus u v) r).nodup_iff.mpr nd)).1 (addDue lim)

theorem put (ok : Param.Ready D.sig) (pay : OneContext.Pays D S F)
    {y : Binder} {x w} (ty : Param.Types D.sig S.ctx x y.ty)
    (paid : y.mode.consumes = true → Param.Spends (Param.flat D.sig) S.ctx x w)
    (hi : Usage.Upper (Param.frame D.sig S.ctx) (times y.mode.weight w))
    (lim : Capacity r ((Usage.replaceTop w ∘ UK3.extend F) u)) (nd : (rights f r).Nodup) :
    OneContext.Pays D (S.put y.mode x) (Usage.replaceTop w ∘ UK3.extend F) ∧
    Join (pick L (due f (times (u 0) w) r)) (pick L (due f (F (tail u)) r))
      (pick L (due f ((Usage.replaceTop w ∘ UK3.extend F) u) r)) :=
  ⟨pay.put ok ty paid hi,joinDue (u := times (u 0) w) (v := F (tail u)) lim nd⟩

-- This single rule handles all additive premises: app (function/args),
-- split (subject/two tails), elim (subject/branch bill), and the argument
-- lists for pack and intro. Weights remain those chosen by PaidArgs.
theorem sum (pay : OneContext.Pays D S F)
    (lim : Capacity r (F (plus u v))) (nd : (rights f r).Nodup) :
    Join (pick L (due f (F u) r)) (pick L (due f (F v) r))
      (pick L (due f (F (plus u v)) r)) ∧
    Join (pick L (due f (F v) r)) (pick L (due f (F u) r))
      (pick L (due f (F (plus u v)) r)) := by
  rw [pay.linear.add] at lim ⊢
  refine ⟨joinDue lim nd,?_⟩
  rw [plusComm] at lim ⊢
  exact joinDue lim nd

-- A passed reuse argument may have a nonzero bill while no individual
-- ticket moves. Its region owner is unchanged.
theorem reuseImage (pay : OneContext.Pays D S F) (u : Uses) :
    pick L (due f (F (times reuse.weight u)) r) = noneHeld := by
  rw [pay.linear.scale]
  exact Partition.loan _ _

-- Binder extension: after the formal argument is bound, its actual
-- rights are added once to the outer debit. Covers a lambda and, by
-- applying twice, the two components opened by split.
theorem bind (pay : OneContext.Pays D S F) (ok : Param.Ready D.sig)
    (y : Binder) {x : Option Slot} (bound : Bound s b y.mode t x)
    (fits : YutaUsage.Fits y.mode (u 0))
    (empty : ∀ i, shareAt s b.ty i → f i = []) :
    OneContext.Pays D (S.bind y) (UK3.extend F) ∧
    due f (UK3.extend F u) (x::r) = held f x.toList ++ due f (F (tail u)) r :=
  ⟨pay.bind ok y,Conserve.binder (u := UK3.extend F u) bound fits empty⟩


-- Elimination deserves special care: branch uses are alternatives,
-- not a sum. At a linear slot a recursive descent takes the budget
-- instead of the current arm. Two descents force an empty private debit.
theorem arm {ms : List YutaUsage.Grant} (h : UK3.Pays ms u v) (cap : Capacity r v) :
    (descentCost ms 1 = 0 → due f u r = due f v r) ∧
    (0 < descentCost ms 1 → due f u r = []) ∧
    (1 < descentCost ms 1 → due f v r = []) := by
  induction r generalizing u v with
  | nil => exact ⟨fun _ => rfl,fun _ => rfl,fun _ => rfl⟩
  | cons x xs ih =>
    obtain ⟨a,b,c⟩ := ih (u := tail u) (v := tail v) (fun i => h (i+1)) (fun i => cap (i+1))
    cases x with
    | none => exact ⟨a,b,c⟩
    | some x =>
      by_cases lin : x.mode = linear
      · have k := cap 0 x rfl lin
        have eq := h 0 1 k
        generalize e : descentCost ms 1 = n at a b c eq ⊢
        have law : ∀ i j : YutaUsage.Q, YutaUsage.rank j ≤ 1 →
            YutaUsage.rank i + n * YutaUsage.rank j = YutaUsage.rank j →
            (n = 0 → i = j) ∧ (0 < n → i = 0) ∧ (1 < n → j = 0) := by
          intro i j
          cases i <;> cases j <;> simp [YutaUsage.rank,show (0 : YutaUsage.Q) = .none from rfl] <;> omega
        obtain ⟨same,first,second⟩ := law _ _ k eq
        refine ⟨fun z => ?_,fun z => ?_,fun z => ?_⟩
        · simp [due,lin,same z,a z]
        · simp [due,lin,first z,b z]
        · simp [due,lin,second z,c z]
      · simpa [due,lin] using And.intro a (And.intro b c)

theorem throughArm {ps : Bills} {ms : List YutaUsage.Grant}
    (p : OneContext.Pays D S F) (bill : Bill ps v) (mem : (ms,u) ∈ ps)
    (cap : Capacity r (F v)) :
    (descentCost ms 1 = 0 → due f (F u) r = due f (F v) r) ∧
    (0 < descentCost ms 1 → due f (F u) r = []) ∧
    (1 < descentCost ms 1 → due f (F v) r = []) :=
  arm (p.linear.bill bill |>.pays (p := (ms,F u)) (List.mem_map.mpr ⟨_,mem,rfl⟩)) cap

#print axioms exactDebit
#print axioms physical
#print axioms siblings
#print axioms returnSplit
#print axioms handoff
#print axioms sum
#print axioms put
#print axioms bind
#print axioms reuseImage
#print axioms throughArm
end Arena.PaidRights
