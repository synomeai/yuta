import Yuta.Kernel.Parameters.Reduction
import Yuta.Kernel.Parameters.Audit
import Yuta.Kernel.UK3.MorphismUses

/-! What a checked term pays for its names is what the term with every body in
its place pays for the holes. So the theorems about reduction apply to every
term that the checker accepts. -/
namespace Param
open UK2 UK3 Expr
open YutaUsage (D Q Mode Fits Rig rank)
open M1.Total (yields found require fromSome viaPi_inv viaPair_inv actual captureOf)

/-! ## An accepted demand is an account -/
section
variable {c : Column} {g : Ctx}

theorem viaFam_inv {p q v} (h : viaFam p q v) : ∃ k ix, p (.fam k ix) ∧ q ix v := by
  obtain ⟨t,j,r⟩ := h
  cases t <;> first | contradiction | exact ⟨_,_,j,r⟩

theorem actualSpends {bs xs v} (p : actual true bs xs (fun x _ b => Allow c g b x) v)
    (ih : ∀ x ∈ xs, ∀ u, Allow c g true x u → Spends c g x u) : Actuals c g bs xs v := by
  induction bs generalizing xs v with
  | nil =>
    cases xs with
    | nil => rw [actual,yields] at p; subst v; exact .nil
    | cons => exact False.elim p
  | cons b bs rec =>
    cases xs with
    | nil => exact False.elim p
    | cons x xs =>
      rw [actual] at p
      obtain ⟨u,h,w,t,e⟩ := p
      unfold yields at e; subst v
      exact .cons (fun c => ih _ (by simp) _ (by simpa [c] using h)) (rec t fun y hy => ih y (by simp [hy]))

theorem armsSpend {n k ps m rs p xs qs} (a : arms n k ps m true rs p xs (fun x _ b => Allow c g b x) qs)
    (ih : ∀ x ∈ xs, ∀ u, Allow c g true x u → Spends c g x u) :
    Alternatives c g n k (rs.zip (p.zip xs)) (bills qs) := by
  induction rs generalizing p xs qs with
  | nil =>
    cases p <;> cases xs <;> try exact False.elim a
    change [] = qs at a; subst qs; exact .empty
  | cons z rs rec =>
    obtain ⟨r,i⟩ := z
    cases p <;> cases xs <;> try exact False.elim a
    rw [arms] at a
    obtain ⟨s,h,u,j,w,t,e⟩ := a
    unfold yields at e; subst qs
    exact .branch (fromSome h) (ih _ (by simp) _ j) (rec t fun y hy => ih _ (by simp [hy]))

theorem spends {g t u} (p : Allow c g true t u) : Spends c g t u := by
  cases t <;> rw [Allow] at p
  case univ => unfold yields at p; subst u; exact .univ
  case var =>
    obtain ⟨a,e⟩ := p
    unfold yields at e; subst u
    exact .var (Option.isSome_iff_exists.mp a).choose_spec
  case global =>
    obtain ⟨⟨a,i⟩,h,e⟩ := p
    unfold yields at e; subst u
    unfold found at h
    have name := List.find?_some h
    exact .global (List.mem_of_find?_eq_some h) (eq_of_beq name)
  case pi => obtain ⟨_,_,_,_,_,e⟩ := p; unfold yields at e; subst u; exact .pi
  case sigma => obtain ⟨_,_,_,_,_,_,e⟩ := p; unfold yields at e; subst u; exact .sigma
  case fam => obtain ⟨_,_,_,_,e⟩ := p; unfold yields at e; subst u; exact .fam
  case lam =>
    obtain ⟨_,_,_,_,j,h,e⟩ := p
    unfold yields at e; subst u
    exact .lam (spends j) (h rfl).1 (fun c => captureOf ((h rfl).2 c))
  case app =>
    obtain ⟨_,_,_,_,⟨_,j,_⟩,_,f,_,x,e⟩ := viaPi_inv p
    unfold yields at e; subst u
    exact .app j (.refl _) (spends f) (.cons (fun c => spends (by simpa [c] using x)) .nil)
  case pack =>
    obtain ⟨_,_,_,_,⟨_,_,r,_⟩,_,_,_,x,_,y,e⟩ := viaPair_inv p
    unfold yields at e; subst u
    exact .pack r.join (.cons (fun c => spends (by simpa [c] using x))
      (.cons (fun c => spends (by simpa [c] using y)) .nil))
  case split =>
    obtain ⟨_,_,_,_,⟨_,j,_⟩,_,x,_,_,_,t,z,e⟩ := viaPair_inv p
    unfold yields at e; subst u
    exact .split j (.refl _) (spends x) (spends t) (z rfl).1 (z rfl).2
  case intro =>
    obtain ⟨_,h,_,r,a⟩ := p
    exact .intro h r (actualSpends a (fun _ _ _ s => spends s))
  case elim =>
    obtain ⟨_,h,⟨l,r⟩,p⟩ := p
    obtain ⟨_,_,_,_,_,_,x,_,a,e⟩ := viaFam_inv p
    unfold yields at e; subst u
    exact .elim h l r (spends x) (armsSpend a fun _ _ _ s => spends s) (chargeBill _)
termination_by sizeOf t
decreasing_by
  all_goals first | decreasing_tactic | (have := List.sizeOf_lt_of_mem (by assumption); simp_wf; omega)
end

/-! ## Budgets -/

def Budget (frame : Ctx) (u : Uses) := ∀ i b, frame[i]? = some b → Fits b.mode (u i)

theorem budget_iff {frame u} : InBudget frame u ↔ Budget frame u := by
  constructor
  · intro h i b e
    obtain ⟨l,rfl⟩ := List.getElem?_eq_some_iff.mp e
    exact h ⟨i,l⟩
  · exact fun h i => h i _ (List.getElem?_eq_getElem i.isLt)

/-- Uses that may be made any number of times. -/
def Reusable (frame : Ctx) (u : Uses) := ∀ i b, frame[i]? = some b → (u i).get 0 ≠ 0 →
  b.mode.weight.get 0 = .many ∧ Fits b.mode (u i)

theorem noPaid {x : D} (h : x.get 0 = 0) : x = 0 := by
  apply YutaUsage.Grade.ext
  have o := x.ordered 0 1 (by decide)
  rw [h] at o
  intro c
  match c with
  | 0 => exact h
  | 1 =>
    change x.get 1 = 0
    revert o; cases x.get 1 <;> decide

theorem fitsMany {m : Mode} (w : m.weight.get 0 = .many) {x : D} : Fits m x ↔ (m.weight.get 1 = 0 → x.get 1 = 0) := by
  have top : ∀ q : Q, rank q ≤ 2 := by intro q; cases q <;> decide
  constructor
  · intro h z
    have := (h 1).2
    rw [z] at this
    revert this; cases x.get 1 <;> decide
  · intro h c
    cases m with
    | index | copied => contradiction
    | pass k =>
      cases k with
      | linear | erased => contradiction
      | reuse => match c with | 0 | 1 => exact ⟨Nat.zero_le _,top _⟩
      | ghostReuse =>
        match c with
        | 0 => exact ⟨Nat.zero_le _,top _⟩
        | 1 => refine ⟨Nat.zero_le _,?_⟩; rw [h rfl]; exact Nat.zero_le _

theorem fitsAdd {m : Mode} {x y : D} (h : Fits m x) (k : y.get 0 ≠ 0 → m.weight.get 0 = .many ∧ Fits m y) :
    Fits m (y+x) := by
  by_cases z : y.get 0 = 0
  · rw [noPaid z,Rig.za]; exact h
  · obtain ⟨w,f⟩ := k z
    rw [fitsMany w] at h f ⊢
    intro e
    change y.get 1 + x.get 1 = 0
    rw [h e,f e]; rfl

theorem Reusable.add {r u v} (h : Reusable r u) (k : Reusable r v) : Reusable r (plus u v) := by
  intro i b e n
  by_cases z : (v i).get 0 = 0
  · have : plus u v i = u i := by unfold plus; rw [noPaid z,Rig.ac,Rig.za]
    rw [this] at n ⊢; exact h i b e n
  · obtain ⟨w,f⟩ := k i b e z
    exact ⟨w,fitsAdd f (h i b e)⟩

theorem Reusable.scale {r u} (h : Reusable r u) (a : D) : Reusable r (times a u) := by
  intro i b e n
  by_cases z : (u i).get 0 = 0
  · exact absurd (show (a * u i).get 0 = 0 by rw [noPaid z,Rig.mc,Rig.zm]; rfl) n
  · obtain ⟨w,f⟩ := h i b e z
    refine ⟨w,?_⟩
    rw [fitsMany w] at f ⊢
    intro e
    change a.get 1 * (u i).get 1 = 0
    rw [f e,Rig.mc,Rig.zm]

theorem Reusable.capture {r u} (h : Reusable r u) : Capture r u := by
  intro i b e
  by_cases z : (u i).get 0 = 0
  · exact .inr z
  · exact .inl (h i b e z).1

theorem reusableZero {r} : Reusable r zero := fun _ _ _ n => absurd rfl n

/-! ## Putting the bodies in their places -/

theorem typedFixed {d : Sig} {g t a} (j : Types d g t a) : ∀ s : Sub, (∀ i, i < g.length → s i = .var i) → run s t = t := by
  have under : ∀ {g : Ctx} {s : Sub} (b : Binder), (∀ i, i < g.length → s i = .var i) →
      ∀ i, i < (b::g).length → up s i = .var i := by
    intro g s b h i l
    cases i with
    | zero => rfl
    | succ i => simp only [up]; rw [h i (by simpa using l)]; simp [lift,mapVars]
  induction j using Types.rec
    (motive_2 := fun g _ _ xs _ => ∀ s : Sub, (∀ i, i < g.length → s i = .var i) → xs.map (run s) = xs)
    (motive_3 := fun g _ _ _ _ _ cs _ => ∀ s : Sub, (∀ i, i < g.length → s i = .var i) → ∀ z ∈ cs, run s z.2.2 = z.2.2) with
  | var e => intro s h; rw [runVar]; exact h _ (List.getElem?_eq_some_iff.mp e).choose
  | global => intro s _; exact runGlobal _ _
  | univ => intro s _; exact runUniv ..
  | pi _ _ a b => intro s h; rw [runPi,a s h,b _ (under _ h)]
  | sigma _ _ a b => intro s h; rw [runSigma,a s h,b _ (under _ h)]
  | lam _ _ a b => intro s h; rw [runLam,a s h,b _ (under _ h)]
  | app _ _ _ a b => intro s h; rw [runApp,a s h]; exact congrArg _ (by simpa using b s h)
  | pack _ _ _ a b =>
    intro s h
    have z := b s h
    simp only [List.map_cons,List.map_nil,List.cons.injEq,and_true] at z
    rw [runPack,a s h,z.1,z.2]
  | split _ _ _ _ a b c => intro s h; rw [runSplit,a s h,b _ (under _ h),c _ (under _ (under _ h))]
  | fam _ _ a => intro s h; rw [runFam,a s h]
  | intro _ _ _ a => intro s h; rw [runIntro,a s h]
  | elim f routes arms _ _ _ _ _ _ a b c =>
    intro s h
    rw [runElim,a s h,b s h]
    congr 1
    refine (List.map_congr_left fun x mem => ?_).trans (List.map_id _)
    obtain ⟨i,lt,rfl⟩ := List.getElem_of_mem mem
    exact c s h _ (List.mem_of_getElem? (zipAt (i := i) (List.getElem?_eq_getElem (by simp; omega))
      (zipAt (List.getElem?_eq_getElem (by omega)) (List.getElem?_eq_getElem lt))))
  | conv _ _ ih => exact ih
  | nil => rfl
  | cons _ _ a b => rename_i s h; rw [List.map_cons,a s h,b s h]
  | empty => rename_i h; cases h
  | branch _ _ _ _ a b =>
    rename_i s h z mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact a s h
    · exact b s h z mem

theorem Column.Ready.closed {c : Column} (v : c.Ready) : c.view.Closed := by
  intro k s
  show run s (((c.slot? k).bind Slot.body).getD (.global k)) = ((c.slot? k).bind Slot.body).getD (.global k)
  cases h : c.slot? k with
  | none => exact runGlobal _ _
  | some a =>
    have fit := (v.slots k a h).2
    unfold Slot.Fits at fit
    cases b : a.body with
    | none => rw [Option.bind_some,b]; exact runGlobal _ _
    | some t =>
      rw [b] at fit
      rw [Option.bind_some,b]
      exact typedFixed fit s fun i l => by simp at l

/-- `F` turns what is paid for the names into what the bodies pay for the holes. -/
structure Fills (c : Column) (F : Uses → Uses) : Prop where
  linear : Linear F
  capture : ∀ u, Capture (resources c []) u → Capture (frame c.sig []) (F u)
  reusable : ∀ u, Reusable (resources c []) u → Reusable (frame c.sig []) (F u)
  budget : ∀ u, Budget (resources c []) u → Budget (frame c.sig []) (F u)
  images : ∀ a i, (a,i) ∈ c.slots.zipIdx → a.binding.mode.consumes = true →
    Spends (flat c.sig) [] (c.view.glob a.name) (F (delta i))

theorem Moves.unfold {c : Column} (v : c.Ready) : Moves c (flat c.sig) c.view {} :=
  ⟨(Sends.unit v.sig.tidy).links,fun _ => avoidsNone _,v.sig.tidy,flatClosed _,rfl,fun t => by rw [flatAct,SigMap.actId]⟩

/-- `N` after passing the binders of `g`. -/
def beneath (N : Nat → Prop) : Ctx → Nat → Prop
  | [] => N
  | _::g => beyond (beneath N g)

theorem paidBeneath {c : Column} {u} : ∀ {g : Ctx}, Live (Usage.Paid (resources c g)) u →
    Live (beneath (Usage.Paid (resources c [])) g) u := by
  intro g l i n
  have := l i n
  clear l n
  induction g generalizing i with
  | nil => exact this
  | cons b g ih => cases i with
    | zero => trivial
    | succ i => exact ih i fun z e => this z e

theorem Fills.carries {c : Column} {F} (v : c.Ready) (f : Fills c F) : ∀ g : Ctx,
    Carries c (flat c.sig) c.view {} Expr.var g g (besides F g.length) (beneath (Usage.Paid (resources c [])) g)
  | [] => by
    refine ⟨fun i b e => by simp at e,f.linear,f.capture,fun i b e => by simp at e,fun a i mem n => ?_⟩
    rw [v.closed,List.length_nil,Nat.zero_add]
    refine f.images a i mem (n _ ?_)
    simp [resources,List.mem_zipIdx_iff_getElem?.mp mem]
  | b::g => by
    have := Carries.next (e := flat c.sig) v.closed v.sig.tidy (flatClosed _) (f.carries v g) b
    have up' : up Expr.var = Expr.var := by funext i; cases i <;> simp [up,lift,mapVars]
    have vars : (flat c.sig).view.act ∘ Expr.var = Expr.var := by funext i; simp
    rw [up',vars,SigMap.binderUnit,id_eq,show onBinder Expr.var b = b by simp [onBinder,idRun]] at this
    exact this

theorem Fills.over {c : Column} {F} (f : Fills c F) (g : Ctx) {u} (h : Budget (resources c g) u) :
    Budget (frame c.sig g) (besides F g.length u) := by
  induction g generalizing u with
  | nil => exact f.budget u h
  | cons b g ih =>
    intro i a e
    cases i with
    | zero => exact h 0 a e
    | succ i => exact ih (u := tail u) (fun i a e => h (i+1) a e) i a e

/-- The account of a term with names is one of the term with the bodies. -/
theorem Fills.spends {c : Column} {F} (v : c.Ready) (f : Fills c F) {g t u} (j : Spends c g t u)
    (hi : Usage.Upper (resources c g) u) : Spends (flat c.sig) g (c.view.act t) (besides F g.length u) := by
  simpa only [idRun,id_eq] using (f.carries v g).spends (Moves.unfold v) v.closed j (avoidsNone t) (paidBeneath hi.live)

/-! ## Every accepted column has such a map -/

/-- Families, and constants without a body, are added below what is there. -/
theorem flatMove {d e : Sig} {F} (w : Sends d e {}) (tidy : Tidy e) (lin : Linear F)
    (cap : ∀ u, Capture (frame d []) u → Capture (frame e []) (F u))
    (names : ∀ a i, (a,i) ∈ (flat d).slots.zipIdx → ∃ b j, (b,j) ∈ (flat e).slots.zipIdx ∧ b.name = a.name ∧ F (delta i) = delta j)
    {t u} (j : Spends (flat d) [] t u) : Spends (flat e) [] t (F u) := by
  have m : Moves (flat d) (flat e) {} {} := ⟨w.links,fun _ => avoidsNone _,tidy,flatClosed _,rfl,fun t => by simp only [flatAct,SigMap.actId]⟩
  have c : Carries (flat d) (flat e) {} {} Expr.var [] [] F (fun _ => True) := by
    refine ⟨fun i b e => by simp at e,lin,cap,fun i b e => by simp at e,fun a i mem _ => ?_⟩
    obtain ⟨b,j,x,y,z⟩ := names a i mem
    rw [runGlobal,List.length_nil,Nat.zero_add,z]
    simpa using Spends.global (g := []) x y
  simpa only [SigMap.actId,idRun,id_eq] using c.spends m (fun _ _ => runGlobal _ _) j (avoidsNone t) Live.all

theorem idLinear : Linear (id : Uses → Uses) := ⟨rfl,fun _ _ => rfl,fun _ _ => rfl,fun h => h⟩

theorem Fills.same {c c' : Column} {F} (f : Fills c F) (slots : c'.slots = c.slots) (holes : c'.sig.holes = c.sig.holes)
    (w : Sends c.sig c'.sig {}) (tidy : Tidy c'.sig) : Fills c' F := by
  have view : c'.view = c.view := by unfold Column.view Column.slot?; rw [slots]
  have r : ∀ g, resources c' g = resources c g := fun g => by unfold resources; rw [slots]
  have fr : ∀ g, frame c'.sig g = frame c.sig g := fun g => by simp only [frame,resources,flat,holes]
  refine ⟨f.linear,?_,?_,?_,fun a i mem live => ?_⟩
  · rw [r,fr]; exact f.capture
  · rw [r,fr]; exact f.reusable
  · rw [r,fr]; exact f.budget
  · rw [view]
    refine flatMove (F := id) w tidy idLinear (fun u h => by rw [fr]; exact h) (fun a i m => ?_) (f.images a i (slots ▸ mem) live)
    exact ⟨a,i,by simpa only [flat,holes] using m,rfl,rfl⟩

/-- A constant with a body pays with what the body pays. -/
def pay (v : Uses) (F : Uses → Uses) (u : Uses) : Uses := plus (times (u 0) v) (F (tail u))

theorem payLinear {v F} (l : Linear F) : Linear (pay v F) := by
  have step : ∀ u, pay v F u = UK3.Usage.replaceTop v (push (u 0) (F (tail u))) := fun _ => rfl
  have e : pay v F = UK3.Usage.replaceTop v ∘ extend F := rfl
  rw [e]
  have a := UK3.Usage.replaceLinear v
  have b := l.extendUp
  exact ⟨by simp [b.empty,a.empty],by simp [b.add,a.add],by simp [b.scale,a.scale],fun h => a.arms (b.arms h)⟩

theorem slotNew (c : Column) (s : Slot) : ∀ k, (c.push (.const s)).view.glob k =
    if s.name = k then (s.body.map c.view.act).getD (.global k) else c.view.glob k := by
  intro k
  simp only [Column.view,Column.slot?,Column.push,List.find?_cons]
  by_cases e : s.name = k
  · simp [e,Slot.sight]
  · simp [e,Slot.sight,beq_eq_false_iff_ne.mpr e]

theorem oldName {c : Column} {s : Slot} (fresh : c.slot? s.name = none) {a i} (mem : (a,i) ∈ c.slots.zipIdx) : s.name ≠ a.name := by
  intro e
  have := List.find?_eq_none.mp fresh a (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp mem))
  simp [e] at this

theorem Fills.body {c : Column} {F} (v : c.Ready) (f : Fills c F) {s : Slot} {t : Expr} (ok : ConstOK c s) (b : s.body = some t) :
    ∃ G, Fills (c.push (.const s)) G := by
  obtain ⟨w,free,image⟩ : ∃ w, Reusable (frame c.sig []) w ∧
      (s.binding.mode.consumes = true → Spends (flat c.sig) [] (c.view.act t) w) := by
    obtain ⟨⟨_,u,allow,cap⟩,_⟩ := ok.2.2.2.2 t b
    cases m : s.binding.mode.consumes with
    | false => exact ⟨zero,reusableZero,fun h => by contradiction⟩
    | true =>
      rw [m] at allow
      have r : Reusable (resources c []) u := by
        intro i a e n
        simp only [resources,List.nil_append,List.getElem?_map,Option.map_eq_some_iff] at e
        obtain ⟨a,e,rfl⟩ := e
        obtain ⟨l,rfl⟩ := List.getElem?_eq_some_iff.mp e
        exact cap m ⟨i,l⟩ n
      have upper : Usage.Upper (resources c []) u := UK3.captureUpper r.capture
      exact ⟨F u,f.reusable u r,fun _ => f.spends v (Param.spends allow) upper⟩
  have sig : (c.push (.const s)).sig = c.sig := by simp [Column.push,Slot.sight,b]
  have res : resources (c.push (.const s)) [] = c.view.binder s.binding::resources c [] := by
    simp [resources,Column.push,Slot.sight]
  refine ⟨pay w F,payLinear f.linear,?_,?_,?_,?_⟩
  · rw [res,sig]
    intro u h
    have rest := f.capture (tail u) fun i a e => h (i+1) a e
    intro i a e
    by_cases z : (w i).get 0 = 0
    · refine (rest i a e).imp_right fun q => ?_
      change (u 0).get 0 * (w i).get 0 + (F (tail u) i).get 0 = 0
      rw [z,q,Rig.mc,Rig.zm]; rfl
    · exact .inl (free i a e z).1
  · rw [res,sig]
    intro u h
    exact (free.scale _).add (f.reusable _ fun i a e => h (i+1) a e)
  · rw [res,sig]
    intro u h i a e
    exact fitsAdd (f.budget (tail u) (fun i a e => h (i+1) a e) i a e) (free.scale _ i a e)
  · intro a i mem live
    rw [sig,slotNew]
    rw [show (c.push (.const s)).slots = s.sight c.view::c.slots from rfl,List.zipIdx_cons] at mem
    cases i with
    | zero =>
      have e : a = s.sight c.view := by
        have := List.mem_zipIdx_iff_getElem?.mp (show (a,0) ∈ (s.sight c.view::c.slots).zipIdx by rw [List.zipIdx_cons]; exact mem)
        simpa using this.symm
      subst e
      rw [show (s.sight c.view).name = s.name from rfl,ite_eq_left rfl,b]
      have : pay w F (delta 0) = w := by
        have z : tail (delta 0) = zero := by funext i; simp [delta,tail,zero]
        unfold pay
        rw [z,f.linear.empty,plusZero]
        funext i; exact Rig.om _
      rw [this]
      exact image live
    | succ i =>
      have old : (a,i) ∈ c.slots.zipIdx := by
        have := List.mem_zipIdx_iff_getElem?.mp (show (a,i+1) ∈ (s.sight c.view::c.slots).zipIdx by rw [List.zipIdx_cons]; exact mem)
        exact List.mem_zipIdx_iff_getElem?.mpr (by simpa using this)
      rw [ite_eq_right (oldName ok.1.2.2 old)]
      have : pay w F (delta (i+1)) = F (delta i) := by
        rw [deltaSucc]; unfold pay
        change plus (times 0 w) (F (delta i)) = _
        rw [show times 0 w = zero from funext fun _ => Rig.zm _,zeroPlus]
      rw [this]
      exact f.images a i old live

theorem Fills.hole {c : Column} {F} (known : Declared c.sig) (v : c.Ready) (f : Fills c F) {s : Slot} (ok : ConstOK c s) (b : s.body = none) :
    Fills (c.push (.const s)) (extend F) := by
  have E := ok.declared known v
  have sig : (c.push (.const s)).sig = c.sig.const (s.sight c.view).toConst := by simp [Column.push,Slot.sight,b]
  have res : resources (c.push (.const s)) [] = c.view.binder s.binding::resources c [] := by
    simp [resources,Column.push,Slot.sight]
  have fr : frame (c.push (.const s)).sig [] = c.view.binder s.binding::frame c.sig [] := by
    rw [sig]; simp [frame,resources,flat,Sig.const,Slot.sight]
  have up : ∀ {P : Mode → D → Prop} {r r' : Ctx} {a : Binder}, (∀ u, (∀ (i : Nat) (b : Binder), r[i]? = some b → P b.mode (u i)) → ∀ (i : Nat) (b : Binder), r'[i]? = some b → P b.mode (F u i)) →
      ∀ u, (∀ (i : Nat) (b : Binder), (a::r)[i]? = some b → P b.mode (u i)) → ∀ (i : Nat) (b : Binder), (a::r')[i]? = some b → P b.mode (extend F u i) := by
    intro P r r' a h u k i b e
    cases i with
    | zero => exact k 0 b e
    | succ i => exact h (tail u) (fun i b e => k (i+1) b e) i b e
  refine ⟨f.linear.extendUp,?_,?_,?_,fun a i mem live => ?_⟩
  · rw [res,fr]; exact up (P := fun m x => m.weight.get 0 = .many ∨ x.get 0 = 0) f.capture
  · rw [res,fr]; exact up (P := fun m x => x.get 0 ≠ 0 → m.weight.get 0 = .many ∧ Fits m x) f.reusable
  · rw [res,fr]; exact up (P := fun m x => Fits m x) f.budget
  · rw [slotNew]
    rw [show (c.push (.const s)).slots = s.sight c.view::c.slots from rfl] at mem
    have at_ := List.mem_zipIdx_iff_getElem?.mp mem
    have here : (flat (c.push (.const s)).sig).slots = {(s.sight c.view).toConst with body := none}::(flat c.sig).slots := by
      rw [sig]; rfl
    cases i with
    | zero =>
      have e : a = s.sight c.view := by simpa using at_.symm
      subst e
      rw [show (s.sight c.view).name = s.name from rfl,ite_eq_left rfl,b,deltaHead f.linear]
      have z := Spends.global (d := flat (c.push (.const s)).sig) (g := []) (i := 0) (e := {(s.sight c.view).toConst with body := none})
        (List.mem_zipIdx_iff_getElem?.mpr (by rw [here]; rfl)) rfl
      rw [List.length_nil,Nat.zero_add] at z
      exact z
    | succ i =>
      have old : (a,i) ∈ c.slots.zipIdx := List.mem_zipIdx_iff_getElem?.mpr (by simpa using at_)
      rw [ite_eq_right (oldName ok.1.2.2 old),deltaSucc,extendInsert]
      have one : Keeps c.sig {} := ⟨rfl,fun _ _ _ => rfl⟩
      have w : Sends c.sig (c.push (.const s)).sig {} := known.known.sends one (fun _ _ h => by rw [sig]; exact h) fun k x h => by
        rw [sig]
        have ne : (s.sight c.view).name ≠ k := by
          rintro rfl
          have := v.rest _ ok.1.2.2
          rw [show (s.sight c.view).name = s.name from rfl,this] at h; cases h
        simp only [Sig.hole?,Sig.const,List.find?_cons,beq_eq_false_iff_ne.mpr ne]; exact h
      refine flatMove w E.tidy insertLinear (fun u h => ?_) (fun x j m => ?_) (f.images a i old live)
      · rw [fr]
        intro i b e
        cases i with
        | zero => exact .inr rfl
        | succ i => exact h i b e
      · refine ⟨x,j+1,?_,rfl,(deltaSucc j).symm⟩
        rw [List.mem_zipIdx_iff_getElem?] at m ⊢
        rw [here]; simpa using m

theorem Built.fills {c : Column} (h : Built c) : ∃ F, Fills c F := by
  induction h with
  | nil => exact ⟨id,idLinear,fun _ h => h,fun _ h => h,fun _ h => h,fun a i m => by simp at m⟩
  | @push c i h ok ih =>
    obtain ⟨F,f⟩ := ih
    obtain ⟨D,v⟩ := h.declared
    cases i with
    | data a =>
      have ok : FamilyOK c a := ok
      have one : Keeps c.sig {} := ⟨rfl,fun _ _ _ => rfl⟩
      exact ⟨F,f.same rfl rfl (D.known.sends one (fun _ _ => findNew (ok.1.1.old v).2.1) fun _ _ h => h) (ok.declared D v).tidy⟩
    | const s =>
      have ok : ConstOK c s := ok
      cases b : s.body with
      | some t => exact f.body v ok b
      | none => exact ⟨_,f.hole D v ok b⟩

/-! ## Accepted terms -/

/-- The term with every body in its place has its type and an account within
the budget, and so has everything it reduces to. -/
theorem Built.safe {c : Column} (h : Built c) {q : Request} {t t'} (ok : RequestOK c q t) (p : Star (c.view.act t) t') :
    Types c.sig (c.ctx q.ctx) t' (c.view.act q.expected) ∧
    ∃ u, Spends (flat c.sig) (c.ctx q.ctx) t' u ∧ InBudget (frame c.sig (c.ctx q.ctx)) u := by
  obtain ⟨F,f⟩ := h.fills
  obtain ⟨D,v⟩ := h.declared
  obtain ⟨_,_,j,u,allow,budget⟩ := ok
  have b := f.over (c.ctx q.ctx) (budget_iff.mp budget)
  obtain ⟨w,s,le⟩ := multiUse D.tidy j p (f.spends v (Param.spends allow) (Usage.upperBudget budget)) (Usage.upperBudget (budget_iff.mpr b))
  exact ⟨multiType D.tidy j p,w,s,le.budget (budget_iff.mpr b)⟩

#print axioms Built.safe
end Param
