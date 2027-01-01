import Yuta.Ownership_ContextChain

/-! Start a checked module from the empty array. The ordinary declaration
fold selects entries. Every demanded entry spends its own projection and
extends the physical context for the remaining declarations and the call. -/
namespace AutoRegion.Joint.Closure.IssuedRun
open Yuta.Term Yuta.Metatheory Surface.Machine
open Yuta.Admission
open DirectHeap (Input outsideCost)
open IssuedMemory (Mem)
open Research.Ownership (Rights noneHeld empty Join initial)

def skip (l : Loader) : Loader := fun k =>
  l fun P ps h => k { names := .index :: P.names } (none::ps) h

def blank : Loader := fun k => k {} [] #[]

def extend (l : Loader) (i : Item) (c : EntryCode) : Loader := fun k =>
  l (bindContext (fun P => P.names.length) ⟨i.mode,i.ty⟩ (i.body.getD (.univ 0)) c k)

variable {D : Fams} {S : Scope} {t : Expr} {u : Uses} {l : Loader}

def loadModule (D : Fams) :=
  Direct.foldEntries (D := D) (M := Id) blank skip extend

/-- All tickets arise from the empty heap, including those kept by the frame. -/
def Reached (s : Store) (m : Mem) (a f : Rights) :=
  ∃ total rest, Transition #[] empty noneHeld s m total ∧
    Join a rest total ∧ Join rest noneHeld f

abbrev Initialized (D : Fams) (S : Scope) (u : Uses) (l : Loader) :=
  Chain D Reached S u S.names.length l

private theorem reachedEmpty : Reached #[] empty noneHeld noneHeld := by
  refine ⟨noneHeld,noneHeld,.refl ?_ ?_,initial,initial⟩
  · intro i; simp [empty]
  · simp [Closed,ClosedFor]

private theorem reachedStep : Stable Reached := by
  rintro _ _ _ _ _ _ _ _ _ _ ⟨_,_,tr,j,r⟩ step j' r' _
  exact tr.composeReturn initial j r step j' r'

private def Demands (r : List Bool) (u : Uses) :=
  ∀ i, r.getD i false = true ↔ used u i

private theorem Demands.tail {r : List Bool} (h : Demands r u) :
    Demands r.tail (Yuta.Metatheory.tail u) := fun i => by rw [tailAt]; exact h (i+1)

private theorem Demands.add {r : List Bool} (h : Demands r u) (c : EntryCode) :
    Demands (either (Direct.demand c.cost) r) (plus c.cost.den u) := by
  intro i
  rw [eitherAt,Bool.or_eq_true,Direct.demand_iff,h i]
  refine ⟨fun a => a.elim used.left used.right,fun a => ?_⟩
  by_cases e : (c.cost.den i).get 1 = 0
  · right
    intro f
    apply a
    change (c.cost.den i).get 1 + (u i).get 1 = 0
    rw [e,f]; rfl
  exact .inl e

private theorem stepBudget {i : Item} {t : Expr}
    (ok : Yuta.Typing.Budget (S.put i.mode t).frame u) :
    YutaUsage.Fits i.mode (u 0) ∧ Yuta.Typing.Budget S.frame (tail u) :=
  ⟨ok 0 ⟨i.mode,.univ 0⟩ rfl,fun j b e => ok (j+1) b e⟩

private theorem skipUnused {I : Invariant} {n : Nat} {mode : YutaUsage.Grant} {x : Expr}
    {d : YutaUsage.D} (prevChain : Chain D I S u n l) (off : d.get 1 = 0) :
    Chain D I (S.put mode x) (Yuta.Metatheory.push d u) (n+1) (skip l) := by
  obtain ⟨P,size,g,ps,s,m,a,f,run,tr,prev⟩ := prevChain
  refine ⟨{ names := .index :: P.names },congrArg Nat.succ size,.absent::g,none::ps,s,m,a,f,?_,tr,prev.fr.given .absent
    (fun _ h => h) (fun _ h => (h off).elim),?_,?_,prev.env.cons .absent,?_,prev.back⟩
  · intro k y hit; exact run _ _ hit
  · rintro (_|j) e
    · cases e
    · exact prev.perm j e
  · rintro (_|j) e
    · cases e
    · intro before after eq paid
      exact prev.last j e (tail before) (tail after) (congrArg tail eq) paid
  · exact shareResult (b := .index) prev.fit rfl (by simp) (x := .absent) .absent (by simp)

/-- Induct on the kernel derivation. The cache exists by completeness
of step, but the execution theorem accepts any valid cached projection. -/
private theorem derive {I : Invariant} (base : I #[] empty noneHeld noneHeld)
    (stable : Stable I) (ready : Yuta.Typing.Ready D.sig) {is : List Item}
    (built : Built D is) (whole : Whole is) :
    Nonempty (Known D (scope is)) ∧ (∃ cs, Stored D is cs) ∧
    ∀ {cs} (saved : Stored D is cs) {u : Uses} {r : List Bool},
      (∀ i, (scope is).names.length ≤ i → u i = 0) →
      Demands r u → Yuta.Typing.Budget (scope is).frame u →
      Chain D I (scope is) u (scope is).names.length (loadModule D is cs saved r) := by
  induction built with
  | nil =>
    refine ⟨⟨.empty⟩,⟨[],.nil⟩,?_⟩
    intro cs saved u r bound _ _
    cases saved
    have no : ∀ i, ¬ used u i := fun i e => e (by rw [bound i (Nat.zero_le _)]; rfl)
    refine ⟨{},rfl,[],[],#[],empty,noneHeld,noneHeld,?_,base,.empty no⟩
    rw [Array.map_empty]; exact fun _ _ hit => hit
  | @cons is i built ok ih =>
    obtain ⟨t,e⟩ := Option.isSome_iff_exists.mp (whole i (List.mem_cons_self ..))
    have w : Whole is := fun _ k => whole _ (List.mem_cons_of_mem _ k)
    have sc : scope (i::is) = (scope is).put i.mode ((scope is).at_ t) := by
      simp only [scope,Scope.add,e]
    obtain ⟨⟨known⟩,⟨codes,stored⟩,prior⟩ := ih w
    refine ⟨?_,?_,?_⟩
    · rw [sc]
      exact ⟨known.put (m := i.mode) (ok.body t e).1 ok.type⟩
    · cases Yuta.Admission.step ready known i true with
      | no bad => exact (bad ok).elim
      | yes _ _ _ _ save => exact ⟨_,.cons stored (save rfl).property⟩
    intro cs saved u r bound demand budget
    cases saved with
    | @cons _ cs _ c tailSaved cert =>
    rw [sc] at budget bound ⊢
    have smaller : ∀ j, (scope is).names.length ≤ j → tail u j = 0 :=
      fun j h => bound (j+1) (Nat.succ_le_succ h)
    obtain ⟨head,rest⟩ := stepBudget (i := i) budget
    have bill : u = Yuta.Metatheory.push (u 0) (tail u) := by funext j; cases j <;> rfl
    simp only [loadModule,Direct.foldEntries]
    by_cases take : (r.headD false && i.mode.live) = true
    · simp only [take,ite_true]
      have live := live_consumes (Bool.and_eq_true _ _ |>.mp take).2
      have cap := cert.reusable ok e (Yuta.Admission.walk ready known t) live
      have both : Yuta.Typing.Budget (scope is).frame (plus c.cost.den (tail u)) :=
        fun j b a => Yuta.Typing.fitsAdd (rest j b a) (cap j b a)
      obtain ⟨ad,gen,orig,_,table,fresh⟩ := cert t e
      have src : ReturnSource t c.returnRoot := by
        unfold EntryCode.returnRoot
        split
        · exact .inr ⟨rfl,fresh.mp (by assumption)⟩
        · exact .inl (orig 0)
      rw [live] at ad
      have prev := prior tailSaved (fun j h => by
        unfold plus
        rw [outsideCost ad j h,smaller j h]
        rfl) (demand.tail.add c) both
      change Chain D I _ u _ (extend (loadModule D is cs tailSaved
        (either (Direct.demand c.cost) r.tail)) i c)
      have eq (l : Loader) : extend l i c = fun k =>
          l (bindContext (fun P => P.names.length) ⟨i.mode,i.ty⟩ t c k) := by
        unfold extend; rw [e]; rfl
      rw [eq]
      exact .put (b := ⟨i.mode,i.ty⟩) (c := c) (width := fun P => P.names.length)
        prev ready stable (fun _ h => h) (ok.body t e).1 ad gen src table head
    · simp only [take,Bool.false_eq_true,ite_false]
      have off : (u 0).get 1 = 0 := by
        apply Classical.byContradiction
        intro paid
        apply take
        rw [headAt,(demand 0).mpr paid,fitsLive head paid]; rfl
      rw [bill]
      exact skipUnused (prior tailSaved smaller demand.tail rest) off


/-- The existing usage vector determines every requested slot. -/
def scopeDemand (S : Scope) (u : Uses) :=
  List.ofFn fun i : Fin S.names.length => Bridge.support u i

theorem scopeDemand_iff (bound : ∀ i, S.names.length ≤ i → u i = 0) (i : Nat) :
    (scopeDemand S u).getD i false = true ↔ used u i := by
  by_cases h : i < S.names.length
  · simp [scopeDemand,List.getD_eq_getElem?_getD,h,Bridge.support,used]
  · simp [scopeDemand,List.getD_eq_getElem?_getD,h,used,bound i (Nat.le_of_not_lt h)]
    rfl

/-- No module, saved entries, demand mask or physical inputs are assumed. -/
theorem chainOfBuilt (ready : Yuta.Typing.Ready D.sig) {is : List Item} (built : Built D is)
    (whole : Whole is) (bound : ∀ i, (scope is).names.length ≤ i → u i = 0)
    (budget : Yuta.Typing.Budget (scope is).frame u) :
    ∃ cs, ∃ saved : Stored D is cs,
      Initialized D (scope is) u (loadModule D is cs saved (scopeDemand (scope is) u)) := by
  obtain ⟨_,⟨cs,saved⟩,run⟩ := derive reachedEmpty reachedStep ready built whole
  exact ⟨cs,saved,run saved bound (scopeDemand_iff bound) budget⟩

variable {kernel : Surface.Kernel}

theorem moduleChain {I : Invariant} (base : I #[] empty noneHeld noneHeld)
    (stable : Stable I) (T : Yuta.Admission.Table D) (m : Yuta.Admission.Module D)
    (whole : Whole m.items) {r : List Bool}
    (bound : ∀ i, m.scope.names.length ≤ i → u i = 0)
    (demand : ∀ i, r.getD i false = true ↔ used u i)
    (budget : Yuta.Typing.Budget m.scope.frame u) :
    Chain D I m.scope u m.scope.names.length (loadModule D m.items m.entries m.stored r) := by
  rw [m.eq] at budget bound ⊢
  exact (derive base stable T.ready m.built whole).2.2 m.stored bound demand budget

theorem module_ok (T : Yuta.Admission.Table D) (m : Yuta.Admission.Module D)
    (whole : Whole m.items) {r : List Bool}
    (bound : ∀ i, m.scope.names.length ≤ i → u i = 0)
    (demand : ∀ i, r.getD i false = true ↔ used u i)
    (budget : Yuta.Typing.Budget m.scope.frame u) :
    Initialized D m.scope u (loadModule D m.items m.entries m.stored r) :=
  moduleChain reachedEmpty reachedStep T m whole bound demand budget

def assembleWith {α : Type} (m : Yuta.Admission.Module D) (roots : List Bool) (build : Scope → α) :
    Loader × (Scope → α) :=
  ((loadModule D m.items m.entries m.stored roots).run,build)

abbrev Assembly := Loader × (Scope → Entry)

def runAssembly (b : Assembly) : Action Result :=
  b.1 fun P => (b.2 P).runAt

def SafeRun (D : Fams) (S : Scope) (t ty : Expr) (u : Uses) (b : Assembly) : Prop :=
  ∃ x z out m a f, Holds D true x (S.at_ t) ∧
    Gives (runAssembly b) (z,out.map pack) ∧ Rep out x z ∧
    Reached out m a f ∧ ∃ P ps s before localPart frame total,
      Resumes b.1 P ps (s.map pack) ∧ Reached s before localPart frame ∧
      IssuedMemory.Permits P S ∧ Layout P ps u s before localPart frame ∧
      Gives ((b.2 P).runAt ps (s.map pack)) (z,out.map pack) ∧
      Transition s before localPart out m total ∧
      Layout ((b.2 P).bind P ⟨.linear,ty⟩)
      (z::ps) (Yuta.Metatheory.push 1 Yuta.Metatheory.zero) out m a f

theorem safeRun (T : Yuta.Admission.Table D) (m : Yuta.Admission.Module D)
    (whole : Whole m.items) (q : Issued D m.scope t) {roots : List Bool}
    (demand : ∀ i, roots.getD i false = true ↔ used q.cost.den i)
    {build : Scope → Entry} (eq : ∀ P, build P = link P q) :
    SafeRun D m.scope t q.ty q.cost.den (assembleWith m roots build) := by
  obtain ⟨P,_,g,ps,s,mem,a,f,run,⟨total,rest,tr,j,r⟩,seed⟩ :=
    module_ok T m whole (outsideCost q.admit) demand q.budget
  obtain ⟨x,p,out,mem',_,own,_,pool',hx,hit,rep,step,j',r',next⟩ :=
    certifiedAt T.ready q seed (mode := .linear) (d := 1) (by decide)
  obtain ⟨all,held,history,split,join⟩ := tr.composeReturn initial j r step j' r'
  rw [idRun] at hx
  rw [show build = _ from funext eq]
  exact ⟨x,p,out,mem',own,pool',hx,run (fun grants => (link grants q).runAt) _ hit,rep,
    ⟨all,held,history,split,join⟩,P,ps,s,mem,a,f,_,run,
    ⟨total,rest,tr,j,r⟩,seed.perm,seed.fit,hit,step,next.fit⟩

def assemble (call : kernel.Call t) :=
  assembleWith kernel.module call.roots (fun P => link P call.issued)

theorem closed (call : kernel.Call t) (whole : Whole kernel.module.items) :
    SafeRun kernel.fams kernel.module.scope (kernel.entry t) call.issued.ty call.issued.cost.den (assemble call) := by
  rw [← call.eq]
  exact safeRun kernel.log.tabled.table.2 kernel.module whole call.issued
    (roots := call.roots) (by rw [call.paid]; exact Direct.demand_iff _)
    (build := fun P => link P call.issued) (fun _ => rfl)

theorem SafeRun.valid {ty : Expr} {b : Assembly} (safe : SafeRun D S t ty u b) :
    (runAssembly b).valid := by
  obtain ⟨_,_,_,_,_,_,_,⟨h,_⟩,_⟩ := safe
  exact h

/-- Include the returned array as well as the pre-trim peaks of every
executed declaration and the final call. No tracing pass or input heap. -/
def runClosed (call : kernel.Call t) (whole : Whole kernel.module.items) : Measured Result :=
  let run := (runAssembly (assemble call)).run (closed call whole).valid
  run.followedBy (.point run.value run.value.2.size)

theorem returned_le_peak (call : kernel.Call t) (whole : Whole kernel.module.items) :
    let r := runClosed call whole
    r.value.2.size ≤ r.peak :=
  Nat.le_max_right _ _

#print axioms closed
end AutoRegion.Joint.Closure.IssuedRun
