import Unique
import Bare

/-! One sufficient static instance of the general closure theorem.
The only permitted new reuse field holds a freshly constructed data leaf.
Its sites may be in any block, including recursive branches. -/
namespace Arena.ShapeCut
open Yuta.Memory Yuta.Memory.Model Arena.Flow Arena.Live Arena.Pop Arena.Uniqueness
open Instructions (plain)
open YutaUsage (Grant)
variable {a : History} {p : Program} {w : World} {share : Nat → Prop}
  {c d e : Config} {bs : Blocks} {xs : List Slot} {ops : List Op} {b : Bool}
  {i : Nat} {sig : Param.Sig}

def leafOp : Op → Bool
  | .intro _ _ [] => true
  | _ => false

def wrap : Op → Bool
  | .pack m .index => m == reuse
  | _ => false

def scan : Bool → List Op → Bool
  | _,[] => true
  | prev,op::rest => (plain op || (prev && wrap op)) && scan (leafOp op) rest

def check (p : Program) := scan false p.entry && p.blocks.all (scan false)

def Leaf (a : History) (i : Nat) := ∃ key tag, a[i]? = some (.node key tag,[])
def Top (a : History) (xs : List Slot) := ∀ m i tail, xs = ⟨m,.ptr i⟩::tail → Leaf a i
def Good (a : History) (xs : List Slot) := SlotsOK (Leaf a) xs

structure Inv (a : History) (c : Config) : Prop where
  code : ∃ b, scan b c.code = true ∧ (b = true → Top a c.stack)
  stack : Good a c.stack
  rows : ∀ (i : Nat) (k : Kind) fs, c.history[i]? = some (k,fs) → Bare.ParamOK k ∧ Good a fs

theorem join {tail} (first : scan b ops = true) (second : scan false tail = true) :
    scan b (ops ++ tail) = true := by
  induction ops generalizing b with
  | nil => cases tail <;> simp [scan] at * <;> grind
  | cons op ops ih =>
    simp only [scan,Bool.and_eq_true,List.cons_append] at first ⊢
    exact ⟨first.1,ih first.2⟩

@[simp] theorem cons {m v} :
    Good a (⟨m,v⟩::xs) ↔ (m = reuse → ∀ i, v = .ptr i → Leaf a i) ∧ Good a xs := by
  simp [Good,SlotsOK,Allows]
@[simp] theorem append {ys} :
    Good a (xs ++ ys) ↔ Good a xs ∧ Good a ys := by
  simp [Good,SlotsOK,or_imp,forall_and]

theorem painted {ms : List Grant} (ok : ms.all (· != reuse) = true) :
    Good a (paint (ms.filter Grant.live) xs) := by
  generalize eq : ms.filter Grant.live = ls
  have h : ∀ m ∈ ls, m ≠ reuse := by
    subst ls; exact fun m mem => by simpa using List.all_eq_true.mp ok m (List.mem_filter.mp mem).1
  clear eq
  induction ls generalizing xs with
  | nil => simp [paint,Good,SlotsOK]
  | cons m ms ih =>
    cases xs with
    | nil => simp [paint,Good,SlotsOK]
    | cons x xs =>
      exact cons.mpr ⟨fun eq => (h m (by simp) eq).elim,ih (fun l mem => h l (.tail _ mem))⟩

theorem built {op k ms tail} (build : Build op k ms)
    (test : plain op = true ∨ b = true ∧ wrap op = true)
    (top : b = true → Top a (xs ++ tail)) :
    Bare.ParamOK k ∧ Good a (paint (ms.filter Grant.live) xs) := by
  rcases test with ok|⟨yes,special⟩
  · cases build <;> simp [plain,Bare.ParamOK] at ok ⊢
    all_goals first | exact ⟨ok.1,painted (by simpa using ok.2)⟩ | apply painted; simpa using ok
  · cases build <;> try contradiction
    rename_i l r
    cases r <;> simp [wrap] at special
    subst l
    refine ⟨trivial,?_⟩
    cases xs with
    | nil => simp [Good,SlotsOK,paint]
    | cons x xs =>
      change Good a [⟨reuse,x.val⟩]
      exact cons.mpr ⟨fun _ i eq => top yes x.mode i (xs ++ tail) (by simp [← eq]),by simp [Good,SlotsOK]⟩


theorem advanceInv (blocks : bs.all (scan false) = true)
    (r : Rule bs c d) (pre : d.history <+: a) (ok : Inv a c) : Inv a d := by
  obtain ⟨⟨b,code,top⟩,st,hist⟩ := ok
  have body : ∀ (i : Nat) (ops : List Op), bs[i]? = some ops → scan false ops = true :=
    fun _ _ e => List.all_eq_true.mp blocks _ (List.mem_of_getElem? e)
  cases r with
  | @new op k ms args h tail ops build len _ =>
    simp only [scan,Bool.and_eq_true,Bool.or_eq_true] at code
    have fields := built build code.1 top
    refine ⟨⟨_,code.2,?_⟩,?_,?_⟩
    · intro leaf m i rest eq
      simp at eq
      obtain ⟨⟨_,rfl⟩,_⟩ := eq
      cases build <;> try contradiction
      cases ms <;> try contradiction
      rename_i key tag
      exact ⟨key,tag,Flow.atPrefix pre (by simp [paint])⟩
    · simp [linear,reuse] at st ⊢; exact st.2
    · intro i k fs hit
      dsimp only at hit
      by_cases lt : i < h.length
      · rw [List.getElem?_append_left lt] at hit
        exact hist _ _ _ hit
      rw [List.getElem?_append_right (by omega)] at hit
      generalize i - h.length = z at hit
      cases z <;> simp at hit
      obtain ⟨rfl,rfl⟩ := hit
      exact fields
  | openBox hit use =>
    obtain ⟨pk,fs⟩ := hist _ _ _ hit
    cases use <;> simp only [scan,Bool.and_eq_true] at code <;>
      refine ⟨⟨false,?_,by simp⟩,?_,hist⟩
    all_goals first
      | exact code.2
      | exact join (body _ _ (by assumption)) code.2
      | simp [Bare.ParamOK,linear,reuse] at pk st ⊢ <;> grind
  | swap =>
    simp only [scan,Bool.and_eq_true] at code
    refine ⟨⟨false,code.2,by simp⟩,?_,hist⟩
    simp [Good,SlotsOK] at st ⊢; grind
  | _ =>
    simp only [scan,Bool.and_eq_true] at code
    refine ⟨⟨false,code.2,by simp⟩,?_,hist⟩
    simp [plain,wrap,linear,reuse] at code st ⊢ <;> grind


theorem onlyLeaves (ok : check p = true)
    (q : Path share p.blocks (start p) ⟨a,[⟨linear,v⟩],[]⟩) :
    ∀ i, Exposed p a i → Leaf a i := by
  obtain ⟨entry,blocks⟩ := Bool.and_eq_true _ _ |>.mp ok
  have build : ∀ {x y}, Path share p.blocks x y → y.history = a → Inv a x →
      Path (Leaf a) p.blocks x y := by
    intro x y tr
    induction tr with
    | nil => intros; exact .nil
    | cons r _ tail ih =>
      intro eq valid
      have next := advanceInv blocks r (eq ▸ tail.grows) valid
      exact .cons r next.stack (ih eq next)
  have result := build q rfl ⟨⟨false,entry,by simp⟩,by simp [Good,SlotsOK,start],by simp [start]⟩
  intro i h
  refine least (S := Leaf a) ?_ ?_ h
  · rintro j ⟨c,tr,m⟩
    exact atPrefixSlots result rfl (by simp [SlotsOK,start]) tr _ m rfl _ rfl
  · rintro j k ⟨key,tag,hit⟩ ⟨kind,fs,eq,ptr⟩
    cases Option.some.inj (eq.symm.trans hit)
    contradiction

theorem noRoots (h : Instructions.plainProgram p = true) (i : Nat) :
    ¬ Exposed p a i := by
  intro ex
  refine least (S := fun _ => False) ?_ (fun _ _ z _ => z) ex
  rintro j ⟨c,tr,mem⟩
  exact Instructions.noReuseRoot h tr _ mem rfl

-- Two program constants. No address or creation time is tested.
def plan (p : Program) := (check p,Instructions.plainProgram p)
def direct (sig : Param.Sig) (proved : Bool × Bool) : Op → Bool
  | .app | .split .. => proved.1
  | .elim key _ => proved.2 || exclusive sig key
  | _ => false

def cut (sig : Param.Sig) (proved : Bool × Bool) : Cut :=
  Live.headCut (fun _ => direct sig proved)

-- Without extra information this is exactly the family-based policy.
theorem fallback (sig : Param.Sig) : cut sig (false,false) = Live.retire sig := by
  rw [Live.retire_eq]
  unfold cut
  apply congrArg Live.headCut
  funext i op
  cases op <;> rfl

theorem notLeaf {op ops m tail} (r : Rule bs c d) (pre : d.history <+: a)
    (code : c.code = op::ops) (stack : c.stack = ⟨m,.ptr i⟩::tail)
    (kind : op = .app ∨ ∃ l r, op = .split l r) : ¬ Leaf a i := by
  rintro ⟨key,tag,leaf⟩
  cases r with
  | new build _ _ => cases build <;> simp at code <;> grind
  | openBox hit use =>
    have eq := Flow.atPrefix pre hit
    cases use <;> simp at code stack <;> grind
  | _ => simp at code <;> grind

theorem spent {terms ty op ops m tail f v}
    (typed : TypedWorld sig w terms ty) (rec : Records (shareAt sig ty) p w a)
    (q : Path (shareAt sig ty) p.blocks (start p) ⟨a,[⟨linear,v⟩],[]⟩)
    (r : Rule p.blocks c d) (pre : d.history <+: a) (code : c.code = op::ops)
    (stack : c.stack = ⟨m,.ptr i⟩::tail) (yes : direct sig (plan p) op = true) :
    i ∈ spend (Exposed p a) f c := by
  have priv : ¬ Exposed p a i := by
    intro sh
    cases op <;> simp [direct,plan] at yes
    · exact notLeaf r pre code stack (.inl rfl) (onlyLeaves yes q i sh)
    · exact notLeaf r pre code stack (.inr ⟨_,_,rfl⟩) (onlyLeaves yes q i sh)
    · obtain ⟨j,fs,hit⟩ := Live.elimShape r code stack
      rcases yes with none | key
      · exact noRoots none i sh
      · exact fromFamily typed rec (Flow.atPrefix pre hit) key (minimal rec q sh)
  cases op <;> simp [direct,plan] at yes <;> simp [spend,code,stack,token,priv]

theorem permit {terms ty f v}
    (typed : TypedWorld sig w terms ty) (rec : Records (shareAt sig ty) p w a)
    (q : Path (shareAt sig ty) p.blocks (start p) ⟨a,[⟨linear,v⟩],[]⟩)
    (law : Law (Exposed p a) a f) :
    PermittedCut (cut sig (plan p)) p.blocks (Exposed p a) f a :=
  Live.permitHead law (fun r pre code stack yes => spent typed rec q r pre code stack yes)

theorem checked {d t ty r} (gen : Prepared d t ty r) :
    CorrectUsing (cut d.fams.sig (plan r.lower.program)) d t r := by
  apply checkedUsing gen
  rintro a v ord ⟨world,terms,τ,typed,rec,path⟩
  obtain ⟨f,law⟩ := derive ord (records rec)
  exact ⟨_,f,law,Uniqueness.path path.trace .nil,permit typed rec path law⟩

def execute (d : Surface.Kernel) (t ty : UK2.Expr) (n : Nat) (passes := 1) :
    Option (Store × Value) :=
  Live.runUsing (fun r => cut d.fams.sig (plan r.lower.program)) d t ty n passes

theorem success {d t ty n passes s v} (hit : ShapeCut.execute d t ty n passes = some (s,v)) :
    OwnedStore s ∧ ∃ r w nf, Residual.compile d t ty passes = some r ∧
      ResultOf d.fams.sig r.lower.program s v w ∧
      UK3.Star (Generate.Entry d t) w ∧ UK3.Star w nf ∧
      (∃ k, ∀ m ≥ k, UK2.computeAt m (Generate.Entry d t) = .ok nf) :=
  Live.successUsing (policy := fun r => cut d.fams.sig (plan r.lower.program)) (fun g => ShapeCut.checked g) hit

theorem terminates (d : Surface.Kernel) (t ty : UK2.Expr) (passes : Nat) :
    (∃ s v n, ∀ m ≥ n, ShapeCut.execute d t ty m passes = some (s,v)) ↔
      OneContext.Whole d.module.items ∧ d.accepts t ty = true :=
  Live.terminatesUsing (policy := fun r => cut d.fams.sig (plan r.lower.program)) (fun g => ShapeCut.checked g) passes

#print axioms terminates
#print axioms onlyLeaves
#print axioms spent
#print axioms success
end Arena.ShapeCut
