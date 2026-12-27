import Yuta.Surface.FromRuns

/-! One postcondition for a read, including both kinds of interruption.
The language and the source variables of the outer comparison stay fixed. -/
namespace Surface.Reread.Judgement
open UK2 UK3
open OneContext.Moves (Shut El Ev Ty Vals)
open Derivation (atSplit)

structure Scope where
  D : Language
  Φ : Facts
  root : View

/-- A slot records a source closure. The representative may vary, but the
same expansion acts on the capture, the function type and all later uses. -/
structure Represents (S : Scope) (θ : SigMap) (f : Waiting) : Prop where
  member : El S.D.sig.fams (θ.glob f.name) (θ.act f.type)
  source : Reads S.D S.Φ (inputs θ f.view.vars) (.lam f.pos f.params f.body)
    (θ.glob f.name) (θ.act f.type)

def Earlier (ws : Table) (k : String) := ∀ i, k = waitName i → i < ws.length

inductive Expansion (S : Scope) (θ : SigMap) : Table → Prop where
  | nil : Expansion S θ []
  | push {ws f} : Expansion S θ ws → Origin ws f →
      In (Earlier ws) 0 f.type →
      (∀ a ∈ f.view.vars, In (Earlier ws) 0 a.2.1 ∧ In (Earlier ws) 0 a.2.2) →
      f.view = {S.root with vars := f.view.vars} →
      Represents S θ f → Expansion S θ (f::ws)

structure Stage (S : Scope) (L : String → Prop) (θ : SigMap) (c : Case) : Prop where
  here : Here S.D.sig S.D.marks L θ S.root c
  valid : TrueAt S.Φ
  table : Expansion S θ c.waiting
  names : ∀ x f, Names S.root x f → (x == "refl") = false ∧
    S.D.names x (θ.act (.global f.key)) (θ.act f.ty)

structure Begin (S : Scope) (L : String → Prop) (θ : SigMap) (v : View) (c : Case)
    : Prop extends Stage S L θ c where
  view : v = {S.root with vars := v.vars}
  vars : Vars S.D.sig (One θ) L v.vars

structure Advance (S : Scope) (L : String → Prop) (θ : SigMap) (c : Case)
    (J : String → Prop) (η : SigMap) (d : Case) : Prop where
  grow : Grow L c J d
  ext : Ext L θ η
  stage : Stage S J η d

abbrev Post (α : Type) := (String → Prop) → SigMap → α → Prop

def Outcome {α : Type} (S : Scope) (L : String → Prop) (θ : SigMap)
    (c : Case) (P : Post α) : Except Stop (α × Case) → Prop
  | .ok (r,d) => ∃ J η, Advance S L θ c J η d ∧ P J η r
  | .error (.open_ u b _) => TypedRequest S.D.sig S.D.marks S.root L θ c u b
  | .error (.never _) => DeadEnd S.D.sig S.root
  | .error _ => True

def Run {α : Type} (S : Scope) (L : String → Prop) (θ : SigMap)
    (v : View) (c : Case) (x : R α) (P : Post α) := Outcome S L θ c P (x v c)

abbrev Pair := Expr × Expr
def Value (S : Scope) (Γ : Context) (e : Syn) : Post Pair := fun J η r =>
  Is S.D.sig (One η) J r.1 r.2 ∧ Reads S.D S.Φ Γ e (η.act r.1) (η.act r.2)

def Spine (S : Scope) (Γ : Context) (g A : Expr) (xs : List Syn) : Post Pair :=
  fun J η r => Is S.D.sig (One η) J r.1 r.2 ∧ Args S.D S.Φ Γ g A xs (η.act r.1) (η.act r.2)

def Selected (S : Scope) (Γ : Context) (x : String) (xs : List Syn) : Post Pair :=
  fun J η r => ∃ t a, S.D.names x t a ∧ Spine S Γ t a xs J η r

def CheckedBody (S : Scope) (Γ : Context) (e : Syn) (A : Expr) : Post Expr :=
  fun J η t => Is S.D.sig (One η) J t A ∧ Reads S.D S.Φ Γ e (η.act t) (η.act A)

def resume (p : Pos) (ps : List Surface.Param) (b : Syn) :=
  if ps.isEmpty then b else Syn.lam p ps b

def LambdaResult (S : Scope) (Γ : Context) (p : Pos) (ps : List Surface.Param) (b : Syn)
    (A : Expr) : Post Pair := fun J η r =>
  r.2 = A ∧ Value S Γ (resume p ps b) J η r

def Residual (S : Scope) (θ : SigMap) (f : Waiting) (x X B : Expr) : Post Expr :=
  fun J η r => ∃ z zs, f.params = z::zs ∧
    CheckedBody S ((nameOf z,θ.act x,θ.act X)::inputs θ f.view.vars)
      (resume f.pos zs f.body) (UK2.subst [x] B) J η r

def TypeResult (S : Scope) (Γ : Context) (e : Syn) : Post Expr :=
  fun J η a => IsTy S.D.sig (One η) J a ∧ Types S.D S.Φ Γ e (η.act a)

def Binds (S : Scope) (p : Pat) (t a : Expr) : Post (Option Context) := fun J η r =>
  (∀ Γ, r = some Γ → Vars S.D.sig (One η) J Γ) ∧
    Pattern S.D S.Φ p t a (r.map (inputs η))

abbrev Begins (S : Scope) (P : (String → Prop) → SigMap → View → Case → Prop) :=
  ∀ {L θ v c}, Begin S L θ v c → P L θ v c

/-- Only the redex at the hole of the elimination context consumes an argument. -/
def Focused (S : Scope) (L : String → Prop) (θ : SigMap) (v : View) (c : Case) (t : Expr) :=
  ∀ {key x f depth}, Focus key x depth t → c.waiting.find? (·.name == key) = some f →
    ∀ {k m X B}, settle f.type v c = .ok (.pi k m X B,c) → Is S.D.sig (One θ) L x X

/-- The redex and its source residual. For a functional result we can
observe applications of both; their syntax need not be convertible. -/
def Redex (S : Scope) (L : String → Prop) (θ : SigMap) (v : View) (c : Case)
    (t : Expr) (J : String → Prop) (η : SigMap) (r : Expr) :=
  ∃ C, ∃ f : Waiting, ∃ x y k m X B, Derivation.Plug C ∧ t = C (.app (.global f.name) x) ∧
    r = C y ∧ f ∈ c.waiting ∧ settle f.type v c = .ok (.pi k m X B,c) ∧
    Is S.D.sig (One θ) L x X ∧ Residual S θ f x X B J η y

/-- The domain condition for the next call is needed only after a
successful head step. There is no equation between function terms here. -/
def Path (S : Scope) (v : View) :
    Nat → (String → Prop) → SigMap → Case → Expr → Prop
  | 0,_,_,_,_ => True
  | n+1,L,θ,c,t => ∀ u, settleIn v.w.defs c.facts t = .ok u →
      UK3.mentions (c.waiting.map (·.name)).contains u = true →
      Focused S L θ v c u ∧ ∀ r d J η, goesOn n u v c = .ok (some r,d) →
        Advance S L θ c J η d → Redex S L θ v c u J η r → Path S v n J η d r

inductive Reduction (S : Scope) (v : View) :
    (String → Prop) → SigMap → Case → Expr → (String → Prop) → SigMap → Expr → Prop where
  | done : Agree θ t u → Ext L θ η → (∀ k, L k → J k) → Reduction S v L θ c t J η u
  | step : Agree θ t u → Redex S L θ v c u J η r → Advance S L θ c J η d →
      Reduction S v J η d r K ξ z → Reduction S v L θ c t K ξ z

def CalledRule (S : Scope) (n : Nat) := Begins S fun L θ v c => ∀ f x k m X B, f ∈ c.waiting →
    settle f.type v c = .ok (.pi k m X B,c) → Is S.D.sig (One θ) L x X →
    Run S L θ v c (called n f x) (Residual S θ f x X B)

def LambdaRule (S : Scope) (n : Nat) := Begins S fun L θ v c => ∀ p ps b A, IsTy S.D.sig (One θ) L A →
    Run S L θ v c (lambda n p ps b A) (LambdaResult S (inputs θ v.vars) p ps b A)

def TermRule (S : Scope) (n : Nat) := Begins S fun L θ v c => ∀ e want, Wants S.D.sig (One θ) L want →
    Run S L θ v c (term n e want) (Value S (inputs θ v.vars) e)

def CheckRule (S : Scope) (n : Nat) := Begins S fun L θ v c => ∀ e a, IsTy S.D.sig (One θ) L a →
    Run S L θ v c (check n e a) (CheckedBody S (inputs θ v.vars) e a)

def ApplyRule (S : Scope) (n : Nat) := Begins S fun L θ v c => ∀ p g a xs, Is S.D.sig (One θ) L g a →
    Run S L θ v c (apply n p g a xs) (Spine S (inputs θ v.vars) (θ.act g) (θ.act a) xs)

def GoesOnRule (S : Scope) (n : Nat) := Begins S fun L θ v c => ∀ x, Focused S L θ v c x →
    Run S L θ v c (goesOn n x) fun J η r => ∀ y, r = some y → Redex S L θ v c x J η y

def ReachedRule (S : Scope) (n : Nat) := Begins S fun L θ v c => ∀ x, Path S v n L θ c x →
    Run S L θ v c (reached n x) (Reduction S v L θ c x)

/-- Candidate joint statement, checked before the induction. Pair9 refutes
its exact pattern postcondition. The step lemmas use individual child
hypotheses and do not assume this conjunction. -/
structure Fundamental (S : Scope) (n : Nat) : Prop where
  called : CalledRule S n
  lambda : LambdaRule S n
  function : Begins S fun L θ v c => ∀ p x ts xs want,
    Run S L θ v c (function n p x ts xs want) (Selected S (inputs θ v.vars) x xs)
  term : TermRule S n
  check : CheckRule S n
  apply : ApplyRule S n
  type : Begins S fun L θ v c => ∀ e,
    Run S L θ v c (type n e) (TypeResult S (inputs θ v.vars) e)
  written : Begins S fun L θ v c => ∀ e,
    Run S L θ v c (written n e) (TypeResult S (inputs θ v.vars) e)
  family_ : Begins S fun L θ v c => ∀ p r xs,
    Run S L θ v c (family_ n p r xs) fun J η a => IsTy S.D.sig (One η) J a ∧
      ∀ head, Reference head → Types S.D S.Φ (inputs θ v.vars) (.call p head xs) (η.act a)
  indices : Begins S fun L θ v c => ∀ p as xs done,
    IsTele S.D.sig (One θ) L done.reverse (as.map Binder.index) →
    Run S L θ v c (indices n p as xs done) fun J η r => Ins J 0 r ∧ ∃ more : List Expr,
      r = done ++ more ∧ Indices S.D S.Φ (inputs θ v.vars) xs (done.reverse.map θ.act)
        ((as.map Binder.index).map θ.binder) (more.map η.act) ∧
      Vals S.D.sig.fams (done.reverse.map θ.act) ((as.map Binder.index).map θ.binder) (more.map η.act)
  params : Begins S fun L θ v c => ∀ ps law once out seen,
    (Begins S fun J η u d => ∀ ys, Run S J η u d (out ys) fun K ξ a => IsTy S.D.sig (One ξ) K a) →
    Run S L θ v c (params n ps law once out seen) fun J η a => IsTy S.D.sig (One η) J a
  build : Begins S fun L θ v c => ∀ p x xs want, Wants S.D.sig (One θ) L want →
    Run S L θ v c (build n p x xs want) fun J η r => Is S.D.sig (One η) J r.1 r.2 ∧
      ∀ e, Constructor (inputs θ v.vars) x e xs → Value S (inputs θ v.vars) e J η r
  buildIn : Begins S fun L θ v c => ∀ p x xs i, i ∈ v.w.insts →
    Run S L θ v c (buildIn n p x xs i) fun J η r => Is S.D.sig (One η) J r.1 r.2 ∧
      ∀ e, Constructor (inputs θ v.vars) x e xs → Value S (inputs θ v.vars) e J η r
  fields : Begins S fun L θ v c => ∀ k (fs : List Field) (xs : List Syn) seen, fs.length = xs.length →
    IsTele S.D.sig (One θ) L seen (fs.map (Field.binding k)) →
    Run S L θ v c (fields n k fs xs seen) fun J η r => Ins J 0 r ∧ ∃ more : List Expr,
      r = more.reverse ++ seen ∧ Fields S.D S.Φ (inputs θ v.vars) xs (seen.map θ.act)
        ((fs.map (Field.binding k)).map θ.binder) (more.map η.act) ∧
      Vals S.D.sig.fams (seen.map θ.act) ((fs.map (Field.binding k)).map θ.binder) (more.map η.act)
  arms : Begins S fun L θ v c => ∀ p same x a split want alts, Vars S.D.sig (One θ) L same →
    Is S.D.sig (One θ) L x a → Wants S.D.sig (One θ) L want →
    Run S L θ v c (armsOf n p same x a split want alts) fun J η r =>
      ∃ Δ b, Arm S.D S.Φ (θ.act x) (θ.act a) alts Δ b ∧
        Value S (Δ ++ inputs θ same ++ inputs θ v.vars) b J η r
  bindPat : Begins S fun L θ v c => ∀ q x a, Is S.D.sig (One θ) L x a →
    Run S L θ v c (bindPat n q x a) (Binds S q (θ.act x) (θ.act a))
  bindAll : Begins S fun L θ v c => ∀ k (qs : List Pat) (xs : List Expr) (fs : List Field) seen, qs.length = xs.length → xs.length = fs.length →
    IsTele S.D.sig (One θ) L seen (fs.map (Field.binding k)) →
    AreVals S.D.sig (One θ) L seen (fs.map (Field.binding k)) xs →
    Run S L θ v c (bindAll n k qs xs fs seen) fun J η r =>
      (∀ Γ, r = some Γ → Vars S.D.sig (One η) J Γ) ∧ Patterns S.D S.Φ qs
        (xs.map θ.act) (seen.map θ.act) ((fs.map (Field.binding k)).map θ.binder) (r.map (inputs η))
  goesOn : GoesOnRule S n
  reached : ReachedRule S n

end Surface.Reread.Judgement
