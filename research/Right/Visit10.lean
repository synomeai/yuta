import research.Right.Input9
import research.Right.Retry9

/-! A local function satisfying Here can inspect an argument in a
subterm discarded by Ev. This is a test of the statement of VisitsRead,
not a declaration in a kernel-checked program. -/
namespace Right.Visit10
open Surface Surface.Reread Surface.Reread.Judgement UK2 UK3 OneContext.Moves
open Kept3 (s θ live before void outerType)
open Waiting3.Example (z nm ps N mods)
open Flip5 (env yes)
open Retry6 (marks)

set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

def H := Expr.pi .many reuse outerType N
def hide (r : Expr) := Expr.elim "One" [[]] (.lam .many reuse N N) [z] r
def h := Expr.lam .many reuse outerType (hide (.app (.var 0) z))
def v := {env with vars := [("h",h,H)]}
def call := Syn.call {} (nm "h") [Argument4.closedFn]
def tailCall := Syn.call {} (.lam {} ps (nm "x")) [nm "Z"]
def body := Syn.bind {} none (.ctor {} "Z" []) none call tailCall
def slot : Reread.Waiting := ⟨waitName 0,v,(before.more void).toFrame,{},ps,Argument4.bodyE,outerType⟩
def task := sameBody {} "test" body N yes

theorem hidden (r : Expr) : Ev (hide r) z := by
  simp only [Ev,hide,OneContext.Many.erase,List.map_cons,List.map_nil]
  exact Even.drop (.drop rfl .bare (.same _))

theorem returns (u : Expr) : Ev (.app h u) z := by
  refine Ev.beta.trans ?_
  simpa [hide,N,z,UK2.subst,mapVars,UK3.lift_zero] using hidden (.app u z)

theorem member : El s.fams h H := by
  have ty : Ty s.fams H :=
    .pi Beta9.ty fun _ _ _ => by simpa [N,UK2.subst,mapVars] using Kept3.zv.ty
  refine .lam ty fun u _ _ => ?_
  simpa [hide,N,z,UK2.subst,mapVars,UK3.lift_zero] using Kept3.zv.even (hidden (.app u z)).symm

theorem here : Here s marks live θ v before := by
  have init := Beta9.initial.toStage.here
  apply init.within (vars := [("h",h,H)])
  intro x i
  cases List.mem_singleton.mp i
  refine ⟨?_,?_,fun η eq => ?_⟩
  · change UK3.In live 0 h
    repeat' first | constructor! | trivial | decide
  · exact ⟨⟨trivial,trivial⟩,trivial⟩
  · cases eq
    change El s.fams (θ.act h) (θ.act H)
    rw [show θ.act h = h by cbv, show θ.act H = H by cbv]
    exact member

theorem stop : check deep body N v before = .error (.never [slot]) := by cbv
theorem covered : task v before = .error (.never [slot]) := by cbv
theorem accepted : everywhere 256 task v before = .ok ((),before) := by cbv

-- The immediate call of an unannotated lambda in the continuation
-- cannot synthesize a type. Thus Rests.done holds for every view.
private theorem noReturn (n : Nat) (v : View) (a : Expr) {c r d}
    (ok : Reread.check (n+4) body a v c = .ok (r,d)) : False := by
  rw [Reread.check] at ok
  obtain ⟨_,_,ok,_⟩ := runBind.mp ok
  rw [body,Reread.term] at ok
  obtain ⟨⟨t,a⟩,_,_,ok⟩ := runBind.mp ok
  obtain ⟨o,_,_,ok⟩ := runBind.mp ok
  cases o with
  | none => cases ok
  | some vars =>
    change term _ tailCall _ _ _ = _ at ok
    rw [tailCall,Reread.term] at ok
    obtain ⟨_,_,ok,_⟩ := runBind.mp ok
    rw [Reread.term] at ok
    cases ok
    all_goals simp

theorem restsAny (v : View) (a : Expr) : Rests s v body a :=
  ⟨fun _ _ _ _ ok => (noReturn (deep-4) v a ok).elim⟩

theorem rests : Rests s v body N := restsAny _ _

theorem notVisits : ¬ VisitsRead s marks := by
  intro read
  have target : IsTy s (One θ) live N := ⟨trivial,fun _ eq => by cases eq; rw [show θ.act N = N by cbv]; exact Kept3.zv.ty⟩
  have post := read (t := yes) (p := {}) (name := "test") here rfl target trivial rests
    (by rintro _ _ ⟨_,_,_,_,_,i,_⟩; cases i) (.initial here rfl) (.never covered)
  unfold CheckedVisit at post
  rw [stop] at post
  exact DeadEnd.absurd Kept3.declared rfl post

def ignore := Meaning.Val.fn "M" [] ["unused"] (nm "Z")
def ρ := [("h",ignore)]
theorem eval : Meaning.evalAt mods 10 "M" ρ body = some (.con "Z" []) := by cbv

theorem corresponds (K : Nat) : At s marks mods K ignore h H := by
  rw [At.eq]
  refine .fn (.refl _) ?_
  intro k m X B e J n _ w u r _ _ _ run
  have eq := (e.ofPi.2.inst (.refl u)).symm
  rw [show UK2.subst [u] N = N by simp [N,UK2.subst,mapVars]] at eq
  have zero : At s marks mods J (.con "Z" []) z N :=
    .con (k := "N") (j := 0) (g := Kept3.n) (r := ⟨[],[]⟩) (as := []) (as' := [])
      (ix := []) (ys := []) ⟨rfl,.inl ⟨rfl,rfl⟩⟩ rfl rfl rfl .nil rfl
  match n with
  | 0 => cases run
  | 1 => cases run
  | n+2 =>
    change some (Meaning.Val.con "Z" []) = some r at run
    cases run
    exact zero.conv (returns u) eq

theorem seen (K : Nat) : Sees s marks mods "M" K θ v ρ := by
  refine ⟨.cons ?_ .nil,?_⟩
  · rw [show θ.act h = h by cbv, show θ.act H = H by cbv]
    exact corresponds _
  · rintro _ _ ⟨_,_,_,_,_,i,_⟩; cases i

theorem notBodies : ¬ BodyRule s marks mods (Rests s) := by
  intro rule
  have target : IsTy s (One θ) live N :=
    ⟨trivial,fun _ eq => by cases eq; rw [show θ.act N = N by cbv]; exact Kept3.zv.ty⟩
  have bad := rule (p := {}) (name := "test") (K := 0) (t := yes)
    here rfl target trivial accepted rests (seen _) eval
  rw [show θ.act N = N by cbv, show θ.act yes = yes by cbv] at bad
  obtain ⟨name,e,m⟩ := Retry6.constructorName (i := 1) bad
  cases e
  simp [marks] at m

#print axioms here
#print axioms rests
#print axioms accepted
#print axioms notBodies
#print axioms notVisits
end Right.Visit10
