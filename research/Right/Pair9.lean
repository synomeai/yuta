import research.Right.Beta9
import Yuta.Surface.ReadPatterns

/-! An actual typed beta step can return a pair of which the first
component has many correct representatives. A pattern binds that component. -/
namespace Right.Pair9
open Surface Surface.Reread Surface.Reread.Judgement UK2 UK3 OneContext.Moves
open Kept3 (s θ live before void outerType callZ)
open Waiting3.Example (N z nm ps branch)
open Flip5 (env yes)
open Beta9 (context initial actual live')

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

def B := Expr.sigma reuse reuse outerType N
def A := Expr.pi .many reuse N B
def nested := Syn.lam {} [.mk {} none "y" none] (branch "Z")
def body := Syn.tuple {} (.mk {} none "" (some nested)) (nm "x")
def slot : Reread.Waiting := ⟨waitName 0,env,(before.more N).toFrame,{},ps,body,A⟩
def after := (before.more N).register env {} ps body A
def alt := Expr.lam .many reuse void yes
def rep := Expr.lam .many reuse N (.pack B alt (.var 0))
def pat := Pat.tuple {} (.var {} "g") (.wild {})
def result : Context := [("g",actual,outerType)]

theorem saved : lambda 64 {} ps body A env before = .ok ((.global slot.name,A),after) := by cbv
theorem forced : reached 64 callZ env after = .ok (.pack B actual z,after.more void) := by cbv
theorem bound : bindPat 65 pat callZ B env after = .ok (some result,after.more void) := by cbv

theorem origin : Origin [] slot := by
  have h : Trail [] [slot] := ((track 64).lambda {} ps body A).ok saved .start
  cases h with | push _ o => exact o

theorem member : El s.fams rep A := by
  have pb : Ty s.fams B :=
    .sigma Beta9.ty fun _ _ _ => by simpa [N,UK2.subst,mapVars] using Kept3.zv.ty
  have ta : Ty s.fams A :=
    .pi Kept3.zv.ty fun _ _ _ => by simpa [B,outerType,N,void,UK2.subst,mapVars] using pb
  have j : El s.fams alt outerType :=
    .lam Beta9.ty fun y sh ey => (Argument4.noArg y sh ey).elim
  refine El.lam ta fun x sh hx => ?_
  simp [B,outerType,N,void,alt,yes,UK2.subst,mapVars,UK3.lift_zero]
  exact El.pack pb j (by simpa [N,UK2.subst,mapVars] using hx)

theorem sameSource : Judgement.Reads context.D [] [] (.lam {} ps body) rep A := by
  apply Judgement.Reads.fn
  intro x sh j
  have ev : Ev (.app rep x) (.pack B alt x) := by
    refine Ev.beta.trans ?_
    simp [B,outerType,N,void,alt,yes,UK2.subst,mapVars,UK3.lift_zero]
    exact .refl _
  rw [show UK2.subst [x] B = B by simp [B,outerType,N,void,UK2.subst,mapVars]]
  refine .compare ?_ (.equal (.compute ev))
  refine .pair (l := nested) rfl ?_ ?_
  · apply Judgement.Reads.fn
    intro y hy ey
    exact (Argument4.noArg y hy ey).elim
  · rw [show UK2.subst [alt] N = N by simp [N,UK2.subst,mapVars]]
    exact .var rfl

theorem expansion : ∃ η, Begin context live' η env after ∧
    Is s (One η) live' z N ∧ Is s (One η) live' callZ B ∧
    η.act callZ = .app rep z ∧ η.act actual = actual := by
  have h := (Begin.back (X := N) initial).begin_ initial
  have liveA : UK3.In live 0 A := ⟨trivial,⟨trivial,trivial⟩,trivial⟩
  have sh : Shut rep := fun σ => by simp [rep,B,outerType,N,void,alt,yes,UK3.up]
  have eq : θ.act A = A := by cbv
  obtain ⟨η,step,r⟩ := h.register (p := {}) (ps := ps) (b := body) liveA origin sh
    (by rw [eq]; exact member) (by rw [eq]; exact sameSource)
  have f : η.glob (waitName 0) = rep := r
  have ex := step.ext
  have dom : η.act N = N := by rw [ex.act (show UK3.In live 0 N from trivial)]; cbv
  have arg : η.act z = z := by rw [ex.act (show UK3.In live 0 z from trivial)]; cbv
  have cod : η.act B = B := by rw [ex.act liveA.2]; cbv
  have act : η.act actual = actual := by rw [ex.act (show UK3.In live 0 actual from ⟨trivial,trivial⟩)]; cbv
  have app : η.act callZ = .app rep z := by
    change η.act (.app (.global (waitName 0)) z) = _
    rw [Reread.SigMap.act,Reread.SigMap.act,f,arg]
  refine ⟨η,step.begin_ h,⟨trivial,trivial,?_⟩,
    ⟨⟨.inr rfl,trivial⟩,⟨⟨trivial,trivial⟩,trivial⟩,?_⟩,app,act⟩
  · intro _ e; cases e; rw [dom,arg]; exact Kept3.zv
  · intro _ e; cases e; rw [app,cod]
    simpa [B,N,outerType,void,UK2.subst,mapVars] using member.app Kept3.zv


theorem varOut {q x a out} (h : Pattern context.D [] q x a out) :
    (q = .var {} "g" → ∃ y t, out = some [("g",y,t)] ∧ Ev x y) ∧
    (q = .wild {} → out = some []) := by
  induction h using Pattern.rec (motive_2 := fun _ _ _ _ _ _ => True) with
  | var => exact ⟨fun e => by cases e; exact ⟨_,_,rfl,.refl _⟩,fun e => by cases e⟩
  | wild => exact ⟨(fun e => by cases e),fun _ => rfl⟩
  | conv eq _ _ ih =>
    refine ⟨fun e => ?_,ih.2⟩
    obtain ⟨y,t,a,b⟩ := ih.1 e
    exact ⟨_,_,a,(eq.sound (fun _ i => by cases i)).trans b⟩
  | _ => first | trivial | (constructor <;> intro e <;> cases e)

theorem leftOut {q x a out} (h : Pattern context.D [] q x a out)
    (shape : q = pat) {g T} (res : out = some [("g",g,T)]) :
    ∃ P y z, Ev x (.pack P y z) ∧ Ev y g := by
  induction h using Pattern.rec (motive_2 := fun _ _ _ _ _ _ => True) with
  | conv eq _ _ ih =>
    obtain ⟨P,y,z,l,r⟩ := ih shape res
    exact ⟨P,y,z,(eq.sound (fun _ i => by cases i)).trans l,r⟩
  | pair _ l r =>
    cases shape
    obtain ⟨_,_,hl,ev⟩ := (varOut l).1 rfl
    rw [hl,(varOut r).2 rfl] at res
    cases res
    exact ⟨_,_,_,.refl _,ev⟩
  | pairMiss => cases res
  | _ => first | trivial | cases shape

theorem apart : ¬ Ev alt actual := by
  intro eq
  refine Beta9.apart (Ev.beta.trans ?_)
  simpa [alt,void,yes,UK2.subst,mapVars] using eq

theorem impossibleBind {a T} : ¬ Pattern context.D [] pat (.app rep z) a
    (some [("g",actual,T)]) := by
  intro h
  obtain ⟨P,y,w,l,r⟩ := leftOut h rfl rfl
  have ev : Ev (.app rep z) (.pack B alt z) := by
    apply Even.of; apply UK3.Star.join; apply UK3.Compute.star (n := 30); cbv
  exact apart ((ev.symm.trans l).ofPack.1.trans r)

theorem notFundamental : ¬ Fundamental context 65 := by
  intro ih
  obtain ⟨η,h,_,call,eq,act⟩ := expansion
  have run := ih.bindPat h pat callZ B call
  unfold Run at run
  rw [bound] at run
  obtain ⟨J,ξ,a,_,read⟩ := run
  change Pattern _ _ _ _ _ (some [("g",ξ.act actual,ξ.act outerType)]) at read
  rw [eq,a.ext.act (show UK3.In live' 0 actual from ⟨trivial,trivial⟩),act] at read
  exact impossibleBind read

#print axioms notFundamental
#print axioms bound
#print axioms sameSource
#print axioms expansion

theorem inputTyped : Judges after.env [] callZ B := by
  have h := (Begin.back (X := N) initial).begin_ initial
  have liveA : UK3.In live 0 A := ⟨trivial,⟨trivial,trivial⟩,trivial⟩
  have made : Made live' env after := (h.here.made.register (p := {}) (ps := ps) (b := body) liveA).2
  have fn : Judges after.env [] (.global slot.name) A := registeredType (f := slot) made (.head _)
  have arg : Judges after.env [] z N := .intro (f := Kept3.n.shape) (row := ⟨[],[]⟩) rfl rfl .nil
  have t := Judges.app fn (x := z) .refl (.cons (by rw [runEmpty]; exact arg) .nil)
  change Judges after.env [] (.app (.global slot.name) z) B
  simpa [A,B,outerType,void,N,UK2.subst,mapVars] using t

theorem path {η} (arg : Is s (One η) live' z N) : Path context env 64 live' η after callZ := by
  rw [Path]
  intro u step _
  have e : settleIn env.w.defs after.facts callZ = .ok callZ := by cbv
  cases e.symm.trans step
  constructor
  · intro key x f depth p i k m X T ty
    cases p with
    | head =>
      have hit : after.waiting.find? (·.name == waitName 0) = some slot := by cbv
      cases hit.symm.trans i
      have norm : settle slot.type env after = .ok (A,after) := by cbv
      cases norm.symm.trans ty
      exact arg
    | app p => cases p
  · intro r d J ξ go _ _
    have eq : goesOn 63 callZ env after = .ok (some (.pack B actual z),after.more void) := by cbv
    cases eq.symm.trans go
    rw [Path]
    intro t q seen
    have norm : settleIn env.w.defs (after.more void).facts (.pack B actual z) =
        .ok (.pack B actual z) := by cbv
    cases norm.symm.trans q
    have clear : Clear (after.more void) (.pack B actual z) := by cbv
    exact (Bool.false_ne_true (clear.symm.trans seen)).elim

theorem both {all K w} (rel : Relates context.D all K w (.app rep z) B) :
    Relates context.D all K w (.pack B actual z) B := by
  have ev : Ev (.app rep z) (.pack B alt z) := by
    apply Even.of; apply UK3.Star.join; apply UK3.Compute.star (n := 30); cbv
  have val := At.conv rel ev.symm (.refl _)
  rcases At.ofSigma val with ⟨rfl,q⟩ | ⟨l,r,rfl,j,k⟩
  · exact .proof q
  · have first : At s Retry6.marks all K l actual outerType := by
      rcases At.ofPi j with ⟨rfl,pr⟩ | ⟨home,ρ,xs,b,rfl⟩
      · exact .proof pr
      · rw [At.eq]
        refine .fn (.refl _) ?_
        intro k m X C eq J n lt w u y sh mem
        exact (Argument4.noArg u sh (mem.conv eq.ofPi.1.symm)).elim
    exact At.pair first (by simpa [N,UK2.subst,mapVars] using k)

theorem semanticBind : MatchAt context.D [] pat (.app rep z) B (some result) := by
  have val : El s.fams actual outerType :=
    .lam Beta9.ty fun _ sh j => (Argument4.noArg _ sh j).elim
  have p : Pattern context.D [] pat (.pack B actual z) B (some result) :=
    .pair (fun _ => ⟨fun σ => by simp [actual,void,z],val⟩) .var .wild
  intro all K w ok rel
  exact p.sound ok (both rel)

#print axioms inputTyped
#print axioms path
#print axioms semanticBind

def localF : View := {env with vars := [("make",.global slot.name,A)]}
def arg := Syn.call {} (nm "make") [nm "Z"]
def src := Syn.bind {} none pat none arg (nm "g")
def Γ : Context := [("make",rep,A)]

theorem runLet : check 80 src outerType localF after = .ok (actual,after.more void) := by cbv

theorem sourceArg : Judgement.Reads context.D [] Γ arg (.app rep z) B := by
  have zRead : Judgement.Reads context.D [] Γ (nm "Z") z N :=
    .ctor (k := "N") (j := 0) (g := Kept3.n) (row := ⟨[],[]⟩)
      (as := []) (us := []) (ix := []) (ys := []) (.bare rfl rfl rfl)
      ⟨rfl,.inl ⟨rfl,rfl⟩⟩ rfl rfl rfl rfl .noFields
  have sub : UK2.subst [z] B = B := by simp [B,outerType,N,void,UK2.subst,mapVars]
  refine .call (.localName (pair := (rep,A)) rfl) (.var rfl) ?_
  refine .cons (.compute (Ev.refl A)) zRead (fun _ => ⟨fun _ => by simp [z],Kept3.zv⟩) ?_
  rw [sub]
  exact .nil

theorem readLet : Semantic context.D [] Γ src actual outerType := by
  have g : Judgement.Reads context.D [] (result ++ Γ) (nm "g") actual outerType := .var rfl
  exact Semantic.bind (fun _ _ => sourceArg.sound) semanticBind (fun _ _ => g.sound)

def make := Meaning.Val.fn "M" [] ["x"] body
def get := Meaning.Val.fn "M" [("x",.con "Z" [])] ["y"] (branch "Z")

theorem evalLet : Meaning.evalAt Waiting3.Example.mods 32 "M" [("make",make)] src =
    some get := by cbv

theorem validLet (K : Nat) :
    At s Retry6.marks Waiting3.Example.mods K get actual outerType := by
  have globals : ∀ n, Globals context.D Waiting3.Example.mods "M" n := by
    rintro n x t a ⟨f,⟨_,_,_,_,_,i,_⟩,_⟩
    cases i
  have valid : TrueAt [] := fun _ i => by cases i
  have env : Values context.D Waiting3.Example.mods (K + cost 32) [("make",make)] Γ := by
    refine .cons ?_ .nil
    exact sameSource.sound (N := 1) valid (globals _) .nil rfl
  exact readLet _ "M" valid (globals _) env evalLet

#print axioms runLet
#print axioms readLet
#print axioms validLet

/-- The successful registration uses the deferred rule without first
choosing rep. The inner request is local to the trial. -/
def xParam := Surface.Param.mk {} none "x" none

theorem asked : trial 63 {} xParam [] body before N B env (before.more N) =
    .error (.open_ (.global (freshName before.next)) N []) := by cbv

theorem delayed : Deferred context live θ env before {} xParam [] body A
    (lambda 64 {} ps body A env before) := by
  have tyA : IsTy s (One θ) live A := ⟨⟨trivial,⟨trivial,trivial⟩,trivial⟩,by
    rintro _ rfl
    rw [show θ.act A = A by cbv]
    exact member.ty⟩
  refine fundamentalLambda (n := 63) (z := xParam) initial tyA ?_
  intro k m X C ty
  have norm : settle A env before = .ok (A,before) := by cbv
  cases norm.symm.trans ty
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro t a d ok
    cases asked.symm.trans ok
  · intro u a ws op
    cases asked.symm.trans op
    exact ⟨_,_,.refl _ _,.inr rfl⟩
  · intro t a d ok
    cases asked.symm.trans ok

#print axioms delayed
end Right.Pair9
