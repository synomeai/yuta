import research.Right.Retry6
import Yuta.Surface.Capture
import Tests.SourceMeaning
open Surface Surface.Reread
namespace Right.Empty7
def nm (x : String) := Syn.name {} x []
def arm (x : String) (b : Syn) : Pat × Syn := (.ctor {} x [],b)
def branch (q b c : Syn) := Syn.cases {} q "" [arm "Z" b,arm "S" c]
def fn (x : String) (b : Syn) := Syn.lam {} [.mk {} none x none] b
def arrow (a : Syn) := Syn.arrow {} false [.mk {} none "" (some (nm "N"))] a
def inner (x : String) := branch (nm "y") (nm x) (nm "Z")
def useMake (a : String) := Syn.call {} (.call {} (nm "make") [nm a]) [nm "Z"]
def source (x : String) :=
  Syn.bind {} none (.var {} "make") (some (arrow (arrow (nm "N"))))
    (fn x (fn "y" (inner x)))
    (branch (useMake "Z") (useMake "S") (nm "Z"))

open UK2 UK3 OneContext.Moves
open Waiting3.Example (A N z mods)
open Flip5 (env yes)
open Kept3 (before s θ live)
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

def target := Expr.pi .many reuse N A
def wrap := Expr.lam .many reuse target (.var 0)
def start := {env with vars := [("wrap",wrap,.pi .many reuse target target)]}
def args : List (String × Meaning.Val) := [("wrap",.fn "M" [] ["f"] (nm "f"))]

-- Supply the expected type through an identity function to avoid the
-- opaque derived Boolean equality on TRef in the annotation reader.
def test := Syn.bind {} none (.var {} "make") none
  (.call {} (nm "wrap") [fn "" (fn "y" (inner ""))])
  (branch (useMake "Z") (useMake "S") (nm "Z"))
def work := sameBody {} "test" test N z
def Missing := (inner "").refs ["y"] = ["Z","S","Z"]

theorem actual : Meaning.evalAt mods 32 "M" args test = some (.con "S" []) := by cbv

theorem accepted (miss : Missing) : everywhere 256 work start before = .ok ((),before) := by
  cbv
  rw [term]
  cbv
  rw [goesOn]
  cbv
  rw [term]
  cbv
  rw [goesOn]
  cbv
  unfold Missing at miss
  cbv at miss
  rw [miss]
  cbv
  all_goals simp

def retains : Bool :=
  match check deep test N start before with
  | .ok (_,d) => !d.waiting.isEmpty
  | _ => false

theorem notRests : ¬ Rests s start test N := by
  have leaves : retains = true := by
    cbv
    rw [term]
    cbv
    rw [goesOn]
    cbv
    rw [term]
    cbv
    all_goals simp
  intro h
  unfold retains at leaves
  split at leaves
  · rename_i r d run
    rw [h.done before r d rfl run] at leaves
    contradiction
  · contradiction

open Judgement (language inputs facts)
open Retry6 (marks)
abbrev D := language s marks start θ

def ps : List Surface.Param := [.mk {} none "y" none]

theorem readsEmpty : Judgement.Uses "" false (inner "") := by
  have pat : Judgement.Pattern D [] (.ctor {} "Z" []) z N (some []) :=
    .con (k := "N") (j := 0) (g := Kept3.n) (row := ⟨[],[]⟩)
      (as := []) (us := []) (ix := []) (ys := []) rfl rfl rfl rfl (fun h => h)
      (by intro d m; simpa [D,language,marks] using m.2) .nil
  exact .arm (.hit pat) .none rfl .name

theorem missingCapture (miss : Missing) : ¬ Judgement.Covers ps (inner "") := by
  intro h
  have mem := h "" (by decide) readsEmpty
  change "" ∈ (inner "").refs ["y"] at mem
  unfold Missing at miss
  simp [miss] at mem

def withValue (u : Expr) := {env with vars := [("",u,N)]}
def entry : Reread.Waiting :=
  ⟨waitName 0,withValue z,before.toFrame,{},ps,inner "",A⟩

theorem reused (miss : Missing) :
    sameWaiting {} ps (inner "") A entry (withValue yes) before = .ok (true,before) := by
  cbv
  unfold Missing at miss
  cbv at miss
  rw [miss]
  cbv

theorem different :
    called deep entry z env before = .ok (z,before) ∧
    called deep {entry with view := withValue yes} z env before = .ok (yes,before) ∧
    ¬ Ev z yes := by
  refine ⟨by cbv,by cbv,?_⟩
  intro h
  simp [Ev,z,yes,OneContext.Many.erase] at h
  cases h.ofIntro.2.1

theorem here : Here s marks live θ start before := by
  refine ⟨Flip5.start.view rfl rfl ?_, Flip5.valid.view rfl rfl ?_, ?_⟩
  · intro x i
    cases List.mem_singleton.mp i
    exact ⟨⟨⟨trivial,trivial,trivial⟩,by decide⟩,⟨trivial,trivial,trivial⟩,trivial,trivial,trivial⟩
  · intro x i
    cases List.mem_singleton.mp i
    change El s.fams (θ.act wrap) (θ.act (.pi .many reuse target target))
    rw [show θ.act wrap = wrap by cbv,show θ.act (.pi .many reuse target target) =
      .pi .many reuse target target by cbv]
    have ty : Ty s.fams target :=
      .pi Kept3.zv.ty fun _ _ _ => by simpa [A,N,UK2.subst,mapVars,UK3.lift_zero] using Flip5.arrow
    refine .lam (.pi ty fun _ _ _ => by simpa [target,A,N,UK2.subst,mapVars,UK3.lift_zero] using ty) ?_
    intro u _ j
    simpa [target,A,N,UK2.subst,mapVars,UK3.lift_zero] using j
  · constructor
    · intro i hi x j h
      simp [start,env,Kept3.view,Kept3.w,Waiting3.Example.world] at hi
      rcases hi with rfl|rfl <;> simp at h
      rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact ⟨rfl,.inl ⟨rfl,rfl⟩⟩
      · exact ⟨rfl,.inr ⟨rfl,rfl⟩⟩
    · intro i hi x y j h m
      simp [start,env,Kept3.view,Kept3.w,Waiting3.Example.world] at hi
      rcases hi with rfl|rfl <;> simp at h
      rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simpa [marks] using m.2
    · intro i hi x j k h m
      simp [start,env,Kept3.view,Kept3.w,Waiting3.Example.world] at hi
      rcases hi with rfl|rfl <;> simp at h m
      grind
    · intro k p eq h
      obtain ⟨b,f⟩ := p
      have mem := lookupMem h
      change (k,b,f) ∈ [("E",true,Kept3.empty.shape),("N",true,Kept3.n.shape)] at mem
      simp at mem
      rcases mem with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> simp [isEq, String.startsWith_string_iff] at eq
    · exact fun _ _ h => h
    · intro i hi
      simp [start,env,Kept3.view,Kept3.w,Waiting3.Example.world] at hi
      rcases hi with rfl|rfl <;> exact ⟨_,rfl⟩

theorem globals (K) : Judgement.Globals D mods "M" K := by
  rintro x t a ⟨f,⟨m,d,k,e,_,mem,_⟩,_⟩
  cases mem

theorem wrapReads : Judgement.Reads D [] [] (fn "f" (nm "f")) wrap
    (.pi .many reuse target target) := by
  apply Judgement.Reads.fn
  intro u _ _
  have subst : UK2.subst [u] target = target := by simp [target,A,N,UK2.subst,mapVars]
  rw [subst]
  refine .compare (.var (t := u) rfl) (.equal (.compute ?_))
  exact Ev.beta.trans (by simp [UK2.subst,mapVars,UK3.lift_zero]; exact .refl _)

theorem noDerivation : ¬ Judgement.Reads D (facts θ before.facts) (inputs θ start.vars)
    test (θ.act z) (θ.act N) := by
  intro h
  have val : Judgement.Values D mods (0+cost 32) args (inputs θ start.vars) := by
    rw [show inputs θ start.vars = [("wrap",wrap,.pi .many reuse target target)] by cbv]
    exact .cons (wrapReads.sound (N := 1) (K := 0+cost 32) (fun _ h => by cases h)
      (globals _) .nil (w := .fn "M" [] ["f"] (nm "f")) rfl) .nil
  have bad := h.sound (K := 0) (fun _ i => by cases i) (globals _) val actual
  rw [show θ.act z = z by cbv,show θ.act N = N by cbv] at bad
  obtain ⟨name,q,mark⟩ := Retry6.constructorName (i := 0) bad
  cases q
  simp [marks] at mark

theorem noExtraction (miss : Missing) :
    ¬ Judgement.Extracts s marks (fun _ _ _ => True) := by
  intro h
  exact noDerivation (h here rfl ⟨trivial,by rintro _ rfl; rw [show θ.act N = N by cbv]; exact Kept3.zv.ty⟩
    trivial (accepted miss) trivial)

#print axioms missingCapture
#print axioms reused
#print axioms different
#print axioms accepted
#print axioms notRests
#print axioms noDerivation
#print axioms noExtraction

/- When one starts with an arbitrary table, even the empty-name issue
and opacity of refs can be avoided. A typed entry must also stand for
its own body. Here it computes flip but is interpreted as const Z. -/
section
open Kept3 (callZ)
open Flip5 (table allowed)
def supplied := {env with vars := [("x",callZ,N)]}

theorem arbitrary :
    ∃ η, Here s marks allowed η supplied table ∧
      Rests s supplied (nm "x") N ∧
      IsTy s (One η) allowed N ∧ In allowed 0 yes ∧
      everywhere 256 (sameBody {} "test" (nm "x") N yes) supplied table = .ok ((),table) ∧
      ¬ Judgement.Reads (language s marks supplied η) (facts η table.facts)
        (inputs η supplied.vars) (nm "x") (η.act yes) (η.act N) := by
  have j : El s.fams Waiting3.Example.constZ A :=
    .lam Flip5.arrow fun _ _ _ => by simpa [N,z,UK2.subst,mapVars] using Kept3.zv
  obtain ⟨η,ext,g,eq,typed⟩ := Flip5.interpret (u := Waiting3.Example.constZ)
    (fun _ => by simp [Waiting3.Example.constZ,N,z]) j
  have hN : η.act N = N := by simp [N,Reread.SigMap.act,ext.fam,θ]
  have hy : η.act yes = yes := by simp [yes,Reread.SigMap.act,ext.fam,θ]
  refine ⟨η,⟨Flip5.state.toMade.view rfl rfl ?_,g.view rfl rfl ?_,?_⟩,
    Calm.rests rfl _ _,⟨trivial,?_⟩,trivial,by cbv,?_⟩
  · intro x i
    cases List.mem_singleton.mp i
    exact ⟨⟨.inr rfl,trivial⟩,trivial⟩
  · intro x i
    cases List.mem_singleton.mp i
    exact typed.1.mean η ⟨rfl,g⟩
  · have m := here.marked.on ext.fam
    exact ⟨m.names,m.same,m.once,m.eq,m.data,m.known⟩
  · rintro _ rfl
    rw [hN]
    exact Kept3.zv.ty
  · intro h
    have zEq : Ev (η.act callZ) z := by
      apply Even.of
      apply UK3.Star.join
      apply UK3.Compute.star (n := 100)
      simp [callZ,eq,z,Reread.SigMap.act,ext.fam,θ]
      cbv
    have gv : Judgement.Globals (language s marks supplied η) mods "M" (0 + cost 1) := by
      rintro x t a ⟨f,⟨m,d,k,e,_,mem,_⟩,_⟩
      cases mem
    have input : At s marks mods (0 + cost 1) (.con "Z" []) z N :=
      .con (k := "N") (j := 0) (g := Kept3.n) (r := ⟨[],[]⟩) (as := []) (as' := [])
        (ix := []) (ys := []) ⟨rfl,.inl ⟨rfl,rfl⟩⟩ rfl rfl rfl .nil rfl
    have bad := h.sound (K := 0) (N := 1) (ρ := [("x",.con "Z" [])]) (w := .con "Z" [])
      (fun _ i => by cases i) gv (.cons (input.conv zEq (by rw [hN]; exact .refl _)) .nil) rfl
    rw [hN,hy] at bad
    obtain ⟨name,q,mark⟩ := Retry6.constructorName (i := 1) bad
    cases q
    simp [marks] at mark

#print axioms arbitrary
end

def replace (x : String) (m : Surface.Module) : Surface.Module :=
  {m with items := m.items.map fun
    | .fn d => .fn (if d.name == "test" then {d with body := some (source x)} else d)
    | i => i}

def program (b : String) := "Library M {
  data N { Z; S; }
  fn test(): N { " ++ b ++ " }
  fn observe(): N { test() }
}"

def run : IO Unit := do
  for expected in ["Z","S"] do
    let k ← IO.ofExcept (parse "kernel" (program expected))
    let b ← IO.ofExcept (Surface.build k)
    for x in ["x",""] do
      let ms := k.map (replace x)
      let kernel ← IO.ofExcept (Surface.run b.world "M.observe" [])
      let observed := (Meaning.evalAt ms 400 "M" [] (.name {} "observe" [])).bind Tests.SourceMeaning.text
      let accepted := (everything ms b).isOk
      IO.println s!"capture={repr x} refs={repr ((inner x).refs ["y"])} accepted={accepted} kernel={kernel} source={observed}"
      unless kernel == expected && observed == some "S" &&
          accepted == (if x == "" then expected == "Z" else expected == "S") do
        throw (IO.userError "comparison changed")
  unless (inner "").refs ["y"] == ["Z","S","Z"] && (everywhere 256 work start before).isOk do
    throw (IO.userError "check the Missing hypothesis and the run again")
end Right.Empty7

def main := Right.Empty7.run
