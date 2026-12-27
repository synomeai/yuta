import research.Right.Checked5
import Yuta.Surface.Parse
import Yuta.Surface.Meets

/-! Box/Client.flip in the two-constructor model of Kept3.
    Only the family and constructor names and positions are abstracted. -/
namespace Right.Flip5
open Surface Surface.Reread UK2 UK3 OneContext.Moves
open Right.Kept3
open Right.Waiting3.Example (N A z nm)

def file := include_str "../../Examples/Box/Client.yuta"
def params : List Surface.Param := [.mk {} none "b" none]
def flipBody := Syn.cases {} (nm "b") ""
  [(.ctor {} "Z" [],nm "S"),(.ctor {} "S" [],nm "Z")]

-- Check the actual source tree, including both branch results.
def extract : Option Syn := do
  let all ← (Surface.parse "Client.yuta" file).toOption
  let (_,d) ← Meaning.body all "Client" "flip"
  let [.mk _ _ "b" (some (.name _ "Bit" []))] := d.params | none
  let some (.name _ "Bit" []) := d.out | none
  let some (.cases _ (.name _ "b" []) ""
    [(.ctor _ "No" [],.name _ "Yes" []),(.ctor _ "Yes" [],.name _ "No" [])]) := d.body | none
  return flipBody

#eval show IO Unit from do
  unless extract.isSome do throw (IO.userError "Box/Client.flip changed")

def env := {view with vars := []}
def frame := before.more N
def table := frame.register env {} params flipBody A
def allowed := WithName live frame
def yes := Expr.intro "N" 1 []

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

theorem start : Made live env before := made.view rfl rfl (fun _ i => by cases i)
theorem valid : Good live θ s env before := good.view rfl rfl (fun _ i => by cases i)
theorem registered :
    Reread.lambda 64 {} params flipBody A env before =
      .ok ((.global (waitName 0),A),table) := by cbv

theorem state : CheckedState allowed env table := by
  refine ⟨((start.back (laterMore before N) rfl).register (a := A)
    (p := {}) (ps := params) (b := flipBody) ⟨trivial,trivial⟩).2,?_,
    fun _ i => (by cases i),?_,fun _ i => by cases i⟩
  · intro e he g hg eq
    simp only [table,Case.register,frame,Case.more,before,List.mem_cons,List.not_mem_nil,or_false] at he hg
    rcases he with rfl|rfl|rfl <;> rcases hg with rfl|rfl|rfl <;> first | rfl | contradiction
  · intro f i x h
    cases List.mem_singleton.mp i
    cases h

theorem returnsYes : reached 64 callZ env table = .ok (yes,table) := by cbv
theorem returnsNo : reached 64 (.app (.global (waitName 0)) yes) env table = .ok (z,table) := by cbv

theorem noType : Judges table.env [] z N :=
  .intro (f := n.shape) (row := ⟨[],[]⟩) rfl rfl .nil

theorem flipType : Judges table.env [] (.global (waitName 0)) A :=
  registeredType (f := ⟨waitName 0,env,frame.toFrame,{},params,flipBody,A⟩) state.toMade (.head _)

theorem callType : Judges table.env [] callZ N := by
  have t := Judges.app flipType (x := z) .refl (.cons (by rw [runEmpty]; exact noType) .nil)
  simpa [callZ,A,N,UK2.subst,mapVars] using t

theorem yesValue : El s.fams yes N :=
  El.intro declared rfl (key := "N") (f := n) (j := 1) (r := ⟨[],[]⟩) (ys := []) rfl rfl trivial

def flip := Expr.lam .many reuse N (.elim "N" [[],[]] (.lam .many reuse N N) [yes,z] (.var 0))

theorem arrow : Ty s.fams A :=
  .pi zv.ty fun _ _ _ => by simpa [N,UK2.subst,mapVars] using zv.ty

theorem flipValue : El s.fams flip A := by
  refine El.lam arrow fun u sh hu => ?_
  obtain ⟨i,r,ys,tag,_,ev,vs,_⟩ := hu.data declared rfl (f := n) rfl rfl sh (by simp)
  have red : Ev (.elim "N" [[],[]] (.lam .many reuse N N) [yes,z] u)
      (.elim "N" [[],[]] (.lam .many reuse N N) [yes,z] (.intro "N" i ys)) :=
    by simp only [Ev,OneContext.Many.erase] at ev ⊢; exact Even.elim ev
  simp [UK2.subst,mapVars,z,yes,N,UK3.lift_zero]
  refine El.even ?_ red.symm
  match i with
  | 0 =>
    cases tag
    cases ys with
    | nil => exact yesValue.even (by apply Ev.symm; apply Even.of; apply UK3.Star.join; apply UK3.Compute.star (n := 50); cbv)
    | cons => cases vs
  | 1 =>
    cases tag
    cases ys with
    | nil => exact zv.even (by apply Ev.symm; apply Even.of; apply UK3.Star.join; apply UK3.Compute.star (n := 50); cbv)
    | cons => cases vs
  | _+2 => cases tag

theorem interpret {u} (sh : Shut u) (j : El s.fams u A) :
    ∃ η, Ext live θ η ∧ Good allowed η s env table ∧ η.glob (waitName 0) = u ∧
      Checked s (Now s (· = η) allowed env table) allowed table callZ N := by
  have k : UK3.In live 0 A := ⟨trivial,trivial⟩
  have m := start.back (laterMore before N) rfl
  have j' : El s.fams u (θ.act A) := by simpa [θ,A,N,Reread.SigMap.act] using j
  obtain ⟨η,e,g,h,jf⟩ := (valid.back start (laterMore before N) rfl).register
    (p := {}) (ps := params) (b := flipBody) m k sh j'
  refine ⟨η,e,g,h,⟨⟨⟨.inr rfl,trivial⟩,trivial,?_⟩,callType⟩⟩
  rintro ξ ⟨same,_⟩
  subst ξ
  have i := j.app zv
  change η.glob (waitName 0) = u at h
  simpa [callZ,N,z,UK2.subst,mapVars,Reread.SigMap.act,e.fam,θ,h] using i

theorem exampleChecked :
    ∃ η, Good allowed η s env table ∧ η.glob (waitName 0) = flip ∧
      Checked s (Now s (· = η) allowed env table) allowed table callZ N ∧
      Agree η callZ yes := by
  obtain ⟨η,e,g,h,j⟩ := interpret (u := flip) (fun σ => by simp [flip,N,z,yes,UK3.up]) flipValue
  refine ⟨η,g,h,j,?_⟩
  apply Agree.of
  apply UK3.Star.join
  apply UK3.Compute.star (n := 100)
  simp [callZ,h,z,yes,Reread.SigMap.act,e.fam,θ]
  cbv

theorem compared : equalAt 64 N yes callZ env table = .ok (true,table) := by cbv

theorem notFaithful :
    ∃ η, Good allowed η s env table ∧
      Checked s (Now s (· = η) allowed env table) allowed table callZ N ∧
      ¬ Meets s (η.act N) (η.act yes) (η.act callZ) := by
  have j : El s.fams Waiting3.Example.constZ A :=
    .lam arrow fun _ _ _ => by simpa [N,z,UK2.subst,mapVars] using zv
  obtain ⟨η,e,g,h,c⟩ := interpret (u := Waiting3.Example.constZ)
    (fun _ => by simp [Waiting3.Example.constZ,N,z]) j
  refine ⟨η,g,c,fun same => ?_⟩
  have eqZ : Agree η callZ z := by
    apply Agree.of
    apply UK3.Star.join
    apply UK3.Compute.star (n := 100)
    simp [callZ,h,z,Reread.SigMap.act,e.fam,θ]
    cbv
  cases same with
  | same p =>
    have bad := Ev.trans p eqZ
    simp [Ev,z,yes,Reread.SigMap.act,OneContext.Many.erase] at bad
    cases bad.ofIntro.2.1
  | each p _ =>
    simp only [Ev,N,Reread.SigMap.act,OneContext.Many.erase] at p
    obtain ⟨_,l,r⟩ := p
    obtain ⟨_,e,_⟩ := l.fam
    obtain ⟨_,_,e',_⟩ := r.pi
    cases e.symm.trans e'

#print axioms exampleChecked
#print axioms compared
#print axioms notFaithful
#print axioms flipValue
#print axioms state
#print axioms registered
#print axioms returnsYes
#print axioms returnsNo
#print axioms callType
end Right.Flip5
