import research.Right.Visit10

/-! A model of Program, using exactly its abstract assumptions. The
definition in world.defs is not produced by the kernel checker. -/
namespace Right.Program10
open Surface Surface.Reread UK2 UK3 OneContext.Moves
open Kept3 (s outerType)
open Waiting3.Example (z N nm)
open Flip5 (yes)
open Retry6 (marks)
open Visit10 (body H h)

set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

def runDecl : FnDecl := {pos := {},name := "test",law := false,out := some (nm "N"),body := some body}
def ignoreDecl : FnDecl := {
  pos := {},name := "h",law := false,
  params := [.mk {} none "f" (some (.arrow {} false [.mk {} none "" (some (nm "E"))] (nm "N")))],
  out := some (nm "N"),body := some (nm "Z")}
def lib : List Module := [{pos := {},name := "M",role := .library,items := [
  .fn runDecl,.fn ignoreDecl,
  .data {pos := {},name := "N",info := true,ctors := some [⟨{},"Z",[],none,none⟩,⟨{},"S",[],none,none⟩]},
  .data {pos := {},name := "E",info := true,ctors := some []}]}]
def mainInfo : FnInfo := ⟨"M.test",[],false,N⟩
def auxInfo : FnInfo := ⟨"M.h",["f"],false,H⟩
def mainEntry : FnEntry := {decl := runDecl,scope := ["M"],state := .done mainInfo}
def auxEntry : FnEntry := {decl := ignoreDecl,scope := ["M"],state := .done auxInfo}
def constant := Expr.lam .many reuse outerType z
def world := {Kept3.w with fns := [("M.test",mainEntry),("M.h",auxEntry)],defs := [("M.h",h)]}
def v : View := {w := world,all := lib,mods := ["M"]}
def c : Case := {env := world.env}
def θ : Reread.SigMap := {glob := fun k => if k == "M.h" then constant else yes}
def views : Views₀ := fun t a m u => t = θ ∧ a = c ∧ m = "M" ∧ u = v

def slot : Reread.Waiting :=
  ⟨waitName 0,v,(c.more Kept3.void).toFrame,{},Waiting3.Example.ps,Argument4.bodyE,outerType⟩

theorem skipped : check deep body N v c = .error (.never [slot]) := by cbv
theorem noSkipWithConstant :
    let other := {v with w := {world with defs := [("M.h",constant)]}}
    (enter {} "test" other body [] N yes [] other c).isOk = false := by cbv

theorem run : enter {} "test" v body [] N yes [] v c = .ok ((),c) := by cbv
theorem aux : enter {} "h" v (nm "Z") ["f"] H constant [] v c = .ok ((),c.more outerType) := by cbv
theorem evaluated : Meaning.evalAt lib 12 "M" [] (nm "test") = some (.con "Z" []) := by cbv

theorem plain {k : String} (q : k.toList.head? = some 'M') : Plain k := by
  refine ⟨?_,?_,?_⟩ <;> rintro i rfl <;> simp [freshName,partName,waitName] at q

theorem defEq : Defines θ world.defs := by
  intro k t l
  change [("M.h",h)].lookup k = some t at l
  rw [List.lookup_cons] at l
  split at l
  · rename_i e
    have := eq_of_beq e; subst k
    cases l
    unfold Agree
    rw [Reread.SigMap.act]
    rw [show θ.act h = h by cbv]
    rw [show θ.glob "M.h" = constant by cbv]
    change Ev constant h
    apply Ev.symm
    simp only [Ev,h,constant,Visit10.hide,OneContext.Many.erase,List.map_cons,List.map_nil]
    exact Even.drop (.lam (.same _) (.drop rfl .bare (.same _)))
  · cases l

theorem known : Known v c.env.families := by
  have K := Kept3.known
  refine ⟨fun _ _ _ p => (by cases p),?_,K.tables,K.sorted,K.hidden,K.once,K.equal,K.insts,?_⟩
  · intro k t l
    change [("M.h",h)].lookup k = some t at l
    rw [List.lookup_cons] at l
    split at l
    · rename_i e
      have := eq_of_beq e; subst k
      cases l
      exact ⟨plain rfl,by repeat' first | constructor! | trivial | decide⟩
    · cases l
  · intro k e f i q
    change (k,e) ∈ [("M.test",mainEntry),("M.h",auxEntry)] at i
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at i
    rcases i with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> cases q
    · exact ⟨plain rfl,trivial⟩
    · exact ⟨plain rfl,⟨⟨trivial,trivial⟩,trivial⟩⟩

/-- The abstract program does not require this derivation for a body in defs. -/
private theorem noElim {Γ r a} (j : Judges world.env Γ (Visit10.hide r) a) : False := by
  generalize e : Visit10.hide r = t at j
  induction j using Judges.rec (motive_2 := fun _ _ _ _ _ => True)
      (motive_3 := fun _ _ _ _ _ => True) with
  | elim found => cases e; cases found
  | conv _ _ ih => exact ih e
  | _ => first | trivial | cases e

theorem untyped {Γ a} : ¬ Judges world.env Γ h a := by
  intro j
  generalize e : h = t at j
  induction j using Judges.rec (motive_2 := fun _ _ _ _ _ => True)
      (motive_3 := fun _ _ _ _ _ => True) with
  | lam _ inner => cases e; exact noElim inner
  | conv _ _ ih => exact ih e
  | _ => first | trivial | cases e

theorem constantMember : El s.fams constant H :=
  .lam Visit10.member.ty fun _ _ _ => by simpa [N,z,UK2.subst,mapVars] using Kept3.zv

theorem here : Here s marks Plain θ v c := by
  have m := Empty7.here.marked
  refine ⟨⟨known,fun _ p => p,fun i p => (p.1 i rfl).elim,fun i p => (p.2.1 i rfl).elim,
    fun _ p => (by cases p),fun _ p => (by cases p),fun _ p => (by cases p),fun _ p => (by cases p),
    ⟨fun i p => (p.2.2 i rfl).elim, fun _ p => (by cases p),fun _ p => (by cases p)⟩,fun _ p => (by cases p)⟩,
    ⟨⟨⟨?_,fun _ _ _ p => (by cases p)⟩,defEq,?_,?_,?_⟩,fun _ p => (by cases p),
      fun _ p => (by cases p),fun _ p => (by cases p),fun _ p => (by cases p)⟩,
    ⟨m.names,m.same,m.once,m.eq,m.data,m.known⟩⟩
  · have a := Kept3.good.right.names.closed
    refine ⟨?_,a.args,a.types,a.even,fun _ _ _ => rfl⟩
    intro k σ
    simp only [θ]
    split <;> simp [constant,outerType,Kept3.void,N,z,yes]
  · intro k b f q
    obtain ⟨g,t⟩ := Kept3.good.right.tables k b f q
    refine ⟨g,t.found,t.front,t.size,?_,?_⟩
    all_goals
      change [("E",true,Kept3.empty.shape),("N",true,Kept3.n.shape)].lookup k = some (b,f) at q
      rw [List.lookup_cons,List.lookup_cons] at q
      split at q
      · cases q; first | exact t.rows | exact t.indices
      · split at q
        · cases q; first | exact t.rows | exact t.indices
        · cases q
  · intro i p b f _
    change i ∈ world.insts at p
    simp only [world,Kept3.w,Waiting3.Example.world,List.mem_cons,List.not_mem_nil,or_false] at p
    rcases p with rfl|rfl <;> simp [Vals]
  · intro k e f i q
    change (k,e) ∈ [("M.test",mainEntry),("M.h",auxEntry)] at i
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at i
    rcases i with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> cases q
    · simpa [mainEntry,mainInfo,θ,N,Reread.SigMap.act] using Flip5.yesValue
    · simpa [auxEntry,auxInfo,θ,H,outerType,Kept3.void,N,Reread.SigMap.act] using constantMember

-- As in Certify.ownerMem, whose imports depend on Programs.
private theorem ownerMem {v : View} {x m d} (h : ownerOf v x = some (m,d)) : ∃ mod ∈ v.all, .fn d ∈ mod.items ∧ d.name = x := by
  unfold ownerOf at h
  obtain ⟨k,_,h⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨mod,q,h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · rename_i i; cases h
    have := List.find?_some i
    refine ⟨mod,List.mem_of_find?_eq_some q,List.mem_of_find?_eq_some i,?_⟩
    simp only [Bool.and_eq_true] at this
    exact eq_of_beq this.2
  · cases h

theorem choices {x f} (n : Names v x f) :
    (x = "test" ∧ f = mainInfo) ∨ (x = "h" ∧ f = auxInfo) := by
  obtain ⟨m,d,k,a,o,i,t,j⟩ := n
  obtain ⟨u,r,p,rfl⟩ := ownerMem o
  change u ∈ lib at r
  cases List.mem_singleton.mp r
  simp only [List.mem_cons,List.not_mem_nil,or_false,Item.fn.injEq,reduceCtorEq] at p
  change (k,a) ∈ [("M.test",mainEntry),("M.h",auxEntry)] at i
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at i
  rcases p with rfl|rfl <;> cases o <;> rcases i with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> cases t
  · exact .inl ⟨rfl,rfl⟩
  · change "M.h" = "M.test" at j; contradiction
  · change "M.test" = "M.h" at j; contradiction
  · exact .inr ⟨rfl,rfl⟩

theorem program : Program s marks lib views where
  here := by rintro _ _ _ _ ⟨rfl,rfl,rfl,rfl⟩; exact ⟨rfl,rfl,here⟩
  names := by
    rintro _ _ _ _ _ _ ⟨rfl,rfl,rfl,rfl⟩ n
    rcases choices n with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
  told := by
    rintro _ _ _ _ _ _ _ _ _ ⟨rfl,rfl,rfl,rfl⟩ n hb db
    right
    rcases choices n with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · change some ("M",runDecl) = _ at hb
      cases hb; cases db
      refine ⟨θ,c,v,N,yes,⟨rfl,rfl,rfl,rfl⟩,⟨trivial,?_⟩,.refl _,trivial,?_,
        {},"test",v,_,here,run,fun _ _ _ _ _ _ => Visit10.restsAny _ _⟩
      · rintro _ rfl; rw [show θ.act N = N by cbv]; exact Kept3.zv.ty
      · rw [show θ.act (.global mainInfo.key) = θ.act yes by cbv]; exact .refl _
    · change some ("M",ignoreDecl) = _ at hb
      cases hb; cases db
      refine ⟨θ,c,v,H,constant,⟨rfl,rfl,rfl,rfl⟩,⟨⟨⟨trivial,trivial⟩,trivial⟩,?_⟩,
        .refl _,⟨⟨trivial,trivial⟩,trivial⟩,?_,{},"h",v,_,here,aux,
        fun _ _ _ _ _ _ => Calm.rests (body := nm "Z") rfl _ _⟩
      · rintro _ rfl; rw [show θ.act H = H by cbv]; exact constantMember.ty
      · rw [show θ.act (.global auxInfo.key) = θ.act constant by cbv]; exact .refl _

theorem named : Names v "test" mainInfo := ⟨"M",runDecl,"M.test",mainEntry,rfl,.head _,rfl,rfl⟩
theorem wrongResult (K : Nat) :
    ¬ At s marks lib K (.con "Z" []) (θ.act (.global mainInfo.key)) (θ.act mainInfo.ty) := by
  rw [show θ.act (.global mainInfo.key) = yes by cbv,show θ.act mainInfo.ty = N by cbv]
  intro rel
  rw [At.eq] at rel
  cases rel with
  | con _ eq m =>
    obtain ⟨rfl,rfl,_⟩ := eq.ofIntro
    simp [marks] at m

/-- The exact implication of Program.right, specialized only to this signature,
interpretation, program and entry point. -/
theorem notRight : ¬ (_root_.Param.Declared s → s.holes = [] →
    Program s marks lib views → views θ c "M" v → Names v "test" mainInfo →
    Meaning.evalAt lib 12 "M" [] (nm "test") = some (.con "Z" []) →
    ∀ K, At s marks lib K (.con "Z" []) (θ.act (.global mainInfo.key)) (θ.act mainInfo.ty)) :=
  fun right => wrongResult 0 (right Kept3.declared rfl program ⟨rfl,rfl,rfl,rfl⟩ named evaluated 0)

/-- Quantification and result of Programs.lean, independently of that module. -/
def RightClaim : Prop :=
  ∀ {S : _root_.Param.Sig} {M : Marks} {all : List Module} {δ : Reread.SigMap} {first : Case},
    _root_.Param.Declared S → S.holes = [] →
    ∀ {V}, Program S M all V →
    ∀ {m u x f p ts n w}, V δ first m u → Names u x f →
      Meaning.evalAt all n m [] (.name p x ts) = some w → ∀ K,
        At S M all K w (δ.act (.global f.key)) (δ.act f.ty)

theorem notRightClaim : ¬ RightClaim := by
  intro claim
  exact notRight (fun d full P vw nm ev => claim d full P vw nm ev)

/-- The second open obligation in Compared.lean already fails at the root. -/
theorem notValueIs : ¬ ValueIs s (· = θ) Plain v c N (check deep body N) :=
  fun ok => ok.never _ skipped θ here.good rfl

/-- Just the never branch on an actual visit to the entry point. -/
theorem noDeadEnd : ¬ (∀ ws, Reread.check deep body N v c = .error (.never ws) →
    Judgement.DeadEnd s v) :=
  fun never => Judgement.DeadEnd.absurd Kept3.declared rfl (never _ skipped)

#print axioms skipped
#print axioms noSkipWithConstant
#print axioms untyped
#print axioms defEq
#print axioms program
#print axioms evaluated
#print axioms notRight
#print axioms notRightClaim
#print axioms notValueIs
#print axioms noDeadEnd
end Right.Program10
