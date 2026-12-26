import research.Right.Waiting3
import Yuta.Surface.Facts

/-! Scope regression. The inner function only has a value in the presence
of x : E. The case for n must be requested without that function. -/
namespace Right.Kept3
open Surface Surface.Reread UK2 OneContext.Moves
open _root_.Param (Sig Decl Declared)
open Right.Waiting3.Example (N z nm branch ps)

def n : Decl := ⟨"N",0,some [],⟨[],[⟨[],[]⟩,⟨[],[]⟩]⟩⟩
def empty : Decl := ⟨"E",0,some [],⟨[],[]⟩⟩
def s : Sig := {fams := [empty,n]}

theorem declared : Declared s := by
  have h : Declared ({fams := [n]} : Sig) := by
    refine .data (f := n) .nil ⟨by decide,rfl,rfl⟩ (by decide) (by cbv) trivial trivial ?_
    intro r m
    simp [n] at m
    subst r
    exact _root_.Param.Insts.nil
  exact .data (f := empty) h ⟨by decide,rfl,rfl⟩ (by decide) (by cbv) trivial trivial (fun _ m => by cases m)

def void : Expr := .fam "E" []
def impossibleType : Expr := .pi .many reuse N void
def outerType : Expr := .pi .many reuse void N
def ignoreType : Expr := .pi .many reuse impossibleType N
def ignoreArg : Expr := .lam .many reuse impossibleType z
def w : World := {Waiting3.Example.world with
  env := {families := [("E",true,empty.shape),("N",true,n.shape)]}
  insts := ⟨.mk "M.E" [],"M","E",[],true,[],false⟩ :: Waiting3.Example.world.insts}

def before : Case := {env := {w.env with globals := [⟨freshName 0,⟨reuse,N⟩,.external⟩]},next := 1}
def view : View := {
  w,all := Waiting3.Example.mods,mods := ["M"],
  vars := [("n",.global (freshName 0),N),("h",ignoreArg,ignoreType)]}
def innerBody : Syn := .cases {} (nm "y") ""
  [(.ctor {} "Z" [],nm "x"),(.ctor {} "S" [],nm "x")]
def inner : Syn := .lam {col := 2} [.mk {} none "y" none] innerBody
def body : Syn := .bind {} none (.wild {}) none (.call {} (nm "h") [inner])
  (.cases {} (nm "n") "" [(.ctor {} "Z" [],nm "Z"),(.ctor {} "S" [],nm "Z")])
def source : Syn := .lam {col := 1} ps body
def compareBody := sameBody {} "test" source outerType (.lam .many reuse void z)
def request := compareBody view before

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

def inside : Case := {before with next := 2, env := {before.env with globals :=
  ⟨freshName 1,⟨reuse,void⟩,.external⟩ :: before.env.globals}}
def innerRequest := within [("x",.global (freshName 1),void)] (Reread.check deep body N) view inside

theorem escaped : request = .error (.open_ (.global (freshName 0)) N []) := by cbv

def opened : Bool := match innerRequest with
  | .error (.open_ t a [f]) =>
    t == .global (freshName 0) && a == N && f.type == impossibleType &&
    (f.view.vars.lookup "x" == some (.global (freshName 1),void)) && f.name == waitName 0
  | _ => false

theorem actual : opened = true := by cbv

theorem noClosed : ¬ ∃ u, Shut u ∧ El s.fams u impossibleType := by
  rintro ⟨u,sh,j⟩
  have zv : El s.fams z N :=
    El.intro declared rfl (key := "N") (f := n) (j := 0) (r := ⟨[],[]⟩) (ys := []) rfl rfl trivial
  have member : El s.fams (.app u z) (.fam "E" []) := by simpa [void,UK2.subst,mapVars] using j.app zv
  have closed : Shut (.app u z) := fun σ => by simp [z,sh σ]
  obtain ⟨i,r,ys,tag,_⟩ := member.data declared rfl (f := empty) rfl rfl closed (by simp)
  simp [empty] at tag

def θ : SigMap := {glob := fun k => if k == "u" then Waiting3.Example.constZ else z}
def live (k : String) := Plain k ∨ k = freshName 0

private theorem lookupMem {α : Type} {k : String} {x : α} :
    ∀ {xs : List (String × α)}, xs.lookup k = some x → (k,x) ∈ xs
  | [],h => by cases h
  | (j,y)::xs,h => by
    rw [List.lookup_cons] at h
    split at h
    · rename_i e; cases h; cases eq_of_beq e; exact .head _
    · exact .tail _ (lookupMem h)

/-- Filled holds for the private table. At
    registration time the variable x provides a constant function into E. -/
theorem filled : ∃ t a f, innerRequest = .error (.open_ t a [f]) ∧ Filled s [f] := by
  have h := actual
  unfold opened at h
  split at h
  · rename_i t a f q
    simp only [Bool.and_eq_true,beq_iff_eq] at h
    refine ⟨t,a,f,q,?_⟩
    intro w mem L η m g ty
    obtain rfl := List.mem_singleton.mp mem
    have var := g.vars _ (lookupMem h.1.2)
    change El s.fams (η.act (.global (freshName 1))) (η.act void) at var
    rw [SigMap.act] at var
    have sh := g.right.names.closed.glob (freshName 1)
    have sc : Shut (η.act void) := g.shut (t := void) trivial
    rw [h.1.1.2,impossibleType,SigMap.act] at ty ⊢
    refine ⟨.lam .many reuse (η.act N) (η.glob (freshName 1)),?_,El.lam ty ?_⟩
    · intro σ
      simp only [UK3.runLam,g.shut (t := N) trivial σ,sh]
    · intro x _ _
      rw [← UK3.runPlug,sh,sc]
      exact var
  · cases h

theorem known : Known view before.env.families := by
  refine ⟨fun _ _ _ h => (by cases h),fun _ _ h => (by cases h),?_,sortedView (by cbv),?_,?_,?_,?_,fun _ _ _ h => by cases h⟩
  · intro k b f h
    have m := lookupMem h
    change (k,b,f) ∈ [("E",true,empty.shape),("N",true,n.shape)] at m
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at m
    rcases m with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
    · exact ⟨trivial,fun _ h => by cases h⟩
    · refine ⟨trivial,fun r h => ?_⟩
      simp [n] at h
      subst r
      exact ⟨trivial,trivial⟩
  · intro i m
    simp only [view,w,Waiting3.Example.world,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl <;> intro h <;> cases h
  · intro p m
    change p ∈ [("E",true,empty.shape),("N",true,n.shape)] at m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl <;> rfl
  · intro k b f h e
    have m := lookupMem h
    change (k,b,f) ∈ [("E",true,empty.shape),("N",true,n.shape)] at m
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at m
    rcases m with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;>
      simp [isEq, String.startsWith_string_iff] at e
  · intro i m b f _
    simp only [view,w,Waiting3.Example.world,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl <;> exact ⟨trivial,Nat.zero_le _⟩

theorem made : Made live view before := by
  refine ⟨known,fun _ => .inl,?_,?_,?_,fun _ h => (by cases h),?_,?_,?_⟩
  · intro i p
    rcases p with h|e
    · exact (h.1 i rfl).elim
    · cases freshInj e; exact Nat.zero_lt_one
  · intro i p
    exact p.elim (fun h => (h.2.1 i rfl).elim) (fun e => (freshPart e.symm).elim)
  · intro g h
    cases List.mem_singleton.mp h
    exact ⟨fun _ e => by cases freshInj e; exact Nat.zero_lt_one,fun _ e => (freshPart e).elim⟩
  · intro g h _ _
    cases List.mem_singleton.mp h
    exact trivial
  · intro x m
    simp only [view,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl
    · exact ⟨.inr rfl,trivial⟩
    · exact ⟨⟨⟨trivial,trivial⟩,trivial⟩,⟨⟨trivial,trivial⟩,trivial⟩⟩
  · refine ⟨fun n p => p.elim (fun h => (h.2.2 n rfl).elim) (fun e => (waitFresh e).elim),?_,fun _ h => by cases h⟩
    intro x i n e
    cases List.mem_singleton.mp i
    exact (waitFresh e.symm).elim

theorem zv : El s.fams z N :=
  El.intro declared rfl (key := "N") (f := n) (j := 0) (r := ⟨[],[]⟩) (ys := []) rfl rfl trivial

theorem good : Good live θ s view before := by
  refine ⟨⟨⟨?_,fun _ _ _ h => by cases h⟩,fun _ _ h => (by cases h),?_,?_,fun _ _ _ h => by cases h⟩,
    fun _ h => (by cases h),?_,?_⟩
  · exact ⟨fun k _ => (by simp only [θ]; split <;> simp [Waiting3.Example.constZ,N,z]),fun _ _ h => (by cases h),
      fun _ => ⟨Nat.le_refl _,fun _ _ h => (by simp [θ] at h)⟩,fun _ => rfl,fun _ _ _ => rfl⟩
  · intro k b f h
    have m := lookupMem h
    change (k,b,f) ∈ [("E",true,empty.shape),("N",true,n.shape)] at m
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at m
    rcases m with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
    · refine ⟨empty,rfl,(First.none rfl).front,fun _ => rfl,fun _ => ⟨rfl,?_⟩,.nil⟩
      intro j x y a; cases j <;> cases a
    · refine ⟨n,rfl,(First.none rfl).front,fun _ => rfl,fun _ => ⟨rfl,?_⟩,.nil⟩
      intro j x y a b
      match j with
      | 0 | 1 => cases a; cases b; exact ⟨.nil,.nil⟩
      | _+2 => cases a
  · intro i m b f _
    simp only [view,w,Waiting3.Example.world,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl <;> exact (by simp [Vals])
  · intro g h _ _
    cases List.mem_singleton.mp h
    simpa [θ,N,SigMap.act,show freshName 0 ≠ "u" by decide] using zv
  · intro x m
    simp only [view,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl
    · simpa [θ,N,SigMap.act,show freshName 0 ≠ "u" by decide] using zv
    · have te : Ty s.fams void := Ty.fam declared rfl (f := empty) rfl trivial
      have ta : Ty s.fams impossibleType := .pi zv.ty fun _ _ _ => by simpa [void,subst,mapVars] using te
      simp [ignoreArg,ignoreType,impossibleType,void,N,z,θ,SigMap.act]
      exact El.lam (Ty.pi ta fun _ _ _ => by simpa [N,subst,mapVars] using zv.ty)
        (fun x sh j => (noClosed ⟨x,sh,j⟩).elim)

theorem keptGood :
    ∃ t a ws, request = .error (.open_ t a ws) ∧ Made live view (before.keep ws) ∧
      Good live θ s view (before.keep ws) ∧ El s.fams (θ.act t) (θ.act a) := by
  exact ⟨_,_,[],escaped,made,good,by simpa [SigMap.act,N,θ,show freshName 0 ≠ "u" by decide] using zv⟩

theorem covered : Covered compareBody view before := by
  have h : (everywhere 256 compareBody view before).isOk = true := by cbv
  cases p : everywhere 256 compareBody view before with
  | ok r => exact everywhereCovers p
  | error e => rw [p] at h; cases h

/-- The old Covered.good quantified over arbitrary actions. This action
    finishes exactly when the branch has retained a function. -/
def probe (f : Reread.Waiting) : R Unit := fun _ c =>
  if c.waiting.isEmpty then .error (.open_ z N [f]) else .ok ((),c)

theorem emptyConclusionFails :
    ∃ x : R Unit, Opens s x view live θ ∧
      (∀ c t a ws, c.waiting = [] → x view c = .error (.open_ t a ws) → Filled s ws) ∧
      Covered x view before ∧
      ¬ ∃ e, e.waiting = [] ∧ ((∃ r, x view e = .ok r) ∨ ∃ ws, x view e = .error (.never ws)) := by
  obtain ⟨_,_,f,_,fill⟩ := filled
  refine ⟨probe f,?_,?_,?_,?_⟩
  · intro L η c t a ws st _ ex _ _ q _
    simp [probe,st] at q
    obtain ⟨rfl,rfl,rfl⟩ := q
    refine ⟨trivial,trivial,?_⟩
    simpa [z,N,SigMap.act,ex.fam,θ] using zv
  · intro c t a ws st q
    simp [probe,st] at q
    exact q.2.2 ▸ fill
  · have h : everywhere 1 (probe f) view before = .ok ((),before) := by cbv
    exact everywhereCovers h
  · rintro ⟨e,st,(⟨r,q⟩|⟨ws,q⟩)⟩ <;> simp [probe,st] at q

/-- A raw reference to an internal name fails the premise on kernel terms. -/
theorem reserved (i : Nat) : ¬ UK3.In Plain 0 (.global (waitName i)) := notPlainWait i

section
open Waiting3.Example (first f A)
def reg := later {col := 3} ps (branch "S") A
def localValue : R (Expr × Expr) := do
  let _ ← reg
  return (z,N)
def arg := Expr.global (freshName 1)
def old := Expr.global (freshName 0)

theorem bothVisible : (reg view first).toOption.map (fun r => r.2.waiting.map (·.name)) =
    some [waitName 1,waitName 0] := by cbv
theorem retainOuter : outside arg localValue view first = .ok (some z,first) := by cbv
theorem retainRequest :
    outside arg (localValue >>= fun _ => openUp old N) view first = .error (.open_ old N [f]) := by cbv
theorem retainLaterRequest :
    (outside arg localValue >>= fun _ => (openUp old N : R Unit)) view first =
      .error (.open_ old N [f]) := by cbv
theorem retainBelow :
    below arg (localValue >>= fun _ => pure N) view first = .ok (N,first) ∧
    below arg (localValue >>= fun _ => openUp old N) view first = .error (.open_ old N [f]) := by
  constructor <;> cbv
theorem privateResult :
    (below arg (do return (← reg).1) view first).isOk = false ∧
    outside arg reg view first = .ok (none,first) := by
  constructor <;> cbv
end

def compareDifferent := sameBody {} "test" (.lam {} ps (branch "S"))
  Waiting3.Example.A Waiting3.Example.constZ

def askedName : Option Expr := match compareDifferent view before with
  | .error (.open_ t _ _) => some t
  | _ => none

theorem freshRequest : askedName = some (.global (freshName 3)) := by cbv

section
open Waiting3.Example (A)
def etaView : View := {view with vars := [("u",.global "u",A)]}
def etaType := Expr.pi .many reuse N A
def etaTerm := Expr.lam .many reuse N (.lam .many reuse N (.app (.global "u") (.var 0)))
def etaBody := Syn.lam {} ps (branch "u")
def compareEta := sameBody {} "eta" etaBody etaType etaTerm
def etaRequest : Option Expr := match compareEta etaView before with
  | .error (.open_ t _ _) => some t
  | _ => none
theorem etaMade : Made live etaView before := by
  refine made.view rfl rfl ?_
  intro x i
  cases List.mem_singleton.mp i
  exact ⟨.inl (by
    refine ⟨?_,?_,?_⟩ <;> intro n h <;>
      have := congrArg String.toList h <;> simp [freshName,partName,waitName] at this),trivial,trivial⟩

theorem etaGood : Good live θ s etaView before := by
  refine good.view rfl rfl ?_
  intro x i
  cases List.mem_singleton.mp i
  have ty : Ty s.fams A := .pi zv.ty fun _ _ _ => by simpa [N,subst,mapVars] using zv.ty
  have j : El s.fams Waiting3.Example.constZ A :=
    El.lam ty fun _ _ _ => by simpa [N,z,subst,mapVars] using zv
  simpa [θ,A,N,SigMap.act] using j

theorem etaFresh : etaRequest = some (.global (freshName 3)) := by cbv
theorem etaNotInterpreted (T : List Reread.Waiting → Prop) (start : T []) :
    ¬ InterpretsOpen s compareEta etaView live θ T := by
  intro interprets
  have run := etaFresh
  unfold etaRequest at run
  split at run
  · rename_i t a ws q
    cases run
    obtain ⟨M,η,_,_,_,m,_,kt,_⟩ :=
      interprets live θ before _ _ _ start (fun _ l => l) (.refl _ _) etaMade etaGood q
    exact (by decide : ¬ 3 < 1) (m.fresh 3 kt)
  · cases run

private theorem allSuccess (f : String → R Bool) (xs : List String) (v : View) (c : Case)
    (h : ∀ k, f k v c = .ok (true,c)) : xs.allM f v c = .ok (true,c) := by
  induction xs with
  | nil => rfl
  | cons k ks ih =>
    rw [List.allM]
    change Except.bind (f k v c) _ = _
    rw [h]
    exact ih

theorem etaAccepted : (everywhere 256 compareEta etaView before).isOk = true := by
  cbv
  rw [allSuccess]
  · cbv
    rw [allSuccess]
    · cbv
    · intro k; simp only [List.lookup_cons]; split <;> cbv
  · intro k; simp only [List.lookup_cons]; split <;> cbv
end

section
open Waiting3.Example (A constZ)

/-- A previous registration may have a value but be outside the smaller L
    supplied by Made.back. Reusing it is not allocating a new name. -/
def previous := before.register view {} ps (branch "Z") A
def rereadZ := Reread.lambda 64 {} ps (branch "Z") A

theorem reuseOld : rereadZ view previous = .ok ((.global (waitName 0),A),previous.more N) := by
  cbv
  rw [allSuccess]
  · cbv
  · intro k
    simp only [List.lookup_cons]
    split
    · cbv
    · split <;> cbv

theorem dormant :
    Made live view previous ∧ Good live θ s view previous ∧
    ¬ Says s (fun _ => True) live view previous rereadZ
      (fun L r => UK3.In L 0 r.1 ∧ r.2 = A) (fun η r => El s.fams (η.act r.1) (η.act A)) := by
  refine ⟨made.back laterRegister,good.back made laterRegister,fun h => ?_⟩
  obtain ⟨L,g,_,i,_⟩ := h.ok _ _ reuseOld
  rcases g.added (waitName 0) i.1 with l | ⟨n,le,e,_⟩
  · exact (by decide : ¬ 0 < 0) (made.reserved.live 0 l)
  · cases waitInj e
    exact (by decide : ¬ 1 ≤ 0) le

/-- Even a live, well-typed slot needs the relation to its source. -/
def callZ := Expr.app (.global (waitName 0)) z
def other := before.register view {} ps (branch "S") A
theorem unfaithful :
    Made (WithName live before) view other ∧
    ∃ η, Ext live θ η ∧ Good (WithName live before) η s view other ∧
      reached 64 callZ view other = .ok (.intro "N" 1 [],other) ∧
      ¬ Agree η callZ (.intro "N" 1 []) := by
  have k : UK3.In live 0 A := ⟨trivial,trivial⟩
  have ty : Ty s.fams A := .pi zv.ty fun _ _ _ => by simpa [N,subst,mapVars] using zv.ty
  have j : El s.fams constZ A :=
    El.lam ty fun _ _ _ => by simpa [N,z,subst,mapVars] using zv
  have j' : El s.fams constZ (θ.act A) := by simpa [A,N,SigMap.act,θ] using j
  have sh : Shut constZ := fun σ => by simp [constZ,N,z]
  obtain ⟨η,ex,gd,here,_⟩ := good.register (p := {}) (ps := ps) (b := branch "S") made k sh j'
  change η.glob (waitName 0) = constZ at here
  refine ⟨(made.register (p := {}) (ps := ps) (b := branch "S") k).2,η,ex,gd,by cbv,?_⟩
  have eqZ : Agree η callZ z := by
    apply Agree.of
    apply UK3.Star.join
    apply UK3.Compute.star (n := 100)
    simp [callZ,here,SigMap.act,constZ,N,z,ex.fam,θ]
    cbv
  intro h
  have bad := eqZ.symm.trans h
  simp [Agree,z,SigMap.act,OneContext.Many.erase] at bad
  cases bad.ofIntro.2.1

/-- The external entry and its type are unchanged. Nothing in Made or
    Good checks the environment stored inside the waiting entry. -/
def staleView := {view with vars := [("n",Expr.global (freshName 3),N)]}
def stale := before.register staleView {} ps (nm "n") A

theorem staleCall :
    Made (WithName live before) view stale ∧
    (∃ η, Ext live θ η ∧ Good (WithName live before) η s view stale) ∧
    goesOn 64 callZ view stale = .ok (some (.global (freshName 3)),stale) := by
  obtain ⟨m,η,ex,g,_⟩ := unfaithful
  refine ⟨⟨m.known,m.plain,m.fresh,m.parts,m.below,m.facts,m.typed,m.vars,
    m.reserved.live,m.reserved.entries,?_⟩,
    ⟨η,ex,g.right,g.facts,g.typed,g.vars⟩,by cbv⟩
  intro f i
  cases List.mem_singleton.mp i
  exact ⟨⟨0,rfl⟩,.head _⟩

theorem callsNeedScope : ¬ CallsTyped s 64 := by
  intro h
  obtain ⟨m,⟨η,ex,g⟩,q⟩ := staleCall
  have j : Is s (Now s (· = η) (WithName live before) view stale) (WithName live before) callZ N := by
    refine ⟨⟨.inr rfl,trivial⟩,trivial,?_⟩
    intro ξ p
    obtain ⟨eq,gd⟩ := p
    subst ξ
    have i := gd.typed (⟨waitName 0,⟨reuse,A⟩,.external⟩ : Entry) (.head _) rfl (Or.inr rfl)
    simp [A,N,SigMap.act,ex.fam,θ] at i
    simpa [callZ,N,z,UK2.subst,mapVars,SigMap.act,ex.fam,θ] using i.app zv
  obtain ⟨M,gr,md,k,_⟩ := (h m j (by cbv)).ok _ _ q
  exact (by decide : ¬ 3 < 1) (md.fresh 3 (k _ rfl))
end

#print axioms staleCall
#print axioms callsNeedScope
#print axioms reuseOld
#print axioms dormant
#print axioms unfaithful
#print axioms etaAccepted
#print axioms etaNotInterpreted
#print axioms etaFresh
#print axioms escaped
#print axioms keptGood
#print axioms reserved
#print axioms bothVisible
#print axioms retainOuter
#print axioms retainRequest
#print axioms retainLaterRequest
#print axioms retainBelow
#print axioms privateResult
#print axioms filled
#print axioms emptyConclusionFails
#print axioms made
#print axioms good
#print axioms covered
#print axioms declared
#print axioms actual
#print axioms noClosed
end Right.Kept3
