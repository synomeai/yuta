import research.Right.Waiting3
import Yuta.Surface.Cases

/-! A case request escapes from below a binder of an empty type. The waiting
function has a meaning conditional on that binder, but no closed inhabitant
can be supplied at the outer case. -/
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

def opened : Bool := match request with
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

theorem cannotKeepClosed : ∃ t a ws, request = .error (.open_ t a ws) ∧
    ¬ ∀ f ∈ (before.keep ws).waiting, ∃ u, Shut u ∧ El s.fams u f.type := by
  have h := actual
  unfold opened at h
  split at h
  · rename_i t a f q
    simp only [Bool.and_eq_true,beq_iff_eq] at h
    refine ⟨t,a,[f],q,fun all => ?_⟩
    have member := all f (.head _)
    rw [h.1.1.2] at member
    exact noClosed member
  · cases h

theorem waitPlain (i : Nat) : Plain (waitName i) := by
  constructor
  · intro j e
    have p : (toString j).toList = 'f' :: 'n' :: (toString i).toList := by
      simpa [waitName,freshName] using congrArg String.toList e.symm
    have d := Nat.isDigit_of_mem_toDigits (b := 10) (by omega) (by omega)
      (show 'f' ∈ Nat.toDigits 10 j by
        have : (toString j).toList = Nat.toDigits 10 j := by simp [toString,Nat.repr]
        rw [← this,p]; exact .head _)
    revert d; decide
  · intro j e
    have p := congrArg String.toList e
    simp [waitName,partName] at p

def θ : SigMap := {glob := fun _ => z}
def live (k : String) := Plain k ∨ k = freshName 0

theorem noGood : ∃ t a ws, request = .error (.open_ t a ws) ∧
    ∀ M η, η.fam = θ.fam → Made M view (before.keep ws) → ¬ Good M η s view (before.keep ws) := by
  have h := actual
  unfold opened at h
  split at h
  · rename_i t a f q
    simp only [Bool.and_eq_true,beq_iff_eq] at h
    refine ⟨t,a,[f],q,?_⟩
    intro M η fam made good
    have l := made.plain f.name (h.2.symm ▸ waitPlain 0)
    have j := good.typed ⟨f.name,⟨reuse,f.type⟩,.external⟩ (.head _) rfl l
    change El s.fams (η.glob f.name) (η.act f.type) at j
    rw [h.1.1.2] at j
    refine noClosed ⟨_,good.right.names.closed.glob f.name,?_⟩
    simpa [SigMap.act,impossibleType,N,void,fam,θ] using j
  · cases h

private theorem lookupMem {α : Type} {k : String} {x : α} :
    ∀ {xs : List (String × α)}, xs.lookup k = some x → (k,x) ∈ xs
  | [],h => by cases h
  | (j,y)::xs,h => by
    rw [List.lookup_cons] at h
    split at h
    · rename_i e; cases h; cases eq_of_beq e; exact .head _
    · exact .tail _ (lookupMem h)

/-- Even the previous premise Filled holds for the escaped table. At
    registration time the variable x provides a constant function into E. -/
theorem filled : ∃ t a f, request = .error (.open_ t a [f]) ∧ Filled s [f] := by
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
  refine ⟨known,fun _ => .inl,?_,?_,?_,fun _ h => (by cases h),?_,?_⟩
  · intro i p
    rcases p with h|e
    · exact (h.1 i rfl).elim
    · cases freshInj e; exact Nat.zero_lt_one
  · intro i p
    exact p.elim (fun h => (h.2 i rfl).elim) (fun e => (freshPart e.symm).elim)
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

theorem zv : El s.fams z N :=
  El.intro declared rfl (key := "N") (f := n) (j := 0) (r := ⟨[],[]⟩) (ys := []) rfl rfl trivial

theorem good : Good live θ s view before := by
  refine ⟨⟨⟨?_,fun _ _ _ h => by cases h⟩,fun _ _ h => (by cases h),?_,?_,fun _ _ _ h => by cases h⟩,
    fun _ h => (by cases h),?_,?_⟩
  · exact ⟨fun _ _ => (by simp [θ,z]),fun _ _ h => (by cases h),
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
    simpa [θ,N,SigMap.act] using zv
  · intro x m
    simp only [view,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl
    · simpa [θ,N,SigMap.act] using zv
    · have te : Ty s.fams void := Ty.fam declared rfl (f := empty) rfl trivial
      have ta : Ty s.fams impossibleType := .pi zv.ty fun _ _ _ => by simpa [void,subst,mapVars] using te
      simp [ignoreArg,ignoreType,impossibleType,void,N,z,θ,SigMap.act]
      exact El.lam (Ty.pi ta fun _ _ _ => by simpa [N,subst,mapVars] using zv.ty)
        (fun x sh j => (noClosed ⟨x,sh,j⟩).elim)

theorem notInterpreted (T : List Reread.Waiting → Prop) (start : T []) :
    ¬ InterpretsOpen s compareBody view live θ T := by
  obtain ⟨t,a,ws,q,bad⟩ := noGood
  intro h
  obtain ⟨M,η,_,_,ex,m,g,_⟩ :=
    h live θ before t a ws start (fun _ l => l) (.refl _ _) made good q
  exact bad M η ex.fam m g

private theorem allSuccess (f : String → R Bool) (xs : List String) (v : View) (c : Case)
    (h : ∀ k, f k v c = .ok (true,c)) : xs.allM f v c = .ok (true,c) := by
  induction xs with
  | nil => rfl
  | cons k ks ih =>
    rw [List.allM]
    change Except.bind (f k v c) _ = _
    rw [h]
    exact ih

theorem covered : Covered compareBody view before := by
  have h : (everywhere 256 compareBody view before).isOk = true := by
    cbv
    rw [allSuccess]
    · cbv
      rw [allSuccess]
      · cbv
      · intro k
        simp only [List.lookup_cons]
        cases hx : (k == "x") <;> cases hn : (k == "n") <;> cases hh : (k == "h") <;> cbv
    · intro k
      simp only [List.lookup_cons]
      cases hx : (k == "x") <;> cases hn : (k == "n") <;> cases hh : (k == "h") <;> cbv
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

/- Plain also admits a kernel reference to the name about to be allocated.
    This probes enter's interface, independent of the parser and builder. -/
section
open Waiting3.Example (v c constZ A atZ)
def aliasMap : SigMap := {glob := fun _ => constZ}

theorem nameClash :
    UK3.In Plain 0 (.global (waitName 0)) ∧
    El s.fams (aliasMap.act (.global (waitName 0))) (aliasMap.act A) ∧
    (enter {} "test" v (.lam {} ps (branch "S")) [] A (.global (waitName 0)) [] v c).isOk = true ∧
    atZ (branch "S") = some (.con "S" []) ∧
    compute (.app (aliasMap.act (.global (waitName 0))) z) = .ok z := by
  refine ⟨waitPlain 0,?_,by cbv,Waiting3.Example.different.2,?_⟩
  · have ty : Ty s.fams A := .pi zv.ty fun _ _ _ => by simpa [N,subst,mapVars] using zv.ty
    have j : El s.fams constZ A := El.lam ty fun _ _ _ => by simpa [N,z,subst,mapVars] using zv
    simpa [aliasMap,A,N,SigMap.act] using j
  · rw [SigMap.act]
    cbv
end

#print axioms nameClash
#print axioms filled
#print axioms emptyConclusionFails
#print axioms made
#print axioms good
#print axioms noGood
#print axioms notInterpreted
#print axioms covered
#print axioms declared
#print axioms actual
#print axioms noClosed
#print axioms cannotKeepClosed
end Right.Kept3
