import research.Right.Outer

/-! Lift the nested counterexample to the quantifiers of WithFunctions.
All waits visible to check after the declaration parameters have been
introduced are inhabited. The hidden never occurs in equal.holds. -/
namespace Right.Fill
open Surface Surface.Reread
open UK2 (Expr)
open UK3 (In)
open _root_.Param (Sig Declared)
open OneContext.Moves (Ev)
open Meaning (evalAt)

/-- Follow exactly the parameter prefix of enter. -/
def afterParams (s : Sig) (own u : View) (b : Syn) :
    List String → Expr → List (String × Expr × Expr) → Case → Prop
  | [],a,vars,c => Feasible s {own with vars} b a c
  | x::xs,a,vars,c => ∃ k m X B d, settle a u c = .ok (.pi k m X B,d) ∧
      let y := Expr.global (freshName c.next)
      afterParams s own u b xs (UK2.subst [y] B) ((x,y,X)::vars) (c.more X)

/-- The proposed additional requirement at the outer check boundary. -/
def Top (s : Sig) (M : Marks) (all : List Module) (views : Views₀) : Prop :=
  ∀ {θ c m v x f m' d b}, views θ c m v → Names v x f →
    Meaning.body all m x = some (m',d) → d.body = some b → noFn b = false →
    ∃ θ' c' own a t, views θ' c' m' own ∧ IsTy s (One θ') Plain a ∧
      Ev (θ.act f.ty) (θ'.act a) ∧ In Plain 0 t ∧ Ev (θ.act (.global f.key)) (θ'.act t) ∧
      ∃ p name u r, Here s M Plain θ' u c' ∧ enter p name own b (d.params.map nameOf) a t [] u c' = .ok r ∧
        afterParams s own u b (d.params.map nameOf) a [] c'

def WithTop : Prop := ∀ {s : Sig} {M : Marks} {all : List Module} {views : Views₀},
  Declared s → s.holes = [] → Compared s M all views → Top s M all views →
  ∀ {θ c m v x f p ts N w}, views θ c m v → Names v x f →
    evalAt all N m [] (.name p x ts) = some w →
    ∀ K, At s M all K w (θ.act (.global f.key)) (θ.act f.ty)
end Right.Fill

namespace Right.Nested
open Surface UK2 Surface.Reread OneContext.Moves
open Right.Never (n e s declared nm src forceBody force arr fi fe z forceTerm fv zv okOf)
open Right.Outer (outer l A)
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

def fn : FnDecl := {Never.fn with out := some (.arrow {} false
  [.mk {} none "" (some (nm "N"))] (nm "N")), body := some outer}
def mods : List Module := [{pos := {}, name := "M", role := .library, items := [
  .fn fn, .fn force,
  .data {pos := {},name := "N",info := true,ctors := some [⟨{},"Z",[],none,none⟩,⟨{},"S",[],none,none⟩]},
  .data {pos := {},name := "E",info := true,ctors := some []}]}]
def info : FnInfo := {Never.info with ty := A}
def entry : FnEntry := {Never.entry with decl := fn, state := .done info}
def world : World := {Never.world with fns := [("M.bad",entry),("M.force",fe)]}
def v : View := {Never.v with w := world, all := mods}
def c := startOf world
def θ : SigMap := {glob := fun k => if k == "M.force" then forceTerm else l}
def pc : Piece := ⟨mods,world,θ⟩
def M := marksOf [pc]
def vs : Views₀ := fun t a m u => t = θ ∧ a = c ∧ m = "M" ∧ u = v

theorem known : Known v c.env.families :=
  ((known? v (fun _ => rfl) world.env.families rfl).get (by decide +kernel)).proof
theorem marked : Marked M θ v c.env.families :=
  ((marked? [pc] pc (.head _) v rfl).get (by decide +kernel)).proof

theorem lv : El s.fams l A := by
  simpa [Never.θ,l,A,z,SigMap.act] using Outer.typed.mean _ rfl
theorem here : Here s M Plain θ v c := by
  refine ⟨⟨known,fun _ h => h,fun i h => (h.1 i rfl).elim,fun i h => (h.2 i rfl).elim,
    fun _ h => (by cases h),fun _ h => (by cases h),fun _ h => (by cases h),fun _ h => (by cases h)⟩,
    ⟨⟨⟨?_,fun _ _ _ h => (by cases h)⟩,fun _ _ h => (by cases h),?_,?_,?_⟩,
      fun _ h => (by cases h),fun _ h => (by cases h),fun _ h => (by cases h)⟩,marked⟩
  · refine ⟨?_,idSteady.args,idSteady.types,idSteady.even,fun _ _ _ => rfl⟩
    intro k σ
    simp only [θ]
    split <;> simp [l,forceTerm,z,arr,UK3.up]
  · intro k b f h
    have m := lookupMem h
    change (k,b,f) ∈ [("E",true,e.shape),("N",true,n.shape)] at m
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at m
    rcases m with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
    · refine ⟨e,rfl,(First.none rfl).front,fun _ => rfl,fun _ => ⟨rfl,?_⟩,.nil⟩
      intro j x y a; cases j <;> cases a
    · refine ⟨n,rfl,(First.none rfl).front,fun _ => rfl,fun _ => ⟨rfl,?_⟩,.nil⟩
      intro j x y a b
      match j with
      | 0 | 1 => cases a; cases b; exact ⟨.nil,.nil⟩
      | _+2 => cases a
  · intro i m b f _
    change i ∈ Never.world.insts at m
    simp only [Never.world,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl <;> exact (by simp [Vals])
  · intro k a f m h
    change (k,a) ∈ world.fns at m
    simp only [world,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at m
    rcases m with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · cases h; simpa [info,Never.info,θ,l,A,z,SigMap.act] using lv
    · cases h; simpa [fi,θ,forceTerm,arr,SigMap.act] using fv

theorem choices {x f} (h : Names v x f) :
    (x = "bad" ∧ f = info) ∨ (x = "force" ∧ f = fi) := by
  obtain ⟨m,d,k,a,o,i,t,j⟩ := h
  obtain ⟨u,r,p,rfl⟩ := ownerMem o
  change u ∈ mods at r
  unfold mods at r
  simp only [List.mem_singleton] at r
  subst u
  simp at p
  change (k,a) ∈ world.fns at i
  simp only [world,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at i
  rcases p with rfl|rfl <;> cases o <;> rcases i with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> cases t
  · exact .inl ⟨rfl,rfl⟩
  · change "M.force" = "M.bad" at j; contradiction
  · change "M.bad" = "M.force" at j; contradiction
  · exact .inr ⟨rfl,rfl⟩

theorem filled : Fill.Feasible s v outer A c := Outer.filledOf (by cbv)

theorem skipped : (enter {} "bad" v outer [] A l [] v c).isOk = true := by cbv
theorem forceEntered : (enter {} "force" v forceBody ["f"] fi.ty forceTerm [] v c).isOk = true := by cbv

theorem comparedBad : Compared s M mods vs where
  here := by rintro _ _ _ _ ⟨rfl,rfl,rfl,rfl⟩; exact ⟨rfl,rfl,here⟩
  names := by
    rintro _ _ _ _ _ _ ⟨rfl,rfl,rfl,rfl⟩ nm
    rcases choices nm with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
  told := by
    rintro _ _ _ _ _ _ _ _ _ ⟨rfl,rfl,rfl,rfl⟩ nm hb db
    right
    rcases choices nm with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · obtain ⟨y,hy⟩ := okOf skipped
      change some ("M",fn) = _ at hb
      cases hb; cases db
      refine ⟨θ,c,v,info.ty,l,⟨rfl,rfl,rfl,rfl⟩,⟨inOf _ (by decide +kernel),fun _ h => ?_⟩,.refl _,inOf _ (by decide +kernel),?_,{},"bad",v,y,here,hy⟩
      · cases h; simpa [info,Never.info,θ,A,SigMap.act] using lv.ty
      · rw [SigMap.act]; simp [info,Never.info,θ,l,A,z,SigMap.act]; exact .refl _
    · obtain ⟨y,hy⟩ := okOf forceEntered
      change some ("M",force) = _ at hb
      cases hb; cases db
      refine ⟨θ,c,v,fi.ty,forceTerm,⟨rfl,rfl,rfl,rfl⟩,⟨inOf _ (by decide +kernel),fun _ h => ?_⟩,.refl _,inOf _ (by decide +kernel),?_,{},"force",v,y,here,hy⟩
      · cases h; simpa [fi,θ,arr,SigMap.act] using fv.ty
      · simp [fi,θ,forceTerm,arr,z,SigMap.act]; exact .refl _

theorem badName : Names v "bad" info :=
  ⟨"M",fn,"M.bad",entry,rfl,.head _,rfl,rfl⟩

theorem top : Fill.Top s M mods vs := by
  rintro _ _ _ _ _ _ _ _ _ ⟨rfl,rfl,rfl,rfl⟩ nm hb db no
  rcases choices nm with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · obtain ⟨y,hy⟩ := okOf skipped
    change some ("M",fn) = _ at hb
    cases hb; cases db
    refine ⟨θ,c,v,A,l,⟨rfl,rfl,rfl,rfl⟩,⟨inOf _ (by decide +kernel),fun _ h => ?_⟩,.refl _,
      inOf _ (by decide +kernel),?_,{},"bad",v,y,here,hy,filled⟩
    · cases h; simpa [θ,A,SigMap.act] using lv.ty
    · simp [info,Never.info,θ,l,A,z,SigMap.act]; exact .refl _
  · change some ("M",force) = _ at hb
    cases hb; cases db; cases no

theorem refute : ¬ Fill.WithTop := by
  intro claim
  let f := Meaning.Val.fn "M" [] ["u"] src
  have ev : Meaning.evalAt mods 3 "M" [] (nm "bad") = some f := by cbv
  have h := claim declared rfl comparedBad top (θ := θ) (c := c) (v := v)
    ⟨rfl,rfl,rfl,rfl⟩ badName ev (Reread.cost 4 + 1)
  have ap : Meaning.applyAt mods 4 f [.con "Z" []] = some (.con "S" []) := by cbv
  have arg : At s M mods (0 + Reread.cost 4) (.con "Z" []) z (.fam "N" []) := by
    rw [At.eq]
    exact .con (g := n) (r := ⟨[],[]⟩) (.refl _) (.refl _)
      (marked.names (world.insts.head (by decide)) (.head _) "Z" 0 (.head _)) rfl rfl .nil
  have j : At s M mods (Reread.cost 4 + 1) f l A := by simpa [θ,info,Never.info,l,A,z,SigMap.act] using h
  have bad := j.app (J := 0) (by omega) (u := z) (fun _ => by simp [z]) zv arg ap
  rw [At.eq] at bad
  cases bad with
  | con _ eq mk =>
    have e := Ev.beta.symm.trans eq
    simp [subst,mapVars,z] at e
    obtain ⟨rfl,rfl,_⟩ := e.ofIntro
    have : "S" = "Z" := marked.same (world.insts.head (by decide)) (.head _) "Z" "S" 0 (.head _) mk
    contradiction

#print axioms refute
end Right.Nested
