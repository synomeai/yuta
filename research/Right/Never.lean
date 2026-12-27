import research.Right.Claims

/-! A closed counterexample to Right.WithFunctions.  The reader skips a
comparison using a local function with no possible implementation.
No assumption about the partial parser or builder is made. -/
namespace Right.Never
open Surface UK2 Surface.Reread OneContext.Moves
open _root_.Param (Sig Decl Declared)

def n : Decl := ⟨"N",0,some [],⟨[],[⟨[],[]⟩,⟨[],[]⟩]⟩⟩
def e : Decl := ⟨"E",0,some [],⟨[],[]⟩⟩
def s : Sig := {fams := [e,n]}
theorem declared : Declared s := by
  have h : Declared ({fams := [n]} : Sig) := by
    refine .data (f := n) .nil ⟨by decide,rfl,rfl⟩ (by decide) (by cbv) trivial trivial ?_
    intro r m
    simp [n] at m
    subst r
    exact _root_.Param.Insts.nil
  exact .data (f := e) h ⟨by decide,rfl,rfl⟩ (by decide) (by cbv) trivial trivial (fun _ m => by cases m)

def nm (x : String) : Syn := .name {} x []
/-- rewrite match force(fn(x) { match x { Z => Z; S => Z; } }) {}; S -/
def src : Syn :=
  .rewrite {} false (.cases {} (.call {} (nm "force") [
    .lam {} [.mk {} none "x" none] (.cases {} (nm "x") ""
      [(.ctor {} "Z" [],nm "Z"),(.ctor {} "S" [],nm "Z")])]) "" []) (nm "S")
def forceBody : Syn := .call {} (nm "f") [nm "Z"]
def force : FnDecl := {pos := {}, name := "force", law := false, out := some (nm "E"), params := [.mk {} none "f" (some (.arrow {} false [.mk {} none "" (some (nm "N"))] (nm "E")))], body := some forceBody}
def fn : FnDecl := {pos := {}, name := "bad", law := false, out := some (nm "N"), body := some src}
def mods : List Module := [{pos := {}, name := "M", role := .library, items := [
  .fn fn, .fn force,
  .data {pos := {},name := "N",info := true,ctors := some [⟨{},"Z",[],none,none⟩,⟨{},"S",[],none,none⟩]},
  .data {pos := {},name := "E",info := true,ctors := some []}]}]
def info : FnInfo := ⟨"M.bad",[],false,.fam "N" []⟩
def entry : FnEntry := {decl := fn, scope := ["M"], state := .done info}
def arr : Expr := .pi .many reuse (.fam "N" []) (.fam "E" [])
def fi : FnInfo := ⟨"M.force",["f"],false,.pi .many reuse arr (.fam "E" [])⟩
def fe : FnEntry := {decl := force, scope := ["M"], state := .done fi}
def world : World := {
  env := { families := [("E",true,e.shape),("N",true,n.shape)] }
  insts := [⟨.mk "M.N" [],"M","N",[],true,[("Z",0),("S",1)],false⟩,
            ⟨.mk "M.E" [],"M","E",[],true,[],false⟩]
  fns := [("M.bad",entry),("M.force",fe)] }
def v : View := {w := world,all := mods,mods := ["M"]}
def c := startOf world
def z : Expr := .intro "N" 0 []
def forceTerm : Expr := .lam .many reuse arr (.app (.var 0) z)
def θ : SigMap := {glob := fun k => if k == "M.force" then forceTerm else z}
def pc : Piece := ⟨mods,world,θ⟩
def M := marksOf [pc]
def vs : Views₀ := fun t a m u => t = θ ∧ a = c ∧ m = "M" ∧ u = v
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
#eval match Reread.check deep src info.ty v c with
  | .error (.never ws) => s!"never {ws.length}"
  | .error (.wrong w) => w
  | _ => "other"

def attempt := enter {} "bad" v src [] info.ty z [] v c
theorem skipped : attempt.isOk = true := by cbv
theorem known : Known v c.env.families :=
  ((known? v (fun _ => rfl) world.env.families rfl).get (by decide +kernel)).proof
theorem marked : Marked M θ v c.env.families :=
  ((marked? [pc] pc (.head _) v rfl).get (by decide +kernel)).proof

theorem forceEntered : (enter {} "force" v forceBody ["f"] fi.ty forceTerm [] v c).isOk = true := by cbv

theorem zv : El s.fams z (.fam "N" []) :=
  El.intro declared rfl (key := "N") (f := n) (j := 0) (r := ⟨[],[]⟩) (ys := []) rfl rfl trivial

theorem fv : El s.fams forceTerm fi.ty := by
  have tn : Ty s.fams (.fam "N" []) := Ty.fam declared rfl (f := n) rfl trivial
  have te : Ty s.fams (.fam "E" []) := Ty.fam declared rfl (f := e) rfl trivial
  have ta : Ty s.fams arr := .pi tn fun _ _ _ => by simpa [subst,mapVars] using te
  refine El.lam (Ty.pi ta fun _ _ _ => by simpa [subst,mapVars] using te) ?_
  intro x _ h
  have k := h.app zv
  simpa [subst,mapVars,z,UK3.lift_zero] using k

theorem here : Here s M Plain θ v c := by
  refine ⟨⟨known,fun _ h => h,fun i h => (h.1 i rfl).elim,fun i h => (h.2 i rfl).elim,
    fun _ h => (by cases h),fun _ h => (by cases h),fun _ h => (by cases h),fun _ h => (by cases h)⟩,
    ⟨⟨⟨?_,fun _ _ _ h => (by cases h)⟩,fun _ _ h => (by cases h),?_,?_,?_⟩,
      fun _ h => (by cases h),fun _ h => (by cases h),fun _ h => (by cases h)⟩,marked⟩
  · refine ⟨?_,idSteady.args,idSteady.types,idSteady.even,fun _ _ _ => rfl⟩
    intro k σ
    simp only [θ]
    split <;> simp [forceTerm,z,arr,UK3.up]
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
    change i ∈ world.insts at m
    simp only [world,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl <;> exact (by simp [Vals])
  · intro k a f m h
    change (k,a) ∈ world.fns at m
    simp only [world,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at m
    rcases m with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · cases h; simpa [info,θ,SigMap.act] using zv
    · cases h; simpa [fi,θ,forceTerm,arr,SigMap.act] using fv

theorem choices {x f} (h : Names v x f) :
    (x = "bad" ∧ f = info) ∨ (x = "force" ∧ f = fi) := by
  obtain ⟨m,d,k,a,o,i,t,j⟩ := h
  obtain ⟨u,r,p,rfl⟩ := ownerMem o
  change u ∈ mods at r
  simp only [mods,List.mem_singleton] at r
  subst u
  simp only [List.mem_cons,List.not_mem_nil,or_false,Item.fn.injEq,reduceCtorEq] at p
  change (k,a) ∈ world.fns at i
  simp only [world,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at i
  rcases p with rfl|rfl <;> cases o <;> rcases i with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> cases t
  · exact .inl ⟨rfl,rfl⟩
  · change "M.force" = "M.bad" at j; contradiction
  · change "M.bad" = "M.force" at j; contradiction
  · exact .inr ⟨rfl,rfl⟩

theorem okOf {α β} {r : Except α β} (h : r.isOk = true) : ∃ x, r = .ok x := by
  cases r with
  | ok x => exact ⟨x,rfl⟩
  | error => cases h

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
      refine ⟨θ,c,v,info.ty,z,⟨rfl,rfl,rfl,rfl⟩,⟨by exact trivial,fun _ h => ?_⟩,.refl _,trivial,?_,{},"bad",v,y,here,hy⟩
      · cases h; simpa [info,θ,SigMap.act] using zv.ty
      · rw [SigMap.act]; simp [info,θ,z,SigMap.act]; exact .refl _
    · obtain ⟨y,hy⟩ := okOf forceEntered
      change some ("M",force) = _ at hb
      cases hb; cases db
      refine ⟨θ,c,v,fi.ty,forceTerm,⟨rfl,rfl,rfl,rfl⟩,⟨inOf _ (by decide +kernel),fun _ h => ?_⟩,.refl _,inOf _ (by decide +kernel),?_,{},"force",v,y,here,hy⟩
      · cases h; simpa [fi,θ,arr,SigMap.act] using fv.ty
      · simp [fi,θ,forceTerm,arr,z,SigMap.act]; exact .refl _

theorem badName : Names v "bad" info :=
  ⟨"M",fn,"M.bad",entry,rfl,.head _,rfl,rfl⟩

theorem runs : Meaning.evalAt mods 5 "M" [] (nm "bad") = some (.con "S" []) := by cbv

theorem refute : ¬ WithFunctions := by
  intro h
  have a := h declared rfl comparedBad (θ := θ) (c := c) (v := v) ⟨rfl,rfl,rfl,rfl⟩ badName runs 0
  rw [At.eq] at a
  cases a with
  | con _ eq mk =>
    simp only [θ,info,SigMap.act] at eq
    simp [z] at eq
    obtain ⟨rfl,rfl,_⟩ := eq.ofIntro
    have : "S" = "Z" := marked.same (world.insts.head (by decide)) (.head _) "Z" "S" 0 (.head _) mk
    contradiction

#print axioms refute
end Right.Never
