import research.UK3.Morphism

/-! Usage under a signature morphism. The demand of the image of each global is
weighted by the use of that global, exactly as for local variables. -/
namespace UK3
open UK2
open YutaUsage (D Q Mode Fits Rig rank)

variable {d e : Env} {abs : String → Bool} {θ : SigMap} {g h : Ctx} {F : Uses → Uses}

/-- `F` translates uses over `g` and the globals of `d` into uses over the
image of `g` and the globals of `e`. A global that is only mentioned in types
needs no accounted image. -/
structure Flow (d e : Env) (θ : SigMap) (g : Ctx) (F : Uses → Uses) : Prop where
  linear : Linear F
  vars : ∀ i b, g[i]? = some b → F (delta i) = delta i
  globals : ∀ a i, (a,i) ∈ d.globals.zipIdx → a.binding.mode.consumes = true →
    Spends e (g.map θ.binder) (θ.glob a.name) (F (delta (g.length+i)))
  capture : ∀ u, Capture (resources d g) u → Capture (resources e (g.map θ.binder)) (F u)

theorem SigMap.Closed.lift (cl : θ.Closed) (n key) : UK2.lift n (θ.glob key) = θ.glob key := by
  rw [← runShift]; exact cl key _

theorem Flow.next (cl : θ.Closed) (sig : Signature e) (w : Flow d e θ g F) (b : Binder) :
    Flow d e θ (b::g) (extend F) := by
  refine ⟨w.linear.extendUp,?_,?_,?_⟩
  · intro i c found
    cases i with
    | zero => exact deltaHead w.linear
    | succ i => rw [deltaSucc,extendInsert,w.vars i c (by simpa using found)]
  · intro a i mem use
    rw [List.length_cons,Nat.succ_add,deltaSucc,extendInsert,List.map_cons,← cl.lift 1]
    exact weakenUse sig (w.globals a i mem use) _
  · intro u cap i c found
    cases i with
    | zero =>
      simp [resources] at found
      subst c
      exact cap 0 b rfl
    | succ i => exact w.capture (tail u) (fun j c f => cap (j+1) c f) i c found

namespace Morphism

theorem fieldModes (key : String) (r : Row) :
    ((θ.row r).fields.map (Field.binding (θ.fam key))).map Binder.mode =
      (r.fields.map (Field.binding key)).map Binder.mode := by
  simp [SigMap.row,List.map_map,Function.comp_def,SigMap.fieldBinding,SigMap.binder]

/-- The usage half of the same theorem. -/
theorem spends (w : Morphism d e abs θ) (sig : Signature e) {t u} (j : Spends d g t u)
    (ok : avoids abs t = true) (f : Flow d e θ g F) (hi : Usage.Upper (resources d g) u) :
    Spends e (g.map θ.binder) (θ.act t) (F u) := by
  have cl := w.closed
  induction j using Spends.rec
    (motive_2 := fun g modes xs u _ => ∀ {F}, (∀ x ∈ xs, avoids abs x = true) → Flow d e θ g F →
      Usage.Upper (resources d g) u → Actuals e (g.map θ.binder) modes (xs.map θ.act) (F u))
    (motive_3 := fun g key cs u _ => ∀ {F}, (∀ z ∈ cs, avoids abs z.2.2 = true) → Flow d e θ g F →
      Usage.Upper (resources d g) u → Alternatives e (g.map θ.binder) (θ.fam key) (θ.cases cs) (F u))
    generalizing F with
  | @var g i b found =>
    rw [SigMap.act,f.vars i b found]
    exact .var (b := θ.binder b) (by simp [found])
  | @global a i key g mem eq =>
    subst key
    rw [SigMap.act]
    apply f.globals a i mem
    have m : (resources d g)[g.length+i]? = some a.binding := by
      rw [resources,List.getElem?_append_right (by omega)]
      simp [List.mem_zipIdx_iff_getElem?.mp mem]
    have k := hi _ _ m
    simp only [delta,beq_self_eq_true,ite_true] at k
    cases eq : a.binding.mode with
    | pass => rfl
    | index => rw [eq] at k; contradiction
  | univ => rw [f.linear.empty]; simp only [SigMap.act]; exact .univ
  | pi => rw [f.linear.empty]; simp only [SigMap.act]; exact .pi
  | sigma => rw [f.linear.empty]; simp only [SigMap.act]; exact .sigma
  | fam => rw [f.linear.empty]; simp only [SigMap.act]; exact .fam
  | lam _ close capture body =>
    simp only [avoids,Bool.and_eq_true] at ok
    simp only [SigMap.act]
    exact .lam (body ok.2 (f.next cl sig _) (hi.bind close)) close (fun k => f.capture _ (capture k))
  | app fn view _ _ l r =>
    simp only [avoids,Bool.and_eq_true] at ok
    have v := SigMap.join cl view.meaning
    rw [SigMap.act] at v
    rw [SigMap.act,f.linear.add]
    exact .app (w.typed sig fn ok.1) (.joined v) (l ok.1 f hi.left) (r (by simp [ok.2]) f hi.right)
  | pack view _ ih =>
    simp only [avoids,Bool.and_eq_true] at ok
    have v := SigMap.join cl view.meaning
    simp only [SigMap.act] at v ⊢
    exact .pack (.joined v) (ih (by simp [ok.1.2,ok.2]) f hi)
  | split term view _ _ l r x body =>
    simp only [avoids,Bool.and_eq_true] at ok
    have v := SigMap.join cl view.meaning
    rw [SigMap.act] at v
    rw [SigMap.act,f.linear.add]
    exact .split (w.typed sig term ok.1.1) (.joined v) (x ok.1.1 f hi.left)
      (body ok.2 ((f.next cl sig _).next cl sig _) ((hi.right.bind l).bind r)) l r
  | intro found tag _ args =>
    obtain ⟨f',found',tag'⟩ := w.row found tag
    rw [SigMap.act]
    refine .intro found' tag' ?_
    rw [fieldModes]
    exact args (by simpa [avoids] using ok) f hi
  | @elim key f0 p bs g x u m v found lp lb _ _ hx hs =>
    simp only [avoids,Bool.and_eq_true,Bool.not_eq_true',List.all_map,List.all_eq_true,
      Function.comp_apply,id_eq] at ok
    obtain ⟨f',found',_,rows⟩ := w.families _ _ found
    simp only [ok.1.1.1,Bool.false_eq_true,ite_false] at rows
    have z := hs (fun z mem => ok.1.2 _ (mem_zip_arm mem)) f hi.right
    rw [SigMap.casesZip,← rows] at z
    rw [SigMap.act,f.linear.add]
    exact .elim found' (by simpa [rows] using lp) (by simpa [rows] using lb) (hx ok.2 f hi.left) z
  | nil =>
    rename_i _ f _
    rw [f.linear.empty]
    exact .nil
  | cons _ _ x xs =>
    rename_i _ ok f hi
    rw [f.linear.add,f.linear.scale]
    exact .cons (fun c => x c (ok _ (List.mem_cons_self ..)) f (hi.left.arg c))
      (xs (fun x mem => ok x (List.mem_cons_of_mem _ mem)) f hi.right)
  | empty => exact .empty
  | branch scope _ paid _ arm rest =>
    rename_i _ ok f hi
    exact .branch (SigMap.onScope cl scope) (arm (ok _ (List.mem_cons_self ..)) f (hi.arm paid))
      (f.linear.arms paid) (rest (fun x mem => ok x (List.mem_cons_of_mem _ mem)) f hi)

#print axioms spends
end Morphism

/-! Weighted sums over the globals -/

/-- `vs` lists the demand of the image of each global, newest first. -/
def wire : List Uses → Uses → Uses
  | [],_ => zero
  | v::vs,u => plus (times (u 0) v) (wire vs (tail u))

theorem zeroScale (u : Uses) : times 0 u = zero := funext fun _ => Rig.zm _
theorem oneScale (u : Uses) : times 1 u = u := funext fun _ => Rig.om _
theorem scaleZero (a : D) : times a zero = zero :=
  funext fun _ => (show a * 0 = 0 by rw [Rig.mc,Rig.zm])

theorem wireZero (vs) : wire vs zero = zero := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    rw [wire,show zero 0 = (0 : D) from rfl,zeroScale,zeroPlus,show tail zero = zero from rfl,ih]

theorem wireLinear (vs : List Uses) : Linear (wire vs) where
  empty := wireZero vs
  add := by
    induction vs with
    | nil => intros; exact (zeroPlus zero).symm
    | cons v vs ih =>
      intro u w
      rw [wire,show tail (plus u w) = plus (tail u) (tail w) from rfl,ih,wire,wire]
      funext i
      simp only [plus,times]
      rw [Rig.mc,Rig.dist,Rig.mc (v i),Rig.mc (v i),Rig.aa,Rig.aa]
      congr 1
      rw [← Rig.aa,← Rig.aa]
      congr 1
      exact Rig.ac _ _
  scale := by
    induction vs with
    | nil => intro a _; exact (scaleZero a).symm
    | cons v vs ih =>
      intro a u
      rw [wire,show tail (times a u) = times a (tail u) from rfl,ih,wire]
      funext i
      simp only [plus,times]
      rw [Rig.dist,Rig.ma]
  arms := by
    induction vs with
    | nil => intro _ _ _ _ i c; change FitsArm _ 0 0; simp [FitsArm,show rank 0 = 0 by rfl]
    | cons v vs ih =>
      intro ms b k paid i c
      have tl := ih (b := tail b) (k := tail k) (fun j => paid (j+1)) i c
      have hd := (paid 0 c).scale ((v i).get c)
      rw [Rig.mc,Rig.mc ((v i).get c)] at hd
      exact hd.add tl

theorem tailHead : tail (delta 0) = zero := by funext i; simp [delta,tail,zero]
theorem tailDelta (i) : tail (delta (i+1)) = delta i := by funext j; simp [delta,tail]

/-- The part of a morphism that concerns declarations. Families are declared
before every global, so what fills the globals does not matter here. -/
def Families (d e : Env) (abs : String → Bool) (φ : String → String) : Prop :=
  ∀ glob key f, family d key = .ok f → ∃ f', family e (φ key) = .ok f' ∧
    f'.indices = f.indices.map (SigMap.act ⟨φ,glob⟩) ∧
    (if abs key then f.rows = [] else f'.rows = f.rows.map (SigMap.row ⟨φ,glob⟩))

/-- A telescope of globals, filled from the oldest. The image of each may use
the target, and its type is read after filling the older ones. Holes,
definitions and the parts of a Spec are all entries of such a telescope. -/
inductive Filled (d e : Env) (abs : String → Bool) : List Entry → SigMap → List Uses → Prop where
  | nil : Families d e abs φ → Filled d e abs [] ⟨φ,.global⟩ []
  | cons {es : List Entry} {θ : SigMap} {vs : List Uses} {a : Entry} {x : Expr} {v : Uses} :
      Filled d e abs es θ vs → Delta.Fresh es a.name →
      (∃ s, Judges {d with globals := es} [] a.binding.ty s) →
      Judges e [] x (θ.act a.binding.ty) →
      (a.binding.mode.consumes = true → Spends e [] x v) →
      (a.binding.mode.weight.get 0 = .many → Capture (resources e []) v) →
      Filled d e abs (a::es) ⟨θ.fam,fun k => if k = a.name then x else θ.glob k⟩ (v::vs)

/-- A name that was not declared cannot occur. -/
theorem SigMap.unaffected {t a : Expr} {key : String} (j : Judges d g t a)
    (fresh : Delta.Fresh d.globals key) (θ : SigMap) (x : Expr) :
    SigMap.act ⟨θ.fam,fun k => if k = key then x else θ.glob k⟩ t = θ.act t := by
  let η : SigMap := ⟨θ.fam,fun k => if k = key then x else θ.glob k⟩
  change η.act t = θ.act t
  induction j using Judges.rec
    (motive_2 := fun _ _ _ xs _ => xs.map η.act = xs.map θ.act)
    (motive_3 := fun _ _ _ cs _ => (cs.map (fun x => x.2.2)).map η.act =
      (cs.map (fun x => x.2.2)).map θ.act) with
  | global mem eq =>
    have neq := fresh _ (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp mem))
    subst_vars
    simp [SigMap.act,η,neq]
  | elim f routes arms _ _ _ _ l r w =>
    have cut : ∀ (rs : List (Row × Nat)) (p : Routes) (bs : List Expr),
        rs.length = bs.length → p.length = bs.length →
        ((rs.zip (p.zip bs)).map (fun x => x.2.2)) = bs := by
      intro rs
      induction rs with
      | nil => intros p bs h _; cases bs <;> simp_all
      | cons x xs ih =>
        intro p bs h k
        cases p <;> cases bs <;> simp_all
    rw [cut _ _ _ (by simpa using arms.symm) (routes.trans arms.symm)] at w
    simp only [SigMap.act,l,r,w]
    rfl
  | _ => simp_all only [SigMap.act,List.map_cons,List.map_nil,List.cons.injEq] <;> rfl

namespace Filled
variable {es : List Entry} {vs : List Uses} {ρ : SigMap}

theorem typesKept (w : Filled d e abs es ρ vs) : ∀ a ∈ es, ∀ key, Delta.Fresh es key →
    ∀ (η : SigMap) x, SigMap.act ⟨η.fam,fun k => if k = key then x else η.glob k⟩ a.binding.ty =
      η.act a.binding.ty := by
  induction w with
  | nil => intro a mem; cases mem
  | cons _ _ ty _ _ _ ih =>
    intro b mem key fresh η y
    have old := fun c m => fresh c (List.mem_cons_of_mem _ m)
    rcases List.mem_cons.mp mem with rfl | mem
    · obtain ⟨_,j⟩ := ty
      exact SigMap.unaffected j old η y
    · exact ih b mem key old η y

theorem families (w : Filled d e abs es ρ vs) : Families d e abs ρ.fam := by
  induction w with
  | nil h => exact h
  | cons _ _ _ _ _ _ ih => exact ih

/-- A filled telescope is a morphism. -/
theorem morphism (w : Filled d e abs es ρ vs) : Morphism {d with globals := es} e abs ρ := by
  induction w with
  | nil h => exact ⟨fun _ _ => runGlobal _ _,by simp,h _⟩
  | cons old fresh ty j _ _ ih =>
    refine ⟨?_,?_,old.families _⟩
    · intro key s
      simp only
      split
      · exact Delta.bound j s
      · exact ih.closed key s
    · intro b mem
      rcases List.mem_cons.mp mem with rfl | mem
      · obtain ⟨_,ty⟩ := ty
        rw [SigMap.unaffected ty fresh]
        simpa using j
      · rw [old.typesKept b mem _ fresh]
        simpa [fresh b mem] using ih.globals b mem

theorem closedFlow (w : Filled d e abs es ρ vs) :
    Flow {d with globals := es} e ρ [] (wire vs) := by
  induction w with
  | nil =>
    refine ⟨wireLinear _,by simp,by simp,?_⟩
    intro _ _ i c _
    exact .inr rfl
  | @cons es θ vs a x v old fresh ty j paid kept ih =>
    refine ⟨wireLinear _,by simp,?_,?_⟩
    · intro b i mem use
      cases i with
      | zero =>
        have eq : b = a := by simpa using (List.mem_zipIdx_iff_getElem?.mp mem).symm
        subst eq
        have out := paid use
        rw [show wire (v::vs) (delta (([] : Ctx).length+0)) = v by
          rw [wire,show delta (([] : Ctx).length+0) 0 = (1 : D) from rfl,oneScale]
          erw [tailHead]
          rw [wireZero,plusComm,zeroPlus]]
        simpa using out
      | succ i =>
        have found : es[i]? = some b := by simpa using List.mem_zipIdx_iff_getElem?.mp mem
        have neq := fresh b (List.mem_of_getElem? found)
        have out := ih.globals b i (List.mem_zipIdx_iff_getElem?.mpr found) use
        rw [show wire (v::vs) (delta (([] : Ctx).length+(i+1))) = wire vs (delta (([] : Ctx).length+i)) by
          simp only [List.length_nil,Nat.zero_add]
          rw [wire,tailDelta,show delta (i+1) 0 = (0 : D) from rfl,zeroScale,zeroPlus]]
        simpa [neq] using out
    · intro u cap i c found
      have tl := ih.capture (tail u) (fun j b f => cap (j+1) b (by simpa [resources] using f)) i c
        (by simpa [resources] using found)
      rcases tl with many | tl
      · exact .inl many
      · rcases cap 0 a.binding (by simp [resources]) with many | none
        · rcases kept many i c (by simpa [resources] using found) with many | none
          · exact .inl many
          · refine .inr ?_
            change (u 0).get 0 * (v i).get 0 + (wire vs (tail u) i).get 0 = 0
            rw [tl,none,Rig.mc,Rig.zm]; rfl
        · refine .inr ?_
          change (u 0).get 0 * (v i).get 0 + (wire vs (tail u) i).get 0 = 0
          rw [tl,none,Rig.zm]; rfl

end Filled

/-- `F` under the binders of a context. -/
def besides (F : Uses → Uses) : Nat → Uses → Uses
  | 0 => F
  | n+1 => extend (besides F n)

theorem Flow.over (cl : θ.Closed) (sig : Signature e) (w : Flow d e θ [] F) :
    ∀ g : Ctx, Flow d e θ g (besides F g.length)
  | [] => w
  | b::g => (Flow.over cl sig w g).next cl sig b

/-- Local demands are kept, and each global is replaced by its weighted demand. -/
theorem besidesAt (F : Uses → Uses) (n : Nat) (u : Uses) (i : Nat) :
    besides F n u i = if i < n then u i else F (fun j => u (n+j)) (i-n) := by
  induction n generalizing u i with
  | zero => simp [besides]
  | succ n ih =>
    cases i with
    | zero => simp [besides,extend,push]; rfl
    | succ i =>
      change besides F n (tail u) i = _
      rw [ih]
      simp only [Nat.succ_lt_succ_iff,Nat.succ_sub_succ,tail]
      congr 2
      funext j
      congr 1
      omega

/-- The theorem of this file: typing and usage through a filled telescope. -/
theorem Filled.preserves (w : Filled d e abs d.globals θ vs) (sig : Signature e) {t a u}
    (j : Judges d g t a) (s : Spends d g t u) (ok : avoids abs t = true)
    (hi : Usage.Upper (resources d g) u) :
    Judges e (g.map θ.binder) (θ.act t) (θ.act a) ∧
      Spends e (g.map θ.binder) (θ.act t) (besides (wire vs) g.length u) :=
  ⟨w.morphism.typed sig j ok,
    w.morphism.spends sig s ok (w.closedFlow.over w.morphism.closed sig g) hi⟩

#print axioms Filled.morphism
#print axioms Filled.preserves
end UK3
