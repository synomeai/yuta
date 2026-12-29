import Yuta.Kernel.UK3.Similar
import Yuta.Kernel.UK2.Sharing
import Yuta.Kernel.Spec.Typing
import Yuta.Kernel.Parameters.Schema
import Yuta.Kernel.M1.Validity
import Yuta.Kernel.M1.Conversion
import Yuta.Kernel.UK3.Principal
import Yuta.Kernel.M1.Schema

namespace UK2.Shared
open UK3

/-- Pass the evaluated value straight to readback, without constructing a
plan for every request. Exhaustion leaves the decision to Direct. -/
def nfFast (t : Expr) (s : SN t) : Expr :=
  if UK2.normal true t then t else
  match computeAt limit t with
  | .ok v => v
  | .error _ => M1.Direct.normalize t s

@[csimp] theorem nfFast_eq : @M1.Total.nf = @nfFast := by
  funext t s
  unfold M1.Total.nf nfFast
  split
  · rfl
  · split
    · exact M1.Direct.agrees s (by assumption)
    · rfl

def nf (t : Expr) (s : SN t) : Expr :=
  if large t then
    match normal limit t with
    | .ok v => v
    | .error _ => M1.Total.nf t s
  else M1.Total.nf t s

theorem nf_eq (t s) : M1.Total.nf t s = nf t s := by
  unfold nf; split
  · split
    · rename_i e; rw [normal_eq] at e; exact M1.Total.agrees s e
    · rfl
  · rfl

/-- Compare common subterms before normalizing both types. A failed
comparison falls through to the complete decision procedure. -/
private def byParts (x y : Expr) : Bool :=
  (Names.similarBy (fun _ _ => true) Names.none_ 8 x y 16).1

private theorem byParts_join {x y : Expr} (h : byParts x y = true) : Join x y := by
  have reads : Names.Reads {} Names.none_ :=
    ⟨fun k s => runGlobal s k, fun _ _ _ e => by cases e⟩
  have yes : (Names.similar Names.none_ 8 x y 16).1 = true :=
    (Names.retry_true ..).mpr (.inr h)
  simpa only [Names.Same, SigMap.actId] using Names.similarTells reads 8 x y 16 yes

def same (x y : Expr) (a : SN x) (b : SN y) : Bool :=
  equal x y || byParts x y || equal (nf x a) (nf y b)

@[csimp] theorem same_eq : @M1.Total.same = @same := by
  funext x y a b
  cases h : byParts x y with
  | true => simp [same, h, (M1.Total.exactJoin a b).mpr (byParts_join h)]
  | false => simp [M1.Total.same, same, h, nf_eq, equal_eq]
end UK2.Shared

namespace Param
open UK2 UK3 Expr
open M1.Total (reaches nf exactConversion exactJoin same stableOfSettled StableForm stableUnique)

-- These abbreviations were compiled before given_eq.
def Decl.motiveFast (f : Decl) (k : String) (ps : List Expr) (l : Nat) : Expr :=
  givenFast .many [] (f.shape.indices.take f.params) ps (UK2.subst ps.reverse (motiveTy k f l))
def Decl.armFast (f : Decl) (k : String) (ps : List Expr) (s : Branch) (j : Nat) (r : Row) (m : Expr) : Expr :=
  givenFast .once [] (f.shape.indices.take f.params) ps (s.expected k j r m)

@[csimp] theorem Decl.motive_eq : @Decl.motive = @Decl.motiveFast := by
  funext f k ps l
  unfold Decl.motive Decl.motiveFast
  rw [given_eq]

@[csimp] theorem Decl.arm_eq : @Decl.arm = @Decl.armFast := by
  funext f k ps s j r m
  unfold Decl.arm Decl.armFast
  rw [given_eq]

variable {d : Sig} {g : Ctx} {t a : Expr}

theorem Declared.ready (h : Declared d) : Ready d := ⟨h.tidy,strong h,h.known.schema⟩

theorem rawSN (ok : Ready d) (w : Formed d g) (j : Types d g t a) : SN t :=
  ok.strong w j

/-- Independent of how the candidate's first type was obtained. -/
theorem exactTarget (j : Types d g t a)
    {b} (x : SN a) (y : SN b) :
    same a b x y = true ↔ Types d g t b :=
  ⟨fun e => j.conv ((exactJoin x y).mp e),fun e => (exactJoin x y).mpr (typeUnique j e)⟩

def Has (d : Sig) (g : Ctx) (t : Expr) := ∃ a, Types d g t a

-- Inversion keeps the premises relevant for negative answers.
def Needs (d : Sig) (g : Ctx) : Expr → Prop
  | .split x m t => ∃ ty b c A B, Types d g x ty ∧ Join ty (.sigma b c A B) ∧
      TypeOf d (.index ty::g) m ∧ Types d (⟨c,B⟩::⟨b,A⟩::g) t (exposePair ty m)
  | .pack s _ _ => TypeOf d g s
  | .var i => ∃ b, g[i]? = some b
  | .pi _ b a e | .sigma b _ a e =>
    TypeOf d g a ∧ TypeOf d (⟨b,a⟩::g) e
  | .lam _ b a e => TypeOf d g a ∧ Has d (⟨b,a⟩::g) e
  | .app f x => ∃ k b a e, Types d g f (.pi k b a e) ∧ Types d g x a
  | _ => True

theorem needs (j : Types d g t a) : Needs d g t := by
  induction j using Types.rec (motive_2 := fun _ _ _ _ _ => True)
    (motive_3 := fun _ _ _ _ _ _ _ _ => True) with
  | split j v m b _ _ _ => exact ⟨_,_,_,_,_,j,v,⟨_,m⟩,b⟩
  | pack z _ _ _ _ => exact ⟨_,z⟩
  | conv _ _ ih => exact ih
  | var h => exact ⟨_,h⟩
  | pi l r _ _ | sigma l r _ _ | lam l r _ _ => exact ⟨⟨_,l⟩,⟨_,r⟩⟩
  | app j v i _ _ =>
    cases i with
    | cons x _ => exact ⟨_,_,_,_,j.conv v,by simpa using x⟩
  | _ => trivial

theorem typeSN (ok : Ready d) (w : Formed d g) (u : TypeOf d g a) : SN a := by
  obtain ⟨_,j⟩ := u
  exact rawSN ok w j

theorem lookupType (ok : Ready d) (w : Formed d g)
    {i b} (e : g[i]? = some b) : TypeOf d g (lift (i+1) b.ty) := by
  have sig := ok.tidy
  induction w generalizing i with
  | nil => simp at e
  | @cons g l c _ j ih =>
    cases i with
    | zero =>
      simp at e
      subst b
      exact ⟨l,by simpa [lift,mapVars] using weaken sig j c⟩
    | succ i =>
      obtain ⟨r,m⟩ := ih (i := i) (by simpa using e)
      have z := weaken sig m c
      rw [lift_add] at z
      exact ⟨r,by simpa [lift,mapVars] using z⟩

inductive Answer (d : Sig) (g : Ctx) (t : Expr) where
  | yes (a : Expr) (typed : Types d g t a) (formed : TypeOf d g a)
  | no (refute : ¬ Has d g t)

inductive SortAnswer (d : Sig) (g : Ctx) (t : Expr) where
  | yes (l : Nat) (typed : Types d g t (.univ l))
  | no (refute : ¬ TypeOf d g t)

def asSort (ok : Ready d) (w : Formed d g) (ans : Answer d g t) :
    SortAnswer d g t := by
  cases ans with
  | no h => exact .no fun ⟨_,j⟩ => h ⟨_,j⟩
  | yes a j u =>
    let s := typeSN ok w u
    have r := reaches s
    have fail : (∀ l, nf a s ≠ .univ l) → ¬ TypeOf d g t := by
      rintro ne ⟨l,v⟩
      obtain ⟨_,p,q⟩ := r.1.join.symm.trans (typeUnique j v)
      exact ne l ((Star.stable p r.2).trans (Star.stable (allowGlobals := true) q (by simp [UK2.normal])).symm)
    cases e : nf a s with
    | univ l => exact .yes l (j.conv (id (e ▸ r.1.join)))
    | _ => exact .no (fail (by intro l; simp [e]))

theorem piParts {k b A B} (u : TypeOf d g (.pi k b A B)) :
    TypeOf d g A ∧ TypeOf d (⟨b,A⟩::g) B := by
  obtain ⟨_,j⟩ := u
  exact needs j

theorem stepType (ok : Ready d) (u : TypeOf d g a) {b} (r : Star a b) :
    TypeOf d g b := by
  obtain ⟨l,j⟩ := u
  exact ⟨l,multiType ok.tidy j r⟩

def applyChecked (ok : Ready d) (w : Formed d g)
    {f x} (fn : Answer d g f) (arg : Answer d g x) : Answer d g (.app f x) := by
  have inv : Has d g (.app f x) → ∃ k b a e, Types d g f (.pi k b a e) ∧ Types d g x a :=
    fun ⟨_,j⟩ => needs j
  cases fn with
  | no h => exact .no fun p => by obtain ⟨_,_,_,_,j,_⟩ := inv p; exact h ⟨_,j⟩
  | yes ty j u =>
    let s := typeSN ok w u
    have r := reaches s
    have must : Has d g (.app f x) → ∃ k b a e, nf ty s = .pi k b a e := by
      intro p
      obtain ⟨k,b,A,B,l,_⟩ := inv p
      obtain ⟨_,z,v⟩ := r.1.join.symm.trans (typeUnique j l)
      obtain ⟨C,D,e,_,_⟩ := v.pi
      exact ⟨k,b,C,D,(Star.stable z r.2).trans e⟩
    cases e : nf ty s with
    | pi k b A B =>
      have toPi : Star ty (.pi k b A B) := e ▸ r.1
      have parts := piParts (stepType ok u toPi)
      cases arg with
      | no h => exact .no fun p => by obtain ⟨_,_,_,_,_,v⟩ := inv p; exact h ⟨_,v⟩
      | yes X v q =>
        by_cases eq : same X A (typeSN ok w q) (typeSN ok w parts.1) = true
        · have good := (exactTarget v _ _).mp eq
          refine .yes (UK2.subst [x] B) (.app j toPi.join
            (.cons (by simpa using good) .nil)) ?_
          obtain ⟨l,z⟩ := parts.2
          have res := applyOne (ok.tidy) z good
          exact ⟨l,by simpa [UK2.subst,mapVars] using res⟩
        · apply Answer.no
          intro p
          obtain ⟨_,_,_,_,l,z⟩ := inv p
          have domains := (toPi.join.symm.trans (typeUnique j l)).pi.2.2.1
          exact eq ((exactTarget v _ _).mpr (z.conv domains.symm))
    | _ => exact .no fun p => by obtain ⟨_,_,_,_,h⟩ := must p; rw [e] at h; contradiction

end Param

namespace Param
open UK2 UK3 Expr
open M1.Total (reaches nf exactConversion exactJoin same stableOfSettled StableForm stableUnique)
variable {d : Sig} {g : Ctx}

-- Inversion of a dependent pair supplies the already substituted second type.
theorem packNeeds {s x y} (h : Has d g (.pack s x y)) :
    TypeOf d g s ∧ ∃ m n A B, Join s (.sigma m n A B) ∧
      Types d g x A ∧ Types d g y (UK2.subst [x] B) := by
  obtain ⟨T,j⟩ := h
  obtain ⟨m,n,A,B,r,args,_⟩ := j.form
  refine ⟨?_,m,n,A,B,r,?_⟩
  · exact needs j
  · cases args with
    | cons l tail =>
      cases tail with
      | cons z _ => exact ⟨by simpa using l,z⟩

def packChecked (ok : Ready d) (w : Formed d g)
    {s x y} (sr : SortAnswer d g s) (l : Answer d g x) (r : Answer d g y) :
    Answer d g (.pack s x y) := by
  cases sr with
  | no bad => exact .no fun p => bad (packNeeds p).1
  | yes _ js =>
    let sn := rawSN ok w js
    have path := reaches sn
    have must : Has d g (.pack s x y) → ∃ m n A B, nf s sn = .sigma m n A B := by
      intro p
      obtain ⟨m,n,_,_,j,_,_⟩ := (packNeeds p).2
      obtain ⟨_,a,b⟩ := path.1.join.symm.trans j
      obtain ⟨C,D,e,_,_⟩ := b.sigma
      exact ⟨m,n,C,D,(Star.stable a path.2).trans e⟩
    cases e : nf s sn with
    | sigma m n A B =>
      have red : Star s (.sigma m n A B) := e ▸ path.1
      have parts : TypeOf d g A ∧ TypeOf d (⟨m,A⟩::g) B :=
        needs (multiType ok.tidy js red)
      have inv : Has d g (.pack s x y) → Types d g x A ∧ Types d g y (UK2.subst [x] B) := by
        intro p
        obtain ⟨_,_,_,_,j,u,v⟩ := (packNeeds p).2
        obtain ⟨_,_,da,db⟩ := (j.symm.trans red.join).sigma
        exact ⟨u.conv da,v.conv (id (db.plugBoth [x]))⟩
      cases l with
      | no bad => exact .no fun p => bad ⟨_,(inv p).1⟩
      | yes X j u =>
        by_cases hit : same X A (typeSN ok w u) (typeSN ok w parts.1) = true
        · have ax := (exactTarget j _ _).mp hit
          have wb : TypeOf d g (UK2.subst [x] B) := by
            obtain ⟨i,p⟩ := parts.2
            exact ⟨i,by simpa [UK2.subst,mapVars] using applyOne (ok.tidy) p ax⟩
          cases r with
          | no bad => exact .no fun p => bad ⟨_,(inv p).2⟩
          | yes Y k v =>
            by_cases h : same Y _ (typeSN ok w v) (typeSN ok w wb) = true
            · have ay := (exactTarget k _ _).mp h
              exact .yes s (.pack js red.join
                (.cons (by simpa using ax) (.cons ay .nil))) ⟨_,js⟩
            · exact .no fun p => h ((exactTarget k _ _).mpr (inv p).2)
        · exact .no fun p => hit ((exactTarget j _ _).mpr (inv p).1)
    | _ => exact .no fun p => by obtain ⟨_,_,_,_,h⟩ := must p; rw [e] at h; contradiction

end Param

namespace Param
open UK2 UK3 Expr
open M1.Total (reaches nf exactConversion exactJoin same stableOfSettled StableForm stableUnique)
variable {d : Sig} {g : Ctx} {A B S T m t u : Expr} {b c : YutaUsage.Mode}

private def openPair (s : Expr) : Sub
  | 0 => .pack (lift 2 s) (.var 1) (.var 0)
  | i+1 => .var (i+2)

private theorem openEq (s : Expr) : exposePair s = run (openPair s) := by
  unfold exposePair run
  congr 1
  funext d i
  cases i with
  | zero =>
    simp [atDepth,openPair,mapVars,lift]
    exact (lift_add 2 d s).symm
  | succ i => simp [atDepth,openPair,mapVars,lift]

theorem exposeEq (h : Join S T) (m : Expr) :
    Join (exposePair S m) (exposePair T m) := by
  apply h.map (fun s => exposePair s m)
  intro a z e
  rw [openEq,openEq]
  apply (Par.same m).sub
  intro i
  cases i with
  | zero => exact .pack (e.shifted 2) (.same _) (.same _)
  | succ => exact .same _

theorem changeTwo (sig : Tidy d) {C D} (p : Join A C) (q : Join B D)
    (h : Types d (⟨c,B⟩::⟨b,A⟩::g) t u) :
    Types d (⟨c,D⟩::⟨b,C⟩::g) t u := by
  have w : Maps d Expr.var (⟨c,B⟩::⟨b,A⟩::g) (⟨c,D⟩::⟨b,C⟩::g) := by
    intro i z e
    rw [idRun,id_eq]
    match i with
    | 0 =>
      simp at e; subst z
      exact .conv (.var (b := ⟨c,D⟩) rfl) (id (q.symm.map (lift 1) (fun h => h.shifted 1)))
    | 1 =>
      simp at e; subst z
      exact .conv (.var (b := ⟨b,C⟩) rfl) (id (p.symm.map (lift 2) (fun h => h.shifted 2)))
    | i+2 => exact .var e
  simpa only [idRun,id_eq] using substitution sig h w

private theorem second (B : Expr) :
    UK2.subst [.var 1] (run (up (fun i => .var (i+2))) B) = lift 1 B := by
  rw [← runPlug,runRun,← runShift]
  congr 1
  funext i
  cases i with
  | zero => simp [plug,up]
  | succ i => simp [up,lift,mapVars,plug,run,atDepth]

theorem exposedType (sig : Tidy d)
    (ty : TypeOf d g (.sigma b c A B)) (mt : TypeOf d (.index (.sigma b c A B)::g) m) :
    TypeOf d (⟨c,B⟩::⟨b,A⟩::g) (exposePair (.sigma b c A B) m) := by
  let P := Expr.sigma b c A B
  obtain ⟨l,j⟩ := ty
  obtain ⟨r,z⟩ := mt
  have pk : Types d (⟨c,B⟩::⟨b,A⟩::g) (.pack (lift 2 P) (.var 1) (.var 0)) (lift 2 P) := by
    have ty' := weaken sig (weaken sig j ⟨b,A⟩) ⟨c,B⟩
    rw [lift_add] at ty'
    have view : Join (lift 2 P) (.sigma b c (lift 2 A) (run (up (fun i => .var (i+2))) B)) := by
      unfold P
      rw [← runShift,runSigma]
      exact .refl _
    refine Types.pack (l := l) (by simpa [P,lift,mapVars] using ty') view (.cons ?_ (.cons ?_ .nil))
    · rw [runEmpty,id_eq]; exact .var (b := ⟨b,A⟩) rfl
    · rw [second]; exact .var (b := ⟨c,B⟩) rfl
  have maps : Maps d (openPair P) (.index P::g) (⟨c,B⟩::⟨b,A⟩::g) := by
    intro i v e
    have shift (a : Expr) : run (openPair P) (lift 1 a) = lift 2 a := by
      rw [← runShift,runRun,← runShift]
      congr 1; funext i; simp [openPair]
    cases i with
    | zero =>
      simp at e; subst v
      rw [shift]; exact pk
    | succ i =>
      rw [← lift_add (i+1) 1,shift,lift_add]
      exact .var (i := i+2) e
  refine ⟨r,?_⟩
  rw [openEq]
  simpa only [runUniv] using substitution sig z maps
end Param

namespace Param
open UK2 UK3 Expr
open M1.Total (reaches nf exactConversion exactJoin same stableOfSettled StableForm stableUnique)
variable {d : Sig} {g : Ctx}

theorem pairScope {b c A B} (w : Formed d g) (ty : TypeOf d g (.sigma b c A B)) :
    Formed d (⟨c,B⟩::⟨b,A⟩::g) := by
  obtain ⟨_,p⟩ := ty
  obtain ⟨⟨_,l⟩,⟨_,z⟩⟩ := needs p
  exact .cons (.cons w l) z

/-- The type of a term that a `split` can open, computed once. -/
inductive PairAnswer (d : Sig) (g : Ctx) (x : Expr) where
  | yes (b c : YutaUsage.Mode) (A B : Expr) (typed : Types d g x (.sigma b c A B))
      (formed : TypeOf d g (.sigma b c A B)) (stable : StableForm (.sigma b c A B))
  | no (refute : ¬ ∃ b c A B, Types d g x (.sigma b c A B))

def opens (ok : Ready d) (w : Formed d g) {x : Expr} (arg : Answer d g x) : PairAnswer d g x := by
  cases arg with
  | no bad => exact .no fun ⟨_,_,_,_,j⟩ => bad ⟨_,j⟩
  | yes X j u =>
    let sn := typeSN ok w u
    have r := reaches sn
    cases e : nf X sn with
    | sigma b c A B =>
      have red : Star X (.sigma b c A B) := e ▸ r.1
      exact .yes b c A B (j.conv red.join) (stepType ok u red) (e ▸ stableOfSettled r.2)
    | _ =>
      refine .no fun ⟨b,c,A,B,k⟩ => ?_
      obtain ⟨_,l,z⟩ := r.1.join.symm.trans (typeUnique j k)
      obtain ⟨U,V,q,_,_⟩ := z.sigma
      have := (Star.stable l r.2).trans q
      rw [e] at this; contradiction

variable {x m t A B : Expr} {b c : YutaUsage.Mode}

theorem splitPair (h : Has d g (.split x m t)) : ∃ b c A B, Types d g x (.sigma b c A B) := by
  obtain ⟨_,j⟩ := h
  obtain ⟨_,b,c,A,B,k,p,_⟩ := needs j
  exact ⟨b,c,A,B,k.conv p⟩

/-- What a `split` asks of its motive and body, at the computed pair type. -/
theorem splitNeeds (ok : Ready d) (j : Types d g x (.sigma b c A B))
    (h : Has d g (.split x m t)) :
    TypeOf d (.index (.sigma b c A B)::g) m ∧
      Types d (⟨c,B⟩::⟨b,A⟩::g) t (exposePair (.sigma b c A B) m) := by
  have sig := ok.tidy
  obtain ⟨_,q⟩ := h
  obtain ⟨_,_,_,_,_,k,p,⟨l,z⟩,v⟩ := needs q
  have a := typeUnique k j
  obtain ⟨rfl,rfl,left,right⟩ := (p.symm.trans a).sigma
  exact ⟨⟨l,changeDomain sig a z⟩,(changeTwo sig left right v).conv (id (exposeEq a m))⟩

def splitAnswer (ok : Ready d) (w : Formed d g) (j : Types d g x (.sigma b c A B))
    (ty : TypeOf d g (.sigma b c A B)) (motive : SortAnswer d (.index (.sigma b c A B)::g) m)
    (body : Answer d (⟨c,B⟩::⟨b,A⟩::g) t) : Answer d g (.split x m t) := by
  have sig := ok.tidy
  cases motive with
  | no bad => exact .no fun p => bad (splitNeeds ok j p).1
  | yes l z =>
    cases body with
    | no bad => exact .no fun p => bad ⟨_,(splitNeeds ok j p).2⟩
    | yes T v h =>
      have wt : Formed d (⟨c,B⟩::⟨b,A⟩::g) := pairScope w ty
      have wf := exposedType sig ty (m := m) ⟨_,z⟩
      by_cases hit : same T _ (typeSN ok wt h) (typeSN ok wt wf) = true
      · have good := (exactTarget v _ _).mp hit
        refine .yes _ (.split j (.refl _) z good) ⟨l,?_⟩
        simpa [UK2.subst,mapVars] using applyOne sig z j
      · exact .no fun p => hit ((exactTarget v _ _).mpr (splitNeeds ok j p).2)
end Param

namespace Param
open UK2 UK3 Expr
open M1.Total (reaches nf exactConversion exactJoin same Each)
variable {d : Sig} {g : Ctx}
def against (ok : Ready d) (w : Formed d g) {x a} (u : TypeOf d g a)
    (r : Answer d g x) : Decidable (Types d g x a) := by
  cases r with
  | no n => exact .isFalse fun j => n ⟨_,j⟩
  | yes t j v =>
    exact decidable_of_iff _ (exactTarget j (typeSN ok w v) (typeSN ok w u))

def args (ok : Ready d) (w : Formed d g) :
    (seen : List Expr) → (bs : Ctx) → Telescope d g seen bs →
    (xs : List Expr) → Each (Answer d g) xs → Decidable (Insts d g seen bs xs)
  | _,[],_,[],_ => .isTrue .nil
  | _,[],_,_::_,_ | _,_::_,_,[],_ => .isFalse fun h => by cases h
  | seen,b::bs,tel,x::xs,.cons one ask => by
    cases against ok w tel.1 one with
    | isFalse n => exact .isFalse fun h => by cases h with | cons j _ => exact n j
    | isTrue j =>
      cases args ok w (x::seen) bs (tel.2 x j) xs ask with
      | isTrue tail => exact .isTrue (.cons j tail)
      | isFalse n => exact .isFalse fun h => by cases h with | cons _ z => exact n z

/-! ## The answers of a declaration -/

theorem givenMeet {c a b} (h : Join a b) : ∀ {Ps ps qs seen past}, Meet seen past → Meet ps qs →
    Join (given c seen Ps ps a) (given c past Ps qs b)
  | [],_,_,_,_,_,_ => by simpa [given] using h
  | _::_,_,_,_,_,_,.nil => by simpa [given] using h
  | P::Ps,_,_,_,_,m,.cons x r => by
    simp only [given]
    exact ((m.inst P).map (fun z => Expr.pi c .index z _) fun p => .pi p (.same _)).trans
      ((givenMeet h (.cons x m) r).map (fun z => Expr.pi c .index _ (lift 1 z)) fun p => .pi (.same _) (p.shifted 1))

theorem motiveMeet {f : Decl} {k ps qs l} (m : Meet ps qs) : Join (f.motive k ps l) (f.motive k qs l) :=
  givenMeet (m.reverse.inst _) .nil m

theorem Arms.move {n Ps k ps qs m} {cs : UK3.Cases} (w : Meet ps qs) (len : ps.length = n) (neat : ∀ z ∈ cs, Neat k n z.1.1)
    (h : Arms d g n Ps k ps m cs) : Arms d g n Ps k qs m cs := by
  induction cs with
  | nil => exact .empty
  | cons z cs ih =>
    cases h with
    | branch scope i j r =>
      obtain ⟨_,e,u⟩ := scopeMeet (neat _ (List.mem_cons_self ..)) len scope (.refl m) w _
      exact .branch e i (j.cast (givenMeet u .nil w)) (ih (fun x hx => neat x (List.mem_cons_of_mem _ hx)) r)

instance idleR (n : Nat) (t : Expr) : Decidable (Idle n t) := decidable_of_iff _ idle_iff

def methods (ok : Ready d) (w : Formed d g) {k f m l ps} (found : d.find k = some f)
    (params : Insts d g [] ((f.shape.indices.take f.params).map Binder.index) ps) (mot : Types d g m (f.motive k ps l)) :
    (cs : UK3.Cases) → (∀ r i bits a, ((r,i),bits,a) ∈ cs → f.shape.rows[i]? = some r) →
    Each (fun z => Answer d g z.2.2) cs → Decidable (Arms d g f.params (f.shape.indices.take f.params) k ps m cs)
  | [],_,_ => .isTrue .empty
  | ((r,i),bits,a)::cs,rows,.cons one ask => by
    cases h : branchScope f.params k ps r bits m with
    | error _ => exact .isFalse fun e => by cases e with | branch eq _ _ _ => rw [h] at eq; contradiction
    | ok s =>
      have atRow := rows r i bits a (by simp)
      cases idleR f.params a with
      | isFalse n => exact .isFalse fun e => by cases e with | branch _ i _ _ => exact n i
      | isTrue id =>
        cases against ok w (ok.schema.arm g k f w found ps params m l mot r i atRow bits s h) one with
        | isFalse n =>
          exact .isFalse fun e => by
            cases e with
            | branch eq _ j _ => cases eq.symm.trans h; exact n j
        | isTrue j =>
          cases methods ok w found params mot cs (fun r i b a e => rows r i b a (List.mem_cons_of_mem _ e)) ask with
          | isTrue rest => exact .isTrue (.branch h id j rest)
          | isFalse n => exact .isFalse fun e => by cases e with | branch _ _ _ tail => exact n tail

def DeclNeeds (d : Sig) (g : Ctx) : Expr → Prop
  | .global key => ∃ c, d.hole? key = some c
  | .fam k xs => ∃ f, d.find k = some f ∧ Insts d g [] (f.shape.indices.map Binder.index) xs
  | .intro k i xs => ∃ f r, d.find k = some f ∧ f.shape.rows[i]? = some r ∧ Insts d g [] (r.fields.map (Field.binding k)) xs
  | .elim k p m bs x => ∃ f ix l, d.find k = some f ∧ p.length = f.shape.rows.length ∧ bs.length = f.shape.rows.length ∧
      Types d g x (.fam k ix) ∧ (ix.take f.params).length = f.params ∧ Idle f.params m ∧ Types d g m (f.motive k (ix.take f.params) l) ∧
      Arms d g f.params (f.shape.indices.take f.params) k (ix.take f.params) m (f.shape.rows.zipIdx.zip (p.zip bs))
  | _ => True

theorem declNeeds {t} (h : Has d g t) : DeclNeeds d g t := by
  obtain ⟨a,j⟩ := h
  induction j using Types.rec (motive_2 := fun _ _ _ _ _ => True) (motive_3 := fun _ _ _ _ _ _ _ _ => True) with
  | conv _ _ ih => exact ih
  | global h => exact ⟨_,h⟩
  | fam f a _ => exact ⟨_,f,a⟩
  | intro f r a _ => exact ⟨_,_,f,r,a⟩
  | elim f p l x v len i m z => exact ⟨_,_,_,f,p,l,x.conv v,len,i,m,z⟩
  | _ => trivial

def familyAnswer (ok : Ready d) (w : Formed d g) (k : String) (xs : List Expr) (ask : Each (Answer d g) xs) : Answer d g (.fam k xs) := by
  cases e : d.find k with
  | none => exact .no fun j => by obtain ⟨_,h,_⟩ := declNeeds j; rw [e] at h; contradiction
  | some f =>
    cases args ok w [] _ (ok.schema.indices g k f e) xs ask with
    | isTrue j => exact .yes _ (.fam e j) ⟨_,.univ⟩
    | isFalse bad => exact .no fun j => by obtain ⟨_,h,a⟩ := declNeeds j; cases e.symm.trans h; exact bad a

def constructorAnswer (ok : Ready d) (w : Formed d g) (k : String) (i : Nat) (xs : List Expr) (ask : Each (Answer d g) xs) :
    Answer d g (.intro k i xs) := by
  cases e : d.find k with
  | none => exact .no fun j => by obtain ⟨_,_,h,_⟩ := declNeeds j; rw [e] at h; contradiction
  | some f =>
    cases row : f.shape.rows[i]? with
    | none => exact .no fun j => by obtain ⟨_,_,h,r,_⟩ := declNeeds j; cases e.symm.trans h; rw [row] at r; contradiction
    | some r =>
      have mem := List.mem_of_getElem? row
      cases args ok w [] _ (ok.schema.fields g k f e r mem) xs ask with
      | isTrue j => exact .yes _ (.intro e row j) (ok.schema.result g k f e r mem xs j)
      | isFalse bad => exact .no fun j => by obtain ⟨_,_,h,s,a⟩ := declNeeds j; cases e.symm.trans h; cases row.symm.trans s; exact bad a

-- The universe a motive lands in is read off its normal type.
theorem landsMap {l} (e : Expr) : ∀ f d, M1.Total.Lands l e → M1.Total.Lands l (mapVars f d e) := by
  induction e using Expr.rec (motive_2 := fun _ => True) with
  | univ => intro _ _ h; simpa [mapVars,M1.Total.Lands] using h
  | pi _ _ _ _ _ ih => intro f d h; simp only [mapVars,M1.Total.Lands] at h ⊢; exact ih _ _ h
  | nil | cons => trivial
  | _ => intro _ _ h; exact h.elim

theorem motiveLands (f : Decl) (k ps l) : M1.Total.Lands l (f.motive k ps l) := by
  have fold : ∀ (xs : List Expr) a, M1.Total.Lands l (xs.foldr (Expr.pi .many .index) (.pi .many .index a (.univ l))) := by
    intro xs a
    induction xs with
    | nil => rfl
    | cons _ _ ih => exact ih
  have inner : M1.Total.Lands l (UK2.subst ps.reverse (motiveTy k f l)) := landsMap _ _ _ (fold _ _)
  suffices ∀ (Ps ps seen : List Expr), M1.Total.Lands l (given .many seen Ps ps (UK2.subst _ (motiveTy k f l))) from this _ _ _
  intro Ps
  induction Ps with
  | nil => intro _ _; simpa [given] using inner
  | cons P Ps ih => intro qs seen; cases qs with
    | nil => simpa [given] using inner
    | cons q qs => rw [given]; exact landsMap _ _ _ (ih _ _)

inductive MotiveAnswer (d : Sig) (g : Ctx) (k : String) (f : Decl) (ps : List Expr) (m : Expr) where
  | none (h : ¬ ∃ l, Types d g m (f.motive k ps l))
  | some (l : Nat) (h : Types d g m (f.motive k ps l))

def motiveOf (ok : Ready d) (w : Formed d g) {k f ps m} (found : d.find k = some f)
    (params : Insts d g [] ((f.shape.indices.take f.params).map Binder.index) ps) (r : Answer d g m) : MotiveAnswer d g k f ps m := by
  cases r with
  | no n => exact .none fun ⟨_,j⟩ => n ⟨_,j⟩
  | yes t j v =>
    let sn := typeSN ok w v
    let l := motiveLevel (nf t sn)
    have r := reaches sn
    cases against ok w (ok.schema.motive g k f found ps params l) (.yes t j v) with
    | isTrue z => exact .some l z
    | isFalse bad =>
      refine .none fun ⟨i,z⟩ => bad ?_
      obtain ⟨_,u,q⟩ := r.1.join.symm.trans (typeUnique j z)
      have e := Star.stable u r.2
      have h : l = i := M1.Total.Lands.level (e ▸ (motiveLands f k ps i).star q)
      rw [h]; exact z

def elimAnswer (ok : Ready d) (w : Formed d g) (k : String) (p : Routes) (m : Expr) (bs : List Expr) (x : Expr)
    (mot : Answer d g m) (arms : Each (Answer d g) bs) (arg : Answer d g x) : Answer d g (.elim k p m bs x) := by
  cases e : d.find k with
  | none => exact .no fun j => by obtain ⟨_,_,_,h,_⟩ := declNeeds j; rw [e] at h; contradiction
  | some f =>
    if a : p.length = f.shape.rows.length ∧ bs.length = f.shape.rows.length ∧ Idle f.params m then
      cases arg with
      | no bad => exact .no fun j => by obtain ⟨_,_,_,_,_,_,v,_⟩ := declNeeds j; exact bad ⟨_,v⟩
      | yes T v h =>
        let sn := typeSN ok w h
        have r := reaches sn
        have must : ∀ {ix}, Types d g x (.fam k ix) → ∃ iy, nf T sn = .fam k iy ∧ Meet ix iy := by
          intro ix l
          obtain ⟨_,u,t⟩ := r.1.join.symm.trans (typeUnique v l)
          obtain ⟨ys,q,m⟩ := starFam t
          exact ⟨ys,(Star.stable u r.2).trans q,m⟩
        cases n : nf T sn with
        | fam key ix =>
          if eq : key = k then
            subst key
            have toFam : Star T (.fam k ix) := n ▸ r.1
            have formed := stepType ok h toFam
            have inst : Insts d g [] (f.shape.indices.map Binder.index) ix := by obtain ⟨_,q⟩ := formed; exact q.args e
            have le := uniformLength (ok.tidy.fams _ _ e).1
            have params := (inst.params le).1
            have len : (ix.take f.params).length = f.params := by
              have := instLength params; simp at this ⊢; omega
            have inv : Has d g (.elim k p m bs x) → (∃ l, Types d g m (f.motive k (ix.take f.params) l)) ∧
                Arms d g f.params (f.shape.indices.take f.params) k (ix.take f.params) m (f.shape.rows.zipIdx.zip (p.zip bs)) := by
              intro j
              obtain ⟨_,iy,l,h,_,_,q,size,_,z,arms⟩ := declNeeds j
              cases e.symm.trans h
              obtain ⟨_,n',near⟩ := must q
              cases n.symm.trans n'
              have near := near.take f.params
              exact ⟨⟨l,z.cast (motiveMeet near)⟩,arms.move near size (neatZip (fun _ => ok.tidy.neat e) _ _)⟩
            cases motiveOf ok w e params mot with
            | none bad => exact .no fun j => bad (inv j).1
            | some lv z =>
              cases methods ok w e params z (f.shape.rows.zipIdx.zip (p.zip bs))
                  (fun _ _ _ _ mem => List.mem_zipIdx_iff_getElem?.mp (List.of_mem_zip mem).1) (arms.arms _ p) with
              | isFalse bad => exact .no fun j => bad (inv j).2
              | isTrue good =>
                exact .yes _ (.elim e a.1 a.2.1 v toFam.join len a.2.2 z good)
                  (ok.schema.target g k f e m lv x ix z formed (v.conv toFam.join))
          else
            exact .no fun j => by
              obtain ⟨_,_,_,_,_,_,q,_⟩ := declNeeds j
              obtain ⟨_,q,_⟩ := must q
              exact eq (Expr.fam.inj (n.symm.trans q)).1
        | _ => exact .no fun j => by obtain ⟨_,_,_,_,_,_,q,_⟩ := declNeeds j; obtain ⟨_,q,_⟩ := must q; rw [n] at q; contradiction
    else
      exact .no fun j => by
        obtain ⟨_,_,_,h,l,r,_,_,i,_⟩ := declNeeds j
        cases e.symm.trans h
        exact a ⟨l,r,i⟩
end Param
