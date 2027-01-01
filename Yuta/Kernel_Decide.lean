import Yuta.Kernel_Checking
import Yuta.Kernel_Realization
import Yuta.Kernel_Similar
import Yuta.Kernel_Sharing
import Yuta.Kernel_Typing
import Yuta.Kernel_SchemaPreservation
import Yuta.Kernel_Validity
import Yuta.Kernel_Conversion
import Yuta.Kernel_Principal
import Yuta.Kernel_TelescopeSchema

namespace Yuta.Term.Shared
open Yuta.Metatheory

def nf (t : Expr) (s : SN t) : Expr :=
  if large t then
    match normal limit t with
    | .ok v => v
    | .error _ => Yuta.Decision.Total.nf t s
  else Yuta.Decision.Total.nf t s

theorem nf_eq (t s) : Yuta.Decision.Total.nf t s = nf t s := by
  unfold nf; split
  · split
    · rename_i e; rw [normal_eq] at e; exact Yuta.Decision.Total.agrees s e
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

theorem same_eq : @Yuta.Decision.Total.same = @same := by
  funext x y a b
  cases h : byParts x y with
  | true => simp [same, h, (Yuta.Decision.Total.exactJoin a b).mpr (byParts_join h)]
  | false => simp [Yuta.Decision.Total.same, same, h, nf_eq, equal_eq]
end Yuta.Term.Shared

namespace Yuta.Typing
open Yuta.Term Yuta.Metatheory Expr
open Yuta.Decision.Total (reaches nf exactJoin same stableOfSettled StableForm stableUnique)

variable {d : Sig} {g : Ctx} {t a : Expr}

theorem Declared.ready (h : Declared d) : Ready d := ⟨h.tidy,strong h,h.known.schema⟩

theorem rawSN (ok : Ready d) (w : Formed d g) (j : Types d g t a) : SN t :=
  ok.strong w j

/-- Direct conversion has no bounded evaluator in its call graph. -/
def Conversion.direct : Conversion where
  test _ _ x y := decidable_of_iff _ (exactJoin x y)
  settled _ _ x y n := by
    have h := exactJoin x y
    rw [Yuta.Decision.Total.same, ← Compute.starSettled (reaches x).1 n] at h
    exact decidable_of_iff _ h

instance Conversion.kernel : Conversion where
  test _ _ x y := by
    have h := exactJoin x y
    rw [Yuta.Term.Shared.same_eq] at h
    exact decidable_of_iff _ h
  settled a _ x y n := by
    have h := exactJoin x y
    rw [Yuta.Term.Shared.same_eq, Yuta.Term.Shared.same, ← Yuta.Term.Shared.nf_eq a,
        ← Compute.starSettled (reaches x).1 n] at h
    exact decidable_of_iff _ h

/-- Conversion is needed only to compare an inferred and a requested type. -/
theorem exactTarget (j : Types d g t a) {b} : Join a b ↔ Types d g t b :=
  ⟨j.conv,typeUnique j⟩

theorem typeSN (ok : Ready d) (w : Formed d g) (u : TypeOf d g a) : SN a := by
  obtain ⟨_,j⟩ := u
  exact rawSN ok w j

theorem FormedFor.lookup {J : Ctx → Expr → Expr → Prop}
    (wk : ∀ {g t a}, J g t a → ∀ c : Binder, J (c::g) (lift 1 t) (lift 1 a))
    (w : FormedFor J g)
    {i b} (e : g[i]? = some b) : HasSort (J g) (lift (i+1) b.ty) := by
  induction w generalizing i with
  | nil => simp at e
  | @cons g l c _ j ih =>
    cases i with
    | zero =>
      simp at e
      subst b
      exact ⟨l,by simpa [lift,mapVars] using wk j c⟩
    | succ i =>
      obtain ⟨r,m⟩ := ih (i := i) (by simpa using e)
      have z := wk m c
      rw [lift_add] at z
      exact ⟨r,by simpa [lift,mapVars] using z⟩

theorem lookupType (ok : Ready d) (w : Formed d g)
    {i b} (e : g[i]? = some b) : TypeOf d g (lift (i+1) b.ty) :=
  w.lookup (weaken ok.tidy) e

@[specialize cv] def against [cv : Conversion] (ok : Ready d) (w : Formed d g) {x a}
    (u : TypeOf d g a) (r : Answer d g x) : Decidable (Types d g x a) :=
  AnswerFor.against (typeSN ok w) typeUnique u r

/-- Check the inferred type first, then force just the requested bill.
The representation may be the semantic usage or a sparse implementation. -/
@[inline] def Answer.demand [Conversion] {t a : Expr} {β : Type} {den : β → Uses}
    {p : Yuta.Decision.Total.Rule Uses} (r : Answer d g t) (ok : Ready d) (w : Formed d g)
    (ty : TypeOf d g a) (bill : Has d g t → Yuta.Decision.Total.Via den p) :
    Yuta.Decision.Total.Via den (fun u => Types d g t a ∧ p u) :=
  Yuta.Decision.Total.Via.under (inline (against ok w ty r)) fun j => bill ⟨_,j⟩

abbrev SortAnswer (d : Sig) (g : Ctx) (t : Expr) :=
  Yuta.Decision.Total.LevelAnswer fun l => Types d g t (.univ l)

theorem starOf {a m} (j : Join a m) (s : Compute.settled m = true) : Star a m := by
  obtain ⟨_,p,q⟩ := j
  exact Compute.starSettled q s ▸ p

theorem stepType (ok : Ready d) (u : TypeOf d g a) {b} (r : Star a b) :
    TypeOf d g b := by
  obtain ⟨l,j⟩ := u
  exact ⟨l,multiType ok.tidy j r⟩

/-- Only a premise inspecting a type constructor needs a normal form.
All convertible choices of inferred type reduce to this same head. -/
theorem Types.toHead {t a b} (j : Types d g t a) (n : Compute.settled a = true)
    (v : Types d g t b) : Star b a := starOf (typeUnique v j) n

section
variable {ρ : Resolution}

/-- The type of a term that a split can open, computed once. -/
inductive PairAnswerFor (J : Expr → Expr → Prop) (x : Expr) where
  | yes (b c : YutaUsage.Grant) (A B : Expr) (typed : J x (.sigma b c A B))
      (formed : HasSort J (.sigma b c A B)) (stable : StableForm (.sigma b c A B))
  | no (refute : ¬ ∃ b c A B, J x (.sigma b c A B))

abbrev PairAnswer (d : Sig) (g : Ctx) := PairAnswerFor (Types d g)

variable (sn : ∀ {a}, HasSort (TypesWith ρ d g) a → SN a)
    (preserve : ∀ {a b}, HasSort (TypesWith ρ d g) a → Star a b → HasSort (TypesWith ρ d g) b)
    (unique : ∀ {a b}, TypesWith ρ d g t a → TypesWith ρ d g t b → Join a b)

include sn preserve in
@[inline] def AnswerFor.normalized {R : Type}
    (ans : AnswerFor (TypesWith ρ d g) t) (no : (¬ ∃ a, TypesWith ρ d g t a) → R)
    (yes : ∀ a, TypesWith ρ d g t a → HasSort (TypesWith ρ d g) a → Compute.settled a = true → R) : R :=
  match ans with
  | .no bad => no bad
  | .yes _ j u =>
    have r := reaches (sn u)
    yes _ (j.conv r.1.join) (preserve u r.1) r.2

include sn preserve unique in
@[inline] def AnswerFor.sort (ans : AnswerFor (TypesWith ρ d g) t) :
    Yuta.Decision.Total.LevelAnswer fun l => TypesWith ρ d g t (.univ l) := by
  refine ans.normalized sn preserve (fun h => .no fun ⟨_,j⟩ => h ⟨_,j⟩) ?_
  intro a j _ n
  have must : HasSort (TypesWith ρ d g) t → ∃ l, a = .univ l := by
    rintro ⟨l,v⟩
    exact ⟨l,Compute.unique (unique j v) n (by simp [Compute.settled])⟩
  cases a with
  | univ l => exact .yes l j
  | _ => exact .no fun h => by obtain ⟨_,e⟩ := must h; contradiction

include sn preserve unique in
def AnswerFor.pair (arg : AnswerFor (TypesWith ρ d g) t) : PairAnswerFor (TypesWith ρ d g) t := by
  refine arg.normalized sn preserve (fun bad => .no fun ⟨_,_,_,_,j⟩ => bad ⟨_,j⟩) ?_
  intro X j u n
  cases X with
  | sigma b c A B => exact .yes b c A B j u (stableOfSettled n)
  | _ =>
    exact .no fun ⟨_,_,_,_,k⟩ => by
      obtain ⟨_,_,q,_,_⟩ := (starOf (unique k j) n).sigma; contradiction
end

@[inline] def Answer.withHead {R : Type} (ok : Ready d) (w : Formed d g)
    (ans : Answer d g t) (no : (¬ Has d g t) → R)
    (yes : ∀ a, Types d g t a → TypeOf d g a → Compute.settled a = true → R) : R :=
  ans.normalized (typeSN ok w) (fun u r => stepType ok u r) no yes

/-- Even the data returned by a head consumer is independent of all
earlier conversion choices, including eager normalization. -/
theorem Answer.withHead_eq {R : Type} (ok : Ready d) (w : Formed d g)
    (x y : Answer d g t) (no : (¬ Has d g t) → R)
    (yes : ∀ a, Types d g t a → TypeOf d g a → Compute.settled a = true → R) :
    x.withHead ok w no yes = y.withHead ok w no yes := by
  cases x with
  | no h => cases y with
    | no => rfl
    | yes _ j => exact (h ⟨_,j⟩).elim
  | yes a j u =>
    cases y with
    | no h => exact (h ⟨_,j⟩).elim
    | yes b v z =>
      have l := reaches (typeSN ok w u)
      have r := reaches (typeSN ok w z)
      have eq := Compute.unique (typeUnique (j.conv l.1.join) (v.conv r.1.join)) l.2 r.2
      simp only [withHead,AnswerFor.normalized]
      congr 1

@[inline] def asSort (ok : Ready d) (w : Formed d g) (ans : Answer d g t) :
    SortAnswer d g t :=
  ans.sort (typeSN ok w) (fun u r => stepType ok u r) typeUnique

/-- Π, Σ and λ have the same first premise. The body is requested only
after its domain checks, with the proof for the extended context. -/
@[inline] def Answer.underBinder {B R : Type} (ans : Answer d g a)
    (ok : Ready d) (w : Formed d g) (b : YutaUsage.Grant)
    (no : (¬ TypeOf d g a) → R)
    (body : TypeOf d g a → Formed d (⟨b,a⟩ :: g) → B)
    (next : ∀ i, Types d g a (.univ i) → Formed d (⟨b,a⟩ :: g) → B → R) : R :=
  match asSort ok w ans with
  | .no bad => no bad
  | .yes i j =>
    have ext := FormedFor.cons (b := ⟨b,a⟩) w j
    next i j ext (body ⟨i,j⟩ ext)

/-- Conversion may choose different representatives, but cannot change
the universe used to extend the context, or whether the body is reached. -/
theorem asSort_eq (ok : Ready d) (w : Formed d g) (x y : Answer d g a) :
    asSort ok w x = asSort ok w y := by
  cases asSort ok w x with
  | no bad =>
    cases asSort ok w y with
    | no => rfl
    | yes l j => exact (bad ⟨l,j⟩).elim
  | yes i u =>
    cases asSort ok w y with
    | no bad => exact (bad ⟨i,u⟩).elim
    | yes l j => cases (typeUnique u j).levels; rfl

theorem Answer.underBinder_eq {B R : Type} (x y : Answer d g a)
    (ok : Ready d) (w : Formed d g) (b : YutaUsage.Grant)
    (no : (¬ TypeOf d g a) → R)
    (body : TypeOf d g a → Formed d (⟨b,a⟩ :: g) → B)
    (next : ∀ i, Types d g a (.univ i) → Formed d (⟨b,a⟩ :: g) → B → R) :
    x.underBinder ok w b no body next = y.underBinder ok w b no body next := by
  unfold underBinder
  rw [asSort_eq ok w x y]

/-- A single normalization selects the domain and the mode. Pass the
checked argument to the consumer together with the application proof. -/
@[inline] def applyWith [cv : Conversion] {R : Type} (ok : Ready d) (w : Formed d g)
    {f x} (fn : Answer d g f) (arg : Answer d g x)
    (no : (¬ Has d g (.app f x)) → R)
    (yes : ∀ {k b A} (B : Expr), Types d g f (.pi k b A B) →
      Compute.settled (.pi k b A B) = true → Types d g x A →
      Origin d g (.app f x) (Yuta.Term.subst [x] B) → TypeOf d g (Yuta.Term.subst [x] B) → R) : R := by
  refine fn.withHead ok w (fun h => no fun p => by
    obtain ⟨_,_,_,_,j,_⟩ := p.app; exact h ⟨_,j⟩) ?_
  intro ty j u n
  have must : Has d g (.app f x) → ∃ k b a e, ty = .pi k b a e := by
    intro p
    obtain ⟨k,b,A,B,l,_⟩ := p.app
    obtain ⟨C,D,e,_,_⟩ := (j.toHead n l).pi
    exact ⟨k,b,C,D,e⟩
  cases ty with
  | pi k b A B =>
    have parts := Has.pi ⟨_,u.choose_spec⟩
    exact match inline (against ok w parts.1 arg) with
    | .isTrue good => by
      refine yes B j n good (.app j (.refl _)
        (.cons (by simpa using good) .nil)) ?_
      obtain ⟨l,z⟩ := parts.2
      have res := applyOne (ok.tidy) z good
      exact ⟨l,by simpa [Yuta.Term.subst,mapVars] using res⟩
    | .isFalse bad => by
      exact no fun ⟨_,ja⟩ => bad (j.appliedAt ja).1
  | _ => exact no fun p => by obtain ⟨_,_,_,_,h⟩ := must p; contradiction

/-- Keep the reduction path and both field derivations. A column uses
the path directly, while placement uses its join. -/
@[inline] def packAt [cv : Conversion] {R : Type} (ok : Ready d) (w : Formed d g)
    {s x y} {i} (js : Types d g s (.univ i)) (hd : Expr)
    (path : Star s hd ∧ Compute.settled hd = true) (l : Answer d g x) (r : Answer d g y)
    (no : (¬ Has d g (.pack s x y)) → R)
    (yes : ∀ {m n A B}, Star s (.sigma m n A B) → Compute.settled (.sigma m n A B) = true →
      Types d g x A → Types d g y (Yuta.Term.subst [x] B) → Origin d g (.pack s x y) s → R) : R := by
  have must : Has d g (.pack s x y) → ∃ m n A B, hd = .sigma m n A B := by
    intro p
    obtain ⟨m,n,_,_,j,_,_⟩ := p.pack.2
    obtain ⟨C,D,e,_,_⟩ := (starOf (j.symm.trans path.1.join) path.2).sigma
    exact ⟨m,n,C,D,e⟩
  cases hd with
  | sigma m n A B =>
    have red : Star s (.sigma m n A B) := path.1
    have parts : TypeOf d g A ∧ TypeOf d (⟨m,A⟩::g) B :=
      Has.sigma ⟨_,multiType ok.tidy js red⟩
    have inv : Has d g (.pack s x y) → Types d g x A ∧ Types d g y (Yuta.Term.subst [x] B) := by
      intro p
      obtain ⟨_,_,_,_,j,u,v⟩ := p.pack.2
      obtain ⟨_,_,da,db⟩ := (j.symm.trans red.join).sigma
      exact ⟨u.conv da,v.conv (id (db.plugBoth [x]))⟩
    letI := inline (against ok w parts.1 l)
    by_cases ax : Types d g x A
    · have wb : TypeOf d g (Yuta.Term.subst [x] B) := by
        obtain ⟨i,p⟩ := parts.2
        exact ⟨i,by simpa [Yuta.Term.subst,mapVars] using applyOne ok.tidy p ax⟩
      letI := inline (against ok w wb r)
      by_cases ay : Types d g y (Yuta.Term.subst [x] B)
      · exact yes red path.2 ax ay (.pack js red.join (.cons (by simpa using ax) (.cons ay .nil)))
      · exact no fun p => ay (inv p).2
    · exact no fun p => ax (inv p).1
  | _ => exact no fun p => by obtain ⟨_,_,_,_,h⟩ := must p; contradiction

theorem packAt_map [Conversion] {R T : Type} (ok : Ready d) (w : Formed d g)
    {s x y} {i} (js : Types d g s (.univ i)) (hd : Expr)
    (path : Star s hd ∧ Compute.settled hd = true) (l : Answer d g x) (r : Answer d g y)
    (no : (¬ Has d g (.pack s x y)) → R)
    (yes : ∀ {m n A B}, Star s (.sigma m n A B) → Compute.settled (.sigma m n A B) = true →
      Types d g x A → Types d g y (Yuta.Term.subst [x] B) → Origin d g (.pack s x y) s → R) (f : R → T) :
    f (packAt ok w js hd path l r no yes) =
      packAt ok w js hd path l r (fun h => f (no h)) (fun h n a b j => f (yes h n a b j)) := by
  cases hd <;> try rfl
  unfold packAt
  dsimp only [Expr.casesOn]
  repeat' first | rfl | split

section
variable {A B S T m u : Expr} {b c : YutaUsage.Grant}

theorem exposeEq (h : Join S T) (m : Expr) :
    Join (exposePair S m) (exposePair T m) := by
  apply h.map (fun s => exposePair s m)
  intro a z e
  rw [exposePair_run,exposePair_run]
  apply (Par.same m).sub
  intro i
  cases i with
  | zero => exact .pack (e.shifted 2) (.same _) (.same _)
  | succ => exact .same _

theorem changeTwo (sig : Tidy d) {C D} (p : Join A C) (q : Join B D)
    (h : Types d (⟨c,B⟩::⟨b,A⟩::g) t u) :
    Types d (⟨c,D⟩::⟨b,C⟩::g) t u := by
  exact ((Retypes.refl.cons p).cons q).typed sig h

theorem Links.exposedType {R : Resolution} (w : Links nothing d d {} R) (sig : Tidy d)
    (ty : HasSort (TypesWith R d g) (.sigma b c A B)) (mt : HasSort (TypesWith R d (.index (.sigma b c A B)::g)) m) :
    HasSort (TypesWith R d (⟨c,B⟩::⟨b,A⟩::g)) (exposePair (.sigma b c A B) m) := by
  let P := Expr.sigma b c A B
  obtain ⟨l,j⟩ := ty
  obtain ⟨r,z⟩ := mt
  have pk : TypesWith R d (⟨c,B⟩::⟨b,A⟩::g) (.pack (lift 2 P) (.var 1) (.var 0)) (lift 2 P) := by
    have ty' := w.weaken sig (w.weaken sig j ⟨b,A⟩) ⟨c,B⟩
    rw [lift_add] at ty'
    have view : Join (lift 2 P) (.sigma b c (lift 2 A) (run (up (fun i => .var (i+2))) B)) := by
      unfold P
      rw [← runShift,runSigma]
      exact .refl _
    refine Yuta.Typing.Derivation.pack (l := l) (by simpa [P,lift,mapVars] using ty') view (.cons ?_ (.cons ?_ .nil))
    · rw [runEmpty,id_eq]; exact .var (b := ⟨b,A⟩) rfl
    · rw [openPair_second]; exact .var (b := ⟨c,B⟩) rfl
  have maps : ContextMap (TypesWith R d) (openPair P) (.index P::g) (⟨c,B⟩::⟨b,A⟩::g) := by
    exact ContextMap.expose (fun h => .var h) pk
  refine ⟨r,?_⟩
  rw [exposePair_run]
  simpa only [runUniv] using w.substitutionOn sig z (On.ofAll maps)

theorem pairScope {b c A B} (w : Formed d g) (ty : TypeOf d g (.sigma b c A B)) :
    Formed d (⟨c,B⟩::⟨b,A⟩::g) := by
  obtain ⟨_,p⟩ := ty
  obtain ⟨⟨_,l⟩,⟨_,z⟩⟩ := Has.sigma ⟨_,p⟩
  exact .cons (.cons w l) z

@[inline] def opens (ok : Ready d) (w : Formed d g) {x : Expr} (arg : Answer d g x) : PairAnswer d g x :=
  arg.pair (typeSN ok w) (fun u r => stepType ok u r) typeUnique

variable {x : Expr}

theorem splitPair {R : Resolution} (h : Has d g (.split x m t) R) :
    ∃ b c A B, TypesWith R d g x (.sigma b c A B) := by
  obtain ⟨_,o⟩ := h.origin
  cases o with | split k p _ _ => exact ⟨_,_,_,_,k.conv p⟩

/-- What a `split` asks of its motive and body, at the computed pair type. -/
theorem Has.split (sig : Tidy d) (j : Types d g x (.sigma b c A B))
    (h : Has d g (.split x m t)) :
    TypeOf d (.index (.sigma b c A B)::g) m ∧
      Types d (⟨c,B⟩::⟨b,A⟩::g) t (exposePair (.sigma b c A B) m) := by
  obtain ⟨_,o⟩ := h.origin
  cases o with
  | split k p z v =>
    have a := typeUnique k j
    obtain ⟨rfl,rfl,left,right⟩ := (p.symm.trans a).sigma
    exact ⟨⟨_,changeDomain sig a z⟩,(changeTwo sig left right v).conv (exposeEq a m)⟩

@[specialize cv] def splitAnswer [cv : Conversion] (ok : Ready d) (w : Formed d g) (j : Types d g x (.sigma b c A B))
    (ty : TypeOf d g (.sigma b c A B)) (motive : SortAnswer d (.index (.sigma b c A B)::g) m)
    (body : Answer d (⟨c,B⟩::⟨b,A⟩::g) t) : Answer d g (.split x m t) := by
  have sig := ok.tidy
  cases motive with
  | no bad => exact .no fun p => bad (Has.split sig j p).1
  | yes l z =>
    have wt := pairScope w ty
    have wf := (Links.unit sig).exposedType sig ty (m := m) ⟨_,z⟩
    exact .byRule (inline (against ok wt wf body)) (fun good => .split j (.refl _) z good)
      (fun _ => ⟨l,by simpa [Yuta.Term.subst,mapVars] using applyOne sig z j⟩)
      (fun h => (Has.split sig j h).2)

end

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

theorem Arms.move {n Ps k ps qs m} {cs : Yuta.Metatheory.Cases} (w : Meet ps qs) (len : ps.length = n) (neat : ∀ z ∈ cs, Neat k n z.1.1)
    (h : Arms d g n Ps k ps m cs) : Arms d g n Ps k qs m cs := by
  induction cs with
  | nil => exact .empty
  | cons z cs ih =>
    cases h with
    | branch scope i j r =>
      obtain ⟨_,e,u⟩ := scopeMeet (neat _ (List.mem_cons_self ..)) len scope (.refl m) w _
      exact .branch e i (j.conv (givenMeet u .nil w)) (ih (fun x hx => neat x (List.mem_cons_of_mem _ hx)) r)

-- The universe a motive lands in is read off its normal type.
theorem landsMap {l} (e : Expr) : ∀ f d, Yuta.Decision.Total.Lands l e → Yuta.Decision.Total.Lands l (mapVars f d e) := by
  induction e using Expr.rec (motive_2 := fun _ => True) with
  | univ => intro _ _ h; simpa [mapVars,Yuta.Decision.Total.Lands] using h
  | pi _ _ _ _ _ ih => intro f d h; simp only [mapVars,Yuta.Decision.Total.Lands] at h ⊢; exact ih _ _ h
  | nil | cons => trivial
  | _ => intro _ _ h; exact h.elim

theorem motiveLands (f : Decl) (k ps l) : Yuta.Decision.Total.Lands l (f.motive k ps l) := by
  have inner : Yuta.Decision.Total.Lands l (Yuta.Term.subst ps.reverse (motiveTy k f l)) := landsMap _ _ _ (Yuta.Decision.Total.Lands.fold l _ _)
  suffices ∀ (Ps ps seen : List Expr), Yuta.Decision.Total.Lands l (given .many seen Ps ps (Yuta.Term.subst _ (motiveTy k f l))) from this _ _ _
  intro Ps
  induction Ps with
  | nil => intro _ _; simpa [given] using inner
  | cons P Ps ih => intro qs seen; cases qs with
    | nil => simpa [given] using inner
    | cons q qs => rw [given]; exact landsMap _ _ _ (ih _ _)

@[specialize cv] def motiveOf [cv : Conversion] (ok : Ready d) (w : Formed d g) {k f ps m} (found : d.find k = some f)
    (params : Insts d g [] ((f.shape.indices.take f.params).map Binder.index) ps) (r : Answer d g m) :
    Yuta.Decision.Total.LevelAnswer (fun l => Types d g m (f.motive k ps l)) := by
  refine r.withHead ok w (fun n => .no fun ⟨_,j⟩ => n ⟨_,j⟩) ?_
  intro t j v n
  let l := motiveLevel t
  have target := ok.schema.motive g k f found ps params l
  let test := Conversion.settled _ _ (typeSN ok w v) (typeSN ok w target) n
  cases @decidable_of_iff _ _ (exactTarget j) test with
  | isTrue z => exact .yes l z
  | isFalse bad =>
    refine .no fun ⟨i,z⟩ => bad ?_
    have h : l = i := Yuta.Decision.Total.Lands.level ((motiveLands f k ps i).star (j.toHead n z))
    rw [h]; exact z

/-- Check the motive and methods at the subject's already normalized indices.
The caller retains those indices for the branch scopes. -/
@[specialize cv] def elimAt [cv : Conversion] (ok : Ready d) (w : Formed d g) {k f}
    (e : d.find k = some f) (p : Routes) (m : Expr) (bs : List Expr) (x : Expr)
    (mot : Answer d g m) (arms : Each (Answer d g) bs)
    (a : p.length = f.shape.rows.length ∧ bs.length = f.shape.rows.length ∧ Idle f.params m)
    (ix : List Expr) (formed : TypeOf d g (.fam k ix)) (subject : Types d g x (.fam k ix))
    (settled : Compute.settled (.fam k ix) = true) : Answer d g (.elim k p m bs x) := by
  have inst : Insts d g [] (f.shape.indices.map Binder.index) ix := by obtain ⟨_,q⟩ := formed; exact q.args e
  have le := uniformLength (ok.tidy.fams _ _ e).1
  have params := (inst.params le).1
  have len : (ix.take f.params).length = f.params := by
    have := instLength params; simp at this ⊢; omega
  have inv : Has d g (.elim k p m bs x) → (∃ l, Types d g m (f.motive k (ix.take f.params) l)) ∧
      Arms d g f.params (f.shape.indices.take f.params) k (ix.take f.params) m (f.shape.rows.zipIdx.zip (p.zip bs)) := by
    intro j
    obtain ⟨_,_,_,⟨h,_,_,size,_,⟨_,z⟩,arms⟩,xj,view⟩ := Yuta.Typing.Types.elimination j.choose_spec
    cases e.symm.trans h
    obtain ⟨_,n',near⟩ := starFam (subject.toHead settled (xj.conv view))
    cases n'
    have near := near.take f.params
    exact ⟨⟨_,z.conv (motiveMeet near)⟩,Arms.move near size (rowsZip (P := Neat _ _) (fun _ => ok.tidy.neat e) _ _) arms⟩
  cases inline (motiveOf ok w e params mot) with
  | no bad => exact .no fun j => bad (inv j).1
  | yes lv z =>
    exact .byRule (methods (typeSN ok w) typeUnique ok.schema w e params z (f.shape.rows.zipIdx.zip (p.zip bs))
        (fun _ _ _ _ mem => List.mem_zipIdx_iff_getElem?.mp (List.of_mem_zip mem).1) (arms.arms _ p))
      (fun good => .elim e a.1 a.2.1 subject (.refl _) len a.2.2 z good)
      (fun _ => ok.schema.target g k f e m lv x ix z formed subject)
      (fun h => (inv h).2)

@[inline] def elimWith [Conversion] {R : Type} (ok : Ready d) (w : Formed d g)
    (k : String) (p : Routes) (m : Expr) (bs : List Expr) (x : Expr)
    (mot : Answer d g m) (arms : Each (Answer d g) bs) (arg : Answer d g x)
    (no : (¬ Has d g (.elim k p m bs x)) → R)
    (next : ∀ f, d.find k = some f → ∀ ix, Types d g x (.fam k ix) →
      Compute.settled (.fam k ix) = true → Answer d g (.elim k p m bs x) → R)
    (result : {o // d.find k = o} := ⟨_,rfl⟩) : R :=
  match result with
  | ⟨none,e⟩ => no fun j => by obtain ⟨_,o⟩ := Has.origin j; cases o with | elim h => rw [e] at h; contradiction
  | ⟨some f,e⟩ => by
    if a : p.length = f.shape.rows.length ∧ bs.length = f.shape.rows.length ∧ Idle f.params m then
      refine arg.withHead ok w (fun bad => no fun j => by
        obtain ⟨_,_,_,_,v,_⟩ := Yuta.Typing.Types.elimination j.choose_spec; exact bad ⟨_,v⟩) ?_
      intro T v h settled
      have must : ∀ {ix}, Types d g x (.fam k ix) → ∃ iy, T = .fam k iy ∧ Meet ix iy :=
        fun l => starFam (v.toHead settled l)
      cases n : T with
      | fam key ix =>
        if eq : key = k then
          subst key
          have formed : TypeOf d g (.fam k ix) := n ▸ h
          have subject : Types d g x (.fam k ix) := n ▸ v
          exact next f e ix subject (n ▸ settled)
            (inline (elimAt ok w e p m bs x mot arms a ix formed subject (n ▸ settled)))
        else
          exact no fun j => by
            obtain ⟨_,o⟩ := Has.origin j
            cases o with
            | elim _ _ _ xj view =>
              obtain ⟨_,q,_⟩ := must (xj.conv view)
              exact eq (Expr.fam.inj (n.symm.trans q)).1
      | _ =>
        exact no fun j => by
          obtain ⟨_,o⟩ := Has.origin j
          cases o with
          | elim _ _ _ xj view => obtain ⟨_,q,_⟩ := must (xj.conv view); rw [n] at q; contradiction
    else
      exact no fun j => by
        obtain ⟨_,o⟩ := Has.origin j
        cases o with
        | elim h l r _ _ _ i => cases e.symm.trans h; exact a ⟨l,r,i⟩
end Yuta.Typing
