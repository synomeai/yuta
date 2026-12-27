import research.Right.Tree10
import research.Right.Transport11

/-! A test of transporting the unchanged relation At across a change
of indices. Both indices are closed functions and use the same source. -/
namespace Right.SameType11
open Surface Surface.Reread UK2 UK3 OneContext.Moves
open _root_.Param (Sig Decl Declared Types)
open Waiting3.Example (N z A nm mods)
open Flip5 (yes)
open Tree10 (arr fn)
open Tree10.Shift (generic ident special)

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

def F := arr N A
def diagonal (k : String) (X : Expr) : Decl :=
  ⟨k,0,some [],⟨[X,X],[⟨[.stored (.index X)],[.var 0,.var 0]⟩]⟩⟩
def tag : Decl := ⟨"At",0,some [],⟨[A],[⟨[.stored (.index A),.stored ⟨reuse,N⟩],[.var 1]⟩]⟩⟩
def d1 := Kept3.s.data (diagonal "Eq" F)
def d2 := d1.data (diagonal "EqN" N)
def d := d2.data tag
def M : Marks := ⟨Retry6.marks.ctor,fun k => k = "Eq" ∨ k = "EqN"⟩
def eq (x y : Expr) := Expr.fam "Eq" [x,y]

theorem nTy {D : Sig} {Γ} (found : D.find "N" = some Kept3.n) : Types D Γ N (.univ 0) :=
  .fam (f := Kept3.n) found .nil
theorem fTy {D : Sig} {Γ} (found : D.find "N" = some Kept3.n) : Types D Γ F (.univ 0) :=
  .pi (l := 0) (r := 0) (nTy found) (.pi (l := 0) (r := 0) (nTy found) (nTy found))

private theorem varAt {D : Sig} {Γ : Ctx} {i} {X Y : Expr} (e : Γ[i]? = some (.index X))
    (q : lift (i+1) X = Y) : Types D Γ (.var i) Y := q ▸ Types.var e

theorem declared : Declared d := by
  have h : Declared d1 := by
    refine .data (f := diagonal "Eq" F) Kept3.declared ⟨by decide,rfl,rfl⟩ (by decide) (by cbv)
      trivial ⟨fTy rfl,fTy rfl,trivial⟩ ?_
    intro r mem
    cases List.mem_singleton.mp mem
    refine ⟨fTy rfl,.cons ?_ (.cons ?_ .nil)⟩
    all_goals exact varAt (X := F) rfl (by cbv)
  have i : Declared d2 := by
    refine .data (f := diagonal "EqN" N) h ⟨by decide,rfl,rfl⟩ (by decide) (by cbv)
      trivial ⟨nTy rfl,nTy rfl,trivial⟩ ?_
    intro r mem
    cases List.mem_singleton.mp mem
    exact ⟨nTy rfl,.cons (varAt (X := N) rfl (by cbv)) (.cons (varAt (X := N) rfl (by cbv)) .nil)⟩
  have a : ∀ {Γ}, Types d2 Γ A (.univ 0) :=
    fun {_} => .pi (l := 0) (r := 0) (nTy rfl) (nTy rfl)
  refine .data (f := tag) i ⟨by decide,rfl,rfl⟩ (by decide) (by cbv)
    trivial ⟨a,trivial⟩ ?_
  intro r mem
  cases List.mem_singleton.mp mem
  exact ⟨a,nTy rfl,.cons (varAt (X := A) rfl (by cbv)) .nil⟩

-- Write the motives with the index binder of the actual translation.
def fork (C x l r : Expr) := Expr.elim "N" [[],[]] (.lam .many .index N C) [l,r] x
def gen := fn A (fn N (fn N (fork N (.app (.var 2) (.var 1)) z yes)))
def L := Expr.app gen ident
def R := fn N (fork A (.var 0) (fn N z) (fn N yes))

theorem leftEv : Ev L (.app generic ident) := by
  simp [Ev,L,gen,Tree10.Shift.generic,fn,fork,Tree10.fork,OneContext.Many.erase]
  exact .refl _
theorem rightEv : Ev R special := by
  simp [Ev,R,Tree10.Shift.special,fn,fork,Tree10.fork,OneContext.Many.erase]
  exact .refl _
theorem different : ¬ Ev L R :=
  fun e => Tree10.Shift.different (leftEv.symm.trans (e.trans rightEv))
theorem lClosed : Shut L := fixedRun (n := 0) (by cbv)
theorem rClosed : Shut R := fixedRun (n := 0) (by cbv)

theorem zTyped {Γ} : Types d Γ z N :=
  .intro (f := Kept3.n) (row := ⟨[],[]⟩) rfl rfl .nil
theorem sTyped {Γ} : Types d Γ yes N :=
  .intro (f := Kept3.n) (row := ⟨[],[]⟩) rfl rfl .nil
theorem aTyped {Γ} : Types d Γ A (.univ 0) :=
  .pi (l := 0) (r := 0) (nTy rfl) (nTy rfl)

#print axioms declared

theorem forkTyped {Γ x C l r} (q : C = N ∨ C = A)
    (j : Types d Γ x N) (a : Types d Γ l C) (b : Types d Γ r C) :
    Types d Γ (fork C x l r) C := by
  have land (u : Expr) : Join (.app (.lam .many .index N C) u) C := by
    apply UK3.Star.join
    refine .cons (.beta (.same _) (.same _)) ?_
    rcases q with rfl|rfl <;> simp [A,N,UK2.subst,mapVars] <;> exact .refl
  refine .conv (.elim (f := Kept3.n) (l := 0) (ix := []) rfl rfl rfl j (.refl _) rfl .zero ?_ ?_) (land x)
  · change Types d Γ _ (UK2.subst [] (.pi .many .index N (.univ 0)))
    rw [show UK2.subst [] (.pi .many .index N (.univ 0)) = .pi .many .index N (.univ 0) by cbv]
    apply _root_.Param.Types.lam (l := 0) (nTy rfl)
    rcases q with rfl|rfl
    · exact nTy rfl
    · exact aTyped
  · refine .branch (s := {}) rfl .zero (.conv a ?_) (.branch (s := {}) rfl .zero (.conv b ?_) .empty)
    all_goals
      apply Join.symm
      apply UK3.Star.join
      apply UK3.Compute.star (n := 80)
      rcases q with rfl|rfl <;> cbv

theorem rightTyped : Types d [] R F :=
  .lam (l := 0) (nTy rfl) (forkTyped (.inr rfl)
    (by simpa [N,lift,mapVars] using (Param.Types.var (d := d) (g := [⟨reuse,N⟩]) (i := 0) (b := ⟨reuse,N⟩) rfl))
    (.lam (l := 0) (nTy rfl) zTyped) (.lam (l := 0) (nTy rfl) sTyped))

theorem leftTyped : Types d [] L F := by
  have t : Types d [⟨reuse,N⟩,⟨reuse,N⟩,⟨reuse,A⟩] (.app (.var 2) (.var 1)) N := by
    let Γ : Ctx := [⟨reuse,N⟩,⟨reuse,N⟩,⟨reuse,A⟩]
    have f : Types d Γ (.var 2) A := by
      simpa [A,N,lift,mapVars] using (Param.Types.var (d := d) (g := Γ) (i := 2) (b := ⟨reuse,A⟩) rfl)
    have y : Types d Γ (.var 1) (UK2.subst [] N) := by
      simpa [N,UK2.subst,lift,mapVars] using (Param.Types.var (d := d) (g := Γ) (i := 1) (b := ⟨reuse,N⟩) rfl)
    have j := Param.Types.app (x := .var 1) f (.refl _) (.cons y .nil)
    simpa [Γ,N,UK2.subst,mapVars] using j
  have jt : Types d [] gen (arr A F) := .lam (l := 0) aTyped (.lam (l := 0) (nTy rfl)
    (.lam (l := 0) (nTy rfl) (forkTyped (.inl rfl) t zTyped sTyped)))
  have it : Types d [] ident (UK2.subst [] A) := by
    rw [show UK2.subst [] A = A by cbv]
    refine .lam (l := 0) (nTy rfl) ?_
    simpa [N,lift,mapVars] using (Param.Types.var (d := d) (g := [⟨reuse,N⟩]) (i := 0) (b := ⟨reuse,N⟩) rfl)
  have j := Param.Types.app (x := ident) jt (.refl _) (.cons it .nil)
  rwa [show UK2.subst [ident] F = F by cbv] at j

theorem lMember : El d.fams L F := El.of declared rfl leftTyped
theorem rMember : El d.fams R F := El.of declared rfl rightTyped

theorem empty {u} (sh : Shut u) (m : El d.fams u (eq L R)) : False := by
  obtain ⟨i,row,ys,tag',_,_,_,same⟩ :=
    m.data declared rfl (f := diagonal "Eq" F) rfl rfl sh (by
      simp only [List.mem_cons,List.not_mem_nil,or_false]
      rintro _ (rfl|rfl)
      · exact lClosed
      · exact rClosed)
  cases i with
  | succ i => cases tag'
  | zero =>
    cases tag'
    cases same with | cons a tail =>
      cases tail with | cons b _ => exact different (a.trans b.symm)

def reflR := Expr.intro "Eq" 0 [R]
theorem inhabited : El d.fams reflR (eq R R) := by
  have v := El.intro declared rfl (key := "Eq") (f := diagonal "Eq" F) (j := 0)
    (r := ⟨[.stored (.index F)],[.var 0,.var 0]⟩) (ys := [R]) rfl rfl
    (show Vals _ _ _ _ from ⟨by rw [show UK2.subst [] (Field.binding "Eq" (.stored (.index F))).ty = F by cbv]; exact rMember,trivial⟩)
  simpa [eq,reflR,UK2.subst,mapVars,UK3.lift_zero] using v

#print axioms leftTyped
#print axioms rightTyped
#print axioms empty
#print axioms inhabited

theorem canon {u} (sh : Shut u) (j : El d.fams u N) : Ev u z ∨ Ev u yes := by
  obtain ⟨i,row,ys,tag',_,ev,vs,_⟩ := j.data declared rfl (f := Kept3.n) rfl rfl sh (by simp)
  match i with
  | 0 =>
    cases tag'
    cases ys with
    | nil => exact .inl ev
    | cons => cases vs
  | 1 =>
    cases tag'
    cases ys with
    | nil => exact .inr ev
    | cons => cases vs
  | _+2 => cases tag'

theorem computes (u) (sh : Shut u) (j : El d.fams u N) :
    Ev (.app L u) (fn N u) ∧ Ev (.app R u) (fn N u) := by
  have move : ∀ x, Ev u x → Ev (fn N u) (fn N x) := by
    intro x h
    simp only [Ev,fn,OneContext.Many.erase] at *
    exact h.map (.lam .many reuse (.univ 0)) (fun p => .lam (.same _) p) (fun p => .lam (.same _) p)
  rcases canon sh j with p|p
  all_goals
    constructor <;> refine ((Ev.refl _).app p).trans (Ev.trans ?_ (move _ p).symm) <;>
      (apply Even.of; apply UK3.Star.join; apply UK3.Compute.star (n := 80); cbv)

theorem together : Meets d F L R := .each (.refl _) fun u sh j =>
  .same ((computes u sh j).1.trans (computes u sh j).2.symm)

def source : Meaning.Val := .fn "M" [] ["y","w"] (nm "y")

theorem second {u w K} (sh : Shut u) (v : At d M mods K w u N) :
    At d M mods K (.fn "M" [("y",w)] ["w"] (nm "y")) (fn N u) A := by
  rw [At.eq]
  refine .fn (.refl _) ?_
  intro k b X B e J n lt w' x r _ _ _ ok
  have out := (e.ofPi.2.inst (.refl x)).symm
  rw [show UK2.subst [x] N = N by simp [N,UK2.subst,mapVars]] at out
  have red : Ev (.app (fn N u) x) u := by
    refine Ev.beta.trans ?_
    rw [← UK3.runPlug,sh]
    exact .refl _
  match n with
  | 0 | 1 => cases ok
  | n+2 =>
    change some w = some r at ok
    cases ok
    exact (v.down (J := J) (by omega)).conv red out

theorem rightAt (K : Nat) : At d M mods K source R F := by
  rw [At.eq]
  refine .fn (.refl _) ?_
  intro k b X B e J n lt w u r sh j a ok
  obtain ⟨dom,cod⟩ := e.ofPi
  have out := (cod.inst (.refl u)).symm
  rw [show UK2.subst [u] A = A by simp [A,N,UK2.subst,mapVars]] at out
  match n with
  | 0 => cases ok
  | n+1 =>
    rw [Meaning.applyAt,Meaning.applyAt] at ok
    change some (Meaning.Val.fn "M" [("y",w)] ["w"] (nm "y")) = some r at ok
    cases ok
    exact (second sh ((a.down (J := J) (by omega)).conv (.refl _) dom)).conv
      (computes u sh (j.conv dom.symm)).2 out
    simp

theorem leftAt (K : Nat) : At d M mods K source L F := At.meets together (rightAt K)
#print axioms leftAt

/-- Both representatives must be closed members, agree at every argument
and be related to the same source value at every observation depth. -/
structure Joint (x X y Y : Expr) : Prop where
  left : Shut x ∧ El d.fams x X
  right : Shut y ∧ El d.fams y Y
  meet : Meets d X x y ∧ Meets d Y y x
  value : ∃ w, ∀ K, At d M mods K w x X ∧ At d M mods K w y Y

inductive Indices : List Expr → List Expr → List Expr → List Expr → List Expr → Prop where
  | nil : Indices xs ys [] [] []
  | cons : Joint x (UK2.subst xs a) y (UK2.subst ys a) →
      Indices (x::xs) (y::ys) As us vs → Indices xs ys (a::As) (x::us) (y::vs)

inductive SameType : Expr → Expr → Prop where
  | refl : SameType a a
  | fam : d.find k = some f → Indices [] [] f.shape.indices xs ys →
      SameType (.fam k xs) (.fam k ys)
  | pi : SameType X Y →
      (∀ x y, Joint x X y Y → SameType (UK2.subst [x] B) (UK2.subst [y] C)) →
      SameType (.pi k b X B) (.pi k b Y C)
  | sigma : SameType X Y →
      (∀ x y, Joint x X y Y → SameType (UK2.subst [x] B) (UK2.subst [y] C)) →
      SameType (.sigma b c X B) (.sigma b c Y C)

theorem index : Joint L F R F := by
  refine ⟨⟨lClosed,lMember⟩,⟨rClosed,rMember⟩,⟨together,?_⟩,
    source,fun K => ⟨leftAt K,rightAt K⟩⟩
  exact .each (.refl _) fun u sh j => .same ((computes u sh j).2.trans (computes u sh j).1.symm)

theorem equalities : SameType (eq L R) (eq R R) := by
  refine .fam (f := diagonal "Eq" F) rfl (.cons ?_ (.cons ?_ .nil))
  · simpa [F,A,N,arr,UK2.subst,mapVars] using index
  · have q : Joint R F R F := ⟨index.right,index.right,⟨.same (.refl _),.same (.refl _)⟩,
      source,fun K => ⟨rightAt K,rightAt K⟩⟩
    simpa [F,A,N,arr,UK2.subst,mapVars] using q

def X := arr (eq L R) N
def Y := arr (eq R R) N
def val := Meaning.Val.fn "M" [] ["p"] (nm "Z")
def termS := fn (eq L R) yes

theorem domains : SameType X Y :=
  .pi equalities fun _ _ _ => by simp [N,UK2.subst,mapVars]; exact .refl

theorem before (K) : At d M mods K val termS X := by
  rw [At.eq]
  refine .fn (.refl _) ?_
  intro k b A B e J n lt w u r sh j
  exact (empty sh (j.conv e.ofPi.1.symm)).elim

theorem after : ¬ At d M mods (0 + Reread.cost 2 + 1) val termS Y := by
  intro h
  have p : At d M mods (0 + Reread.cost 2) .proof reflR (eq R R) :=
    .proof (.eq (.refl _) (.inl rfl))
  have run : Meaning.applyAt mods 2 val [.proof] = some (.con "Z" []) := by cbv
  have out := h.app (J := 0) (Nat.lt_succ_self _) (fixedRun (n := 0) (by cbv)) inhabited p run
  have e : Ev (.app termS reflR) yes := by
    apply Even.of; apply UK3.Star.join; apply UK3.Compute.star (n := 100); cbv
  have bad := out.conv e.symm (show Ev N (UK2.subst [reflR] N) by simp [N,UK2.subst,mapVars]; exact .refl _)
  rw [At.eq] at bad
  cases bad with
  | con _ h m =>
    obtain ⟨rfl,rfl,_⟩ := h.ofIntro
    simp [M,Retry6.marks] at m

theorem noTransport : ¬ (∀ {a b w t K}, SameType a b →
    (At d M mods K w t a ↔ At d M mods K w t b)) :=
  fun move => after ((move domains).mp (before _))

#print axioms index
#print axioms domains
#print axioms noTransport

theorem eqTy {x y} (i : Types d [] x F) (j : Types d [] y F) :
    Types d [] (eq x y) (.univ 0) := by
  refine .fam (f := diagonal "Eq" F) rfl (.cons ?_ (.cons ?_ .nil))
  · rw [runEmpty]; exact i
  · change Types d [] y (UK2.subst [x] F)
    rw [show UK2.subst [x] F = F by simp [F,A,arr,N,UK2.subst,mapVars]]
    exact j

def termT := fn (eq R R) yes

theorem types : Types d [] X (.univ 0) ∧ Types d [] Y (.univ 0) :=
  ⟨.pi (l := 0) (r := 0) (eqTy leftTyped rightTyped) (nTy rfl),
   .pi (l := 0) (r := 0) (eqTy rightTyped rightTyped) (nTy rfl)⟩

theorem terms : Types d [] termS X ∧ Types d [] termT Y ∧ Ev termS termT := by
  refine ⟨.lam (l := 0) (eqTy leftTyped rightTyped) sTyped,
    .lam (l := 0) (eqTy rightTyped rightTyped) sTyped,?_⟩
  simp only [Ev,termS,termT,fn,OneContext.Many.erase]
  exact .refl _

theorem noTypedTransport : ¬ (∀ {a b w t u K}, SameType a b →
    Types d [] t a → Types d [] u b → Ev t u →
    (At d M mods K w t a ↔ At d M mods K w u b)) := by
  intro move
  exact after (((move domains terms.1 terms.2.1 terms.2.2).mp (before _)).conv terms.2.2 (.refl _))

theorem atFamily {s : Sig} {m : Marks} {ms K w t k xs ys f}
    (found : s.find k = some f) (size : f.params = 0)
    (h : At s m ms K w t (.fam k xs)) : At s m ms K w t (.fam k ys) := by
  exact Transport11.Transfers.fam found (by rw [size]; exact .nil) h

#print axioms noTypedTransport
#print axioms atFamily

def flip := fn N (fork N (.var 0) yes z)
def red := Expr.app flip z

theorem flipTyped : Types d [] flip A :=
  .lam (l := 0) (nTy rfl) (forkTyped (.inl rfl)
    (by simpa [N,lift,mapVars] using (Param.Types.var (d := d) (g := [⟨reuse,N⟩]) (i := 0) (b := ⟨reuse,N⟩) rfl))
    sTyped zTyped)

theorem redTyped : Types d [] red N := by
  have j := Param.Types.app (x := z) flipTyped (.refl _) (.cons (by rw [runEmpty]; exact zTyped) .nil)
  simpa [red,N,UK2.subst,mapVars] using j

theorem redEq : Ev red yes := by computeEv
theorem atS {K} : At d M mods K (.con "S" []) yes N := by
  rw [At.eq]
  exact .con (g := Kept3.n) (r := ⟨[],[]⟩) (.refl _) (.refl _) ⟨rfl,.inr ⟨rfl,rfl⟩⟩ rfl rfl .nil
theorem atZ {K} : At d M mods K (.con "Z" []) z N := by
  rw [At.eq]
  exact .con (g := Kept3.n) (r := ⟨[],[]⟩) (.refl _) (.refl _) ⟨rfl,.inl ⟨rfl,rfl⟩⟩ rfl rfl .nil

theorem redIndex : Joint red N yes N :=
  ⟨⟨fixedRun (n := 0) (by cbv),El.of declared rfl redTyped⟩,
   ⟨fixedRun (n := 0) (by cbv),El.of declared rfl sTyped⟩,
   ⟨.same redEq,.same redEq.symm⟩,.con "S" [],fun _ => ⟨atS.conv redEq (.refl _),atS⟩⟩

theorem type10Eq : SameType (.fam "EqN" [red,red]) (.fam "EqN" [yes,yes]) := by
  refine .fam (f := diagonal "EqN" N) rfl (.cons ?_ (.cons ?_ .nil))
  all_goals simpa [N,UK2.subst,mapVars] using redIndex

theorem type10EqAt {K w t} :
    At d M mods K w t (.fam "EqN" [red,red]) ↔ At d M mods K w t (.fam "EqN" [yes,yes]) :=
  ⟨atFamily (f := diagonal "EqN" N) rfl rfl,atFamily (f := diagonal "EqN" N) rfl rfl⟩

theorem tagAt {K w t x y} :
    At d M mods K w t (.fam "At" [x]) ↔ At d M mods K w t (.fam "At" [y]) :=
  ⟨atFamily (f := tag) rfl rfl,atFamily (f := tag) rfl rfl⟩

theorem bit {K w i} (h : At d M mods K w (.intro "N" i []) N) :
    (i = 0 ∧ w = .con "Z" []) ∨ (i = 1 ∧ w = .con "S" []) := by
  obtain ⟨name,vs,g,row,rfl,mark,_,_,args⟩ :=
    At.ofFam (as := []) (as' := []) (ix := []) (ys := []) (k := "N") (k' := "N")
      (j := i) (by simp [M]) h
      (by intro g eq; change some Kept3.n = some g at eq; cases eq; rfl) (fun _ => rfl)
  generalize fieldsAt g "N" [] row = fields at args
  cases args
  rcases mark.2 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp

def orig := Meaning.Val.fn "M" [] ["b"] Flip5.flipBody

theorem flipAt (K : Nat) : At d M mods K orig flip A := by
  rw [At.eq]
  refine .fn (.refl _) ?_
  intro k b X B e J n lt w u r sh j a ok
  obtain ⟨dom,cod⟩ := e.ofPi
  have out := (cod.inst (.refl u)).symm
  rw [show UK2.subst [u] N = N by simp [N,UK2.subst,mapVars]] at out
  rcases canon sh (j.conv dom.symm) with p|p
  · have ww := bit (i := 0) (a.conv p.symm dom)
    simp only [Nat.zero_ne_one,false_and,or_false,true_and] at ww
    subst w
    match n with
    | 0 | 1 | 2 => cases ok
    | n+3 =>
      change some (Meaning.Val.con "S" []) = some r at ok
      cases ok
      exact atS.conv (((Ev.refl flip).app p).trans redEq) out
  · have ww := bit (i := 1) (a.conv p.symm dom)
    simp only [Nat.one_ne_zero,false_and,false_or,true_and] at ww
    subst w
    match n with
    | 0 | 1 | 2 => cases ok
    | n+3 =>
      change some (Meaning.Val.con "Z" []) = some r at ok
      cases ok
      exact atZ.conv (((Ev.refl flip).app p).trans (by computeEv)) out

theorem type10Data : SameType (.fam "At" [flip]) (.fam "At" [flip]) := by
  have j : Shut flip ∧ El d.fams flip A := ⟨fixedRun (n := 0) (by cbv),El.of declared rfl flipTyped⟩
  refine .fam (f := tag) rfl (.cons ?_ .nil)
  rw [runEmpty]
  exact ⟨j,j,⟨.same (.refl _),.same (.refl _)⟩,orig,fun K => ⟨flipAt K,flipAt K⟩⟩

#print axioms type10Eq
#print axioms type10EqAt
#print axioms type10Data
#print axioms tagAt
theorem indexAt {w t K} : At d M mods K w t (eq L R) ↔ At d M mods K w t (eq R R) :=
  ⟨atFamily (f := diagonal "Eq" F) rfl rfl,atFamily (f := diagonal "Eq" F) rfl rfl⟩

theorem notIncluded : ¬ Transport11.Includes d (eq R R) (eq L R) := by
  intro sub
  have sh : Shut reflR := fixedRun (n := 0) (by cbv)
  exact empty sh (sub _ sh inhabited)

theorem noDomain : ¬ (∀ a b, SameType a b → Transport11.Includes d b a) :=
  fun h => notIncluded (h _ _ equalities)

#print axioms indexAt
#print axioms noDomain

theorem reflTyped : Types d [] reflR (eq R R) := by
  have j := Param.Types.intro (d := d) (g := []) (key := "Eq") (j := 0)
    (f := diagonal "Eq" F) (row := ⟨[.stored (.index F)],[.var 0,.var 0]⟩)
    (xs := [R]) rfl rfl (.cons (by rw [runEmpty]; exact rightTyped) .nil)
  simpa [eq,reflR,UK2.subst,mapVars,UK3.lift_zero] using j

theorem noTypedArgument : ¬ ∃ u, Shut u ∧ Types d [] u (eq L R) := by
  rintro ⟨u,sh,j⟩
  exact empty sh (El.of declared rfl j)

#print axioms types
#print axioms terms
#print axioms reflTyped
#print axioms noTypedArgument
end Right.SameType11
