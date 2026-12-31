import research.Copyable.Requirements

/-! Compute a proposal from written guards and short normal forms, then
validate it with a proof-producing Walk. The typed proposal pass is used
only when a stored type needs more reduction. No enumeration or dataR.
Failure does not prove impossibility. -/
namespace Yuta.Admission.Requirements
open Yuta.Term Yuta.Metatheory Yuta.Typing YutaUsage
open Yuta.Structural (edges leave Clear released)
variable {D : Fams} {f : Decl} {n : List Nat} {g : Ctx} {xs : List Expr}

abbrev Evidence (P : Prop) := Option (PLift P)

theorem spineOf (a : SmallW (D.opened f n) g (.fam f.name xs)) : Spine D f n g xs := by
  obtain ⟨ty,u,z⟩ := a
  refine ⟨ty,?_⟩
  cases z with
  | useFam key args _ =>
    simp [Fams.opened,Sig.data,Sig.find,Table.find,Decl.header,declStill] at key
    subst_vars
    exact ⟨_,args⟩

instance (n : List Nat) (r : Req) : Decidable (holds n r) :=
  by unfold holds Clear; infer_instance

instance (m : Mode) : Decidable (Multi m) := by unfold Multi; infer_instance

def logR (ok : Ready (D.opened f n).sig) {h : Ctx} (w : Formed (D.opened f n).sig h)
    (k : Keep f.params n g (marks h)) (b : Binder) (a : SmallW (D.opened f n) h b.ty) :
    Evidence (ActualLog D f n g.length h b) :=
  let sn := typeSN ok w (a := still b.ty) ⟨0,a.1⟩
  let log := project f.params g (edges D.sig (Yuta.Decision.Total.nf (still b.ty) sn))
  if m : Multi b.mode → holds n log then
    match e : f.share with
    | none => some ⟨⟨g,sn,rfl,k,m,by simp [e]⟩⟩
    | some s =>
      if c : b.mode.consumes = true → holds (n++s) log then
        some ⟨⟨g,sn,rfl,k,m,by intro q eq; rw [e,Option.some.injEq] at eq; subst q; exact c⟩⟩
      else none
  else none

theorem keepTel {h : Ctx} {i : Nat} (k : Keep f.params n g (marks h)) (l : g.length = i)
    (as : List Expr) : Keep f.params n (paramCtx (List.range f.params) i g as)
      (marks (paramCtx n i h as)) := by
  induction as generalizing i g h with
  | nil => exact k
  | cons a as ih => exact ih (keepParam Retains.range k l (still a)) (congrArg Nat.succ l)

def childR (f : Decl) (n : List Nat) (m : Mode) :
    Evidence (Multi m → ∃ q, f.share = some q ∧ q ⊆ n) :=
  if a : Multi m then
    match f.share with
    | none => none
    | some q => if b : q ⊆ n then some ⟨fun _ => ⟨_,rfl,b⟩⟩ else none
  else some ⟨fun z => (a z).elim⟩

/-- The full-mark context supplies levels for the log. This pass checks the
inferred context. Each field supplies the context for its successor. -/
def observe (ok : Ready (D.opened f n).sig) (res : List Expr) :
    {g h : Ctx} → Formed (D.opened f n).sig h → Keep f.params n g (marks h) →
    (fs : List Field) → Evidence (ObservedRow D f n res g.length h fs)
  | _,_,w,_,[] =>
    if early : Yuta.Decision.Total.earlier f.name (res.map still) = true then
      match smallWR (D:=D.opened f n) ok w (.fam f.name res) with
      | .isTrue a => some ⟨⟨early,spineOf a⟩⟩
      | .isFalse _ => none
    else none
  | g,h,w,k,x::fs =>
    if quiet : QuietW f.name x then
      match smallWR (D:=D.opened f n) ok w (x.binding f.name).ty with
      | .isFalse _ => none
      | .isTrue a =>
        let b : Binder := ⟨(x.binding f.name).mode,still (x.binding f.name).ty⟩
        let part := (show Evidence (match (generalizing := false) x with
          | .stored t => SmallW (D.opened f n) h t.ty ∧ ActualLog D f n g.length h t
          | .child m ix => Spine D f n h ix ∧ (Multi m → ∃ q, f.share = some q ∧ q ⊆ n)) from
          by
            cases x with
            | stored t => exact (logR (D:=D) (f:=f) (n:=n) ok w k t a).map fun z => ⟨⟨a,z.down⟩⟩
            | child m ix => exact (childR f n m).map fun z => ⟨⟨spineOf a,z.down⟩⟩)
        match part with
        | none => none
        | some z =>
          (observe ok res (formedOn (D:=D.opened f n) w (b:=b) ⟨0,a.1⟩)
            (k.cons b) fs).map fun tail => ⟨⟨quiet,z.down,tail.down⟩⟩
    else none

def every {α : Type} {P : α → Prop} (check : ∀ a, Evidence (P a)) :
    (xs : List α) → Evidence (∀ x ∈ xs, P x)
  | [] => some ⟨by simp⟩
  | x::xs => match check x with
    | none => none
    | some h => (every check xs).map fun z => ⟨List.forall_mem_cons.mpr ⟨h.down,z.down⟩⟩

abbrev ctx (f : Decl) (n : List Nat) := paramCtx n 0 [] (f.shape.indices.take f.params)

theorem ctxLength (a : HeadW D f n) : (ctx f (List.range f.params)).length = f.params := by
  have t := paramLike (need:=List.range f.params) (i:=0) (as:=f.shape.indices.take f.params)
    (show Alike [] [] from rfl)
  simpa [ctx,Nat.min_eq_left (paramsBound a)] using congrArg List.length t

def rowsR (K : Declared D.sig) (a : HeadW D f n) :
    Evidence (∀ row ∈ f.shape.rows, ObservedRow D f n row.result f.params (ctx f n) (row.fields.drop f.params)) :=
  every (fun row => by
    have k := keepTel (f:=f) (n:=n) (g:=[]) (h:=[]) (i:=0) (by simp [Keep,marks]) rfl
      (f.shape.indices.take f.params)
    exact cast (congrArg (fun i => Evidence (ObservedRow D f n row.result i (ctx f n)
      (row.fields.drop f.params))) (ctxLength a))
      (observe (D:=D) (f:=f) (n:=n) (a.header K).ready row.result (ParamsW.opened K a) k _)) _

def Observations (D : Fams) (f : Decl) (n : List Nat) :=
  ∀ row ∈ f.shape.rows, ObservedRow D f n row.result f.params (ctx f n) (row.fields.drop f.params)

def certify (K : Declared D.sig) (f : Decl) (n : List Nat) : Evidence (HeadW D f n ∧ Observations D f n) :=
  match headWR K.ready f n with
  | .isFalse _ => none
  | .isTrue h => (rowsR K h).map fun rows => ⟨⟨h,rows.down⟩⟩

structure Log where
  need : Req := []
  share : Req := []
  loop : Bool := false

def Log.add (a b : Log) : Log :=
  ⟨a.need ++ b.need, a.share ++ b.share, a.loop || b.loop⟩

def Log.solve (a : Log) : List Nat × Option (List Nat) :=
  let ids := fun r : Req => (r.filterMap id).eraseDups
  let n := ids (if a.loop then a.need ++ a.share else a.need)
  (n, if none ∈ a.share then none else some ((ids a.share).filter fun j => j ∉ n))

@[inline] def Log.child (m : Mode) : Log := {loop := decide (Multi m)}

@[inline] def Log.stored (D : Fams) (p : Nat) (g : Ctx) (m : Mode) (normal : Expr) : Log :=
  let r := project p g (edges D.sig normal)
  ⟨if Multi m then r else [], if m.consumes then r else [], false⟩

def scanRow (D : Fams) (p : Nat) {O : Fams} (ok : Ready O.sig) (key : String) :
    {g : Ctx} → Formed O.sig g → List Field → Option Log
  | _,_,[] => some {}
  | g,w,x::fs =>
    match smallWR (D:=O) ok w (x.binding key).ty with
    | .isFalse _ => none
    | .isTrue a =>
      let b := x.binding key
      let here : Log := match (generalizing := false) x with
        | .child .. => Log.child b.mode
        | .stored _ =>
          let sn := typeSN ok w (a:=still b.ty) ⟨0,a.1⟩
          Log.stored D p g b.mode (Yuta.Decision.Total.nf (still b.ty) sn)
      (scanRow D p (O:=O) ok key (formedOn (D:=O) w (b:=⟨b.mode,still b.ty⟩) ⟨0,a.1⟩) fs).map here.add

/-- A variable of explicitly written Π type exposes its argument mode
without normalizing a possibly untyped expression. -/
def takesCopy : Expr → Bool
  | .pi _ .copied .. => true
  | _ => false

/-- Track written argument modes alongside the binder depth. The final
Walk also checks domains that only become visible after conversion. -/
def inside (D : Fams) (p : Nat) (i : Nat) (args : List Bool) (t : Expr) : Req :=
  let atLevel := fun j => if j < i ∧ i-1-j < p then [some (i-1-j)] else []
  let demand := fun a => req D.sig atLevel a
  let ask := fun (b : Mode) a => if Multi b then demand a else []
  match t with
  | .pi _ b a e | .lam _ b a e => ask b a ++ inside D p i args a ++ inside D p (i+1) (takesCopy a :: args) e
  | .sigma b c a e =>
    let extra := if Multi c then
      req D.sig (fun j => (leave b (some j)).flatMap (fun x => x.elim [none] atLevel)) e
      else []
    ask b a ++ extra ++ inside D p i args a ++ inside D p (i+1) (takesCopy a :: args) e
  | .app a e =>
    let extra := match a with
      | .lam _ .copied .. => demand e
      | .var j => if args[j]? == some true then demand e else []
      | _ => []
    extra ++ inside D p i args a ++ inside D p i args e
  | .pack a x y => inside D p i args a ++ inside D p i args x ++ inside D p i args y
  | .split a x y => inside D p i args a ++ inside D p (i+1) (false::args) x ++ inside D p (i+2) (false::false::args) y
  | .fam k xs | .intro k _ xs =>
    (D.need k).flatMap (fun j => (xs[j]?.map demand).getD []) ++
      xs.attach.flatMap fun x => inside D p i args x.val
  | .elim _ _ m bs x =>
    inside D p i args m ++ inside D p i args x ++ bs.attach.flatMap fun b => inside D p i args b.val
  | _ => []
termination_by sizeOf t
decreasing_by
  all_goals first | decreasing_tactic | (have := List.sizeOf_lt_of_mem x.property; simp_wf; omega) |
    (have := List.sizeOf_lt_of_mem b.property; simp_wf; omega)

def written (D : Fams) (f : Decl) : Req :=
  let p := f.params
  let step := fun (acc : Req × List Bool) (ti : Expr × Nat) =>
    (acc.1 ++ inside D p ti.2 acc.2 ti.1,takesCopy ti.1 :: acc.2)
  let head := f.shape.indices.zipIdx.foldl step ([],[])
  let params := ((f.shape.indices.take p).map takesCopy).reverse
  head.1 ++ f.shape.rows.flatMap fun row =>
    let fields := (row.fields.drop p).zipIdx.foldl (fun acc (x,i) =>
      step acc ((x.binding f.name).ty,p+i)) ([],params)
    fields.1 ++ row.result.flatMap (inside D p row.fields.length fields.2)

/-- Propose under full permissions. Certification below repeats the header
and field walks with the solved permissions, also checking the row results. -/
def scan (K : Declared D.sig) (f : Decl) : Option Log :=
  let broad := {f with share := some []}
  match headWR K.ready broad (List.range f.params) with
  | .isFalse _ => none
  | .isTrue h =>
    f.shape.rows.foldlM (fun acc row =>
      (scanRow D f.params (O:=D.opened broad []) (h.header K).ready f.name (ParamsW.opened (need:=List.range f.params) K h)
        (row.fields.drop f.params)).map acc.add) {need := written D f}


/-- Check a single head reduction before requesting a normalizer that
needs typing evidence. This step also handles a visible pair elimination. -/
def shortNF (t : Expr) : Option Expr :=
  let u := (Yuta.Term.step t).getD t
  if Yuta.Metatheory.Compute.settled u then some u else none

theorem shortNF_eq {t u} (sn : SN t) (e : shortNF t = some u) : Yuta.Decision.Total.nf t sn = u := by
  have h : Join t ((Yuta.Term.step t).getD t) := by
    cases a : Yuta.Term.step t with
    | none => exact Star.join .refl
    | some _ => exact (headPar a).join
  unfold shortNF at e
  dsimp only at e
  split at e
  · rename_i settled
    cases e
    have r := Yuta.Decision.Total.reaches sn
    exact Yuta.Metatheory.Compute.unique (r.1.join.symm.trans h) r.2 settled
  · contradiction

/-- A recursive occurrence contributes only its mode. A stored type with
a short normal form needs no typing derivation to compute its copy requirements.
An unresolved reduction requests the typed normalizer, never rejection. -/
def previewRow (D : Fams) (p : Nat) (key : String) : Ctx → List Field → Option Log
  | _,[] => some {}
  | g,x::fs => do
    let b := x.binding key
    let here ← (match x with
      | .child .. => some (Log.child b.mode)
      | .stored _ =>
        (shortNF (still b.ty)).map (Log.stored D p g b.mode))
    (previewRow D p key (⟨b.mode,still b.ty⟩::g) fs).map here.add

theorem previewRow_eq (D : Fams) (p : Nat) {O : Fams} (ok : Ready O.sig) (key : String)
    {w : Formed O.sig g} {fs : List Field} {a b : Log}
    (x : previewRow D p key g fs = some a)
    (y : scanRow D p (O:=O) ok key w fs = some b) : a = b := by
  induction fs generalizing a b g with
  | nil => rw [previewRow] at x; rw [scanRow] at y; exact Option.some.inj (x.symm.trans y)
  | cons t fs ih =>
    rw [previewRow.eq_def] at x
    rw [scanRow.eq_def] at y
    dsimp only at y x
    split at y
    · contradiction
    rename_i j _
    obtain ⟨v,m,e⟩ := Option.map_eq_some_iff.mp y
    obtain ⟨r,z,k⟩ := Option.bind_eq_some_iff.mp x
    obtain ⟨u,h,l⟩ := Option.map_eq_some_iff.mp k
    have same := ih h m
    subst a b u
    cases t with
    | child mode ix =>
      simp only [Option.some.injEq] at z
      subst r; rfl
    | stored t =>
      simp only [Field.binding] at z
      obtain ⟨normal,eq,rfl⟩ := Option.map_eq_some_iff.mp z
      have sn := typeSN ok w (a:=still t.ty) ⟨0,j.1⟩
      simp only [Field.binding,shortNF_eq sn eq]

def preview (D : Fams) (f : Decl) : Option Log :=
  f.shape.rows.foldlM (fun acc row =>
    (previewRow D f.params f.name (ctx f (List.range f.params))
      (row.fields.drop f.params)).map acc.add) {need := written D f}

theorem foldAgree {α : Type} {u v : α → Option Log}
    (agree : ∀ x a b, u x = some a → v x = some b → a = b)
    (xs : List α) (init : Log) {a b}
    (s : xs.foldlM (fun acc x => (u x).map acc.add) init = some a)
    (t : xs.foldlM (fun acc x => (v x).map acc.add) init = some b) : a = b := by
  induction xs generalizing init with
  | nil => exact Option.some.inj (s.symm.trans t)
  | cons x xs ih =>
    rw [List.foldlM_cons] at s t
    obtain ⟨_,m,r⟩ := Option.bind_eq_some_iff.mp s
    obtain ⟨_,l,w⟩ := Option.bind_eq_some_iff.mp t
    obtain ⟨c,h,rfl⟩ := Option.map_eq_some_iff.mp m
    obtain ⟨d,k,rfl⟩ := Option.map_eq_some_iff.mp l
    cases agree x c d h k
    exact ih _ r w

theorem preview_eq (K : Declared D.sig) {a b}
    (s : preview D f = some a) (t : scan K f = some b) : a = b := by
  unfold scan at t
  dsimp only at t
  split at t
  · contradiction
  rename_i h _
  exact foldAgree (fun _ _ _ => previewRow_eq D f.params (O:=D.opened {f with share := some []} [])
    (w:=ParamsW.opened (need:=List.range f.params) K h) (h.header K).ready f.name) _ _ s t

def propose (K : Declared D.sig) (f : Decl) : Option Log :=
  match preview D f with
  | some a => some a
  | none => scan K f

theorem propose_preserves (K : Declared D.sig) {a} (t : scan K f = some a) :
    propose K f = some a := by
  unfold propose
  split
  · rename_i h; exact congrArg some (preview_eq K h t)
  · exact t

/-- The only checking pass when preview succeeds. -/
def inferDirect (K : Declared D.sig) (f : Decl) : Option (List Nat × Option (List Nat)) :=
  (propose K f).bind fun log =>
    let (n,q) := log.solve
    (certify K {f with share := q} n).map fun _ => (n,q)

/-- Every candidate accepted via the typed proposal remains accepted. -/
theorem preserves (K : Declared D.sig) {log : Log} (a : scan K f = some log)
    (h : (certify K {f with share := log.solve.2} log.solve.1).isSome = true) :
    inferDirect K f = some log.solve := by
  obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp h
  unfold inferDirect
  rw [propose_preserves K a]
  simp [hv]

/-- The successful header pass gives a concrete witness for the existential
in dataFromLog. Any superset of the returned need suffices for the header. -/
theorem growHeader {m : List Nat} (ok : Tidy D.sig) (a : HeadW D f n)
    (sub : n ⊆ m) (bound : m ⊆ List.range f.params)
    {q} (sh : ∀ s, q = some s → ∀ j ∈ s, j < f.params) :
    HeadW D {f with share := q} m := by
  obtain ⟨_,paid,k⟩ := headerSupports 0 ok a
  apply k (fun _ h _ => sub h) bound sh
  intro j mem
  have l := paid j mem
  cases j <;> simp [released] at l

theorem holds_some {m : List Nat} : holds m (n.map some) ↔ n ⊆ m := by
  simp [holds,Clear,released,List.subset_def]

theorem concreteLog (K : Declared D.sig) {q} (a : inferDirect K f = some (n,q)) :
    let out := {f with share := q}
    let r := n.map some
    HeadW D out (List.range f.params) ∧ holds (List.range f.params) r ∧
    holds n r ∧ Observations D out n ∧
    ∀ {m q'}, m ⊆ List.range f.params →
      (∀ s, q' = some s → ∀ j ∈ s, j < f.params) → holds m r →
      Observations D {f with share := q'} m → DataOK D {f with share := q'} m := by
  obtain ⟨log,_,z⟩ := Option.bind_eq_some_iff.mp a
  obtain ⟨v,_,eq⟩ := Option.map_eq_some_iff.mp z
  cases eq
  obtain ⟨hd,rows⟩ := v.down
  have incl : log.solve.1 ⊆ List.range f.params := fun j m => List.mem_range.mpr (hd.2.2.2.2.1 j m)
  exact ⟨growHeader K.tidy hd incl (fun _ h => h) hd.2.2.2.1,holds_some.mpr incl,
    holds_some.mpr (fun _ h => h),rows,fun sub b h r =>
      restoreData K.tidy (growHeader K.tidy hd (holds_some.mp h) sub b) r⟩

theorem sound (K : Declared D.sig) {q} (a : inferDirect K f = some (n,q)) :
    DataOK D {f with share := q} n := by
  obtain ⟨hd,full,paid,rows,finish⟩ := concreteLog K a
  exact finish (holds_some.mp full) hd.2.2.2.1 paid rows

#print axioms preserves
#print axioms concreteLog

#print axioms sound

namespace Examples
def empty : Fams := {sig := {}}
theorem K : Declared empty.sig := Tabled.nil.table.1
abbrev many : Mode := .pass .reuse
def param : Field := .stored ⟨.index,.univ 0⟩
def box (m : Mode) : Decl := ⟨"Box",1,none,⟨[.univ 0],[⟨[param,.stored ⟨m,.var 0⟩],[.var 1]⟩]⟩⟩
def seq (m : Mode) : Decl := ⟨"Seq",1,none,⟨[.univ 0],[⟨[param],[.var 0]⟩,
  ⟨[param,.stored ⟨lin,.var 0⟩,.child m [.var 1]],[.var 2]⟩]⟩⟩
def idx : Decl := ⟨"Index",1,none,⟨[.univ 0,.pi .many many (.var 0) (.var 1)],[]⟩⟩
def onceField (m : Mode) : Decl := ⟨"Once",1,none,⟨[.univ 0],
  [⟨[param,.stored ⟨m,.pi .once lin (.var 0) (.var 1)⟩],[.var 1]⟩]⟩⟩
def bad : Decl := ⟨"Bad",1,none,⟨[],[]⟩⟩

#guard inferDirect K (box lin) == some ([],some [0])
#guard inferDirect K (box many) == some ([0],some [])
#guard inferDirect K (seq lin) == some ([],some [0])
#guard inferDirect K (seq many) == some ([0],some [])
#guard inferDirect K (seq (.pass .ghostReuse)) == some ([0],some [])
#guard inferDirect K idx == some ([0],some [])
#guard inferDirect K (onceField lin) == some ([],none)
#guard inferDirect K (onceField many) == none
#guard inferDirect K bad == none

def indirect : Decl := ⟨"Indirect",2,none,⟨[.univ 0,
  .pi .many .copied (.univ 0) (.univ 0),.app (.var 0) (.var 1)],[]⟩⟩
#guard inferDirect K indirect == some ([0],some [])
def beta : Decl := ⟨"Beta",1,none,⟨[.univ 0],[⟨[param,.stored ⟨lin,
  .app (.lam .many .index (.univ 0) (.var 0)) (.var 0)⟩],[.var 1]⟩]⟩⟩
#guard inferDirect K beta == some ([],some [0])
#guard (preview empty beta).isSome

def reduced : Decl := ⟨"Reduced",1,none,⟨[.univ 0],[⟨[param,.stored ⟨lin,
  .split (.pack (.sigma .index .index (.univ 0) (.univ 0)) (.var 0) (.var 0)) (.univ 0)
    (.var 1)⟩],[.var 1]⟩]⟩⟩
#guard (preview empty reduced).isSome
#guard inferDirect K reduced == some ([],some [0])
#guard [box lin,box many,seq lin,seq many,idx,indirect,onceField lin].all
  (fun f => (preview empty f).isSome)

/-- A redex under a binder is not a head reduction. -/
def nested : Decl := ⟨"Nested",1,none,⟨[.univ 0],[⟨[param,.stored ⟨lin,
  .pi .many lin (.split (.pack (.sigma .index .index (.univ 0) (.univ 0))
    (.var 0) (.var 0)) (.univ 0) (.var 1)) (.var 1)⟩],[.var 1]⟩]⟩⟩
#guard (preview empty nested).isNone
#guard inferDirect K nested == some ([],some [])
end Examples
end Yuta.Admission.Requirements
