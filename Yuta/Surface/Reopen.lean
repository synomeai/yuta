import Yuta.Surface.Projection

namespace Yuta.Admission
open Yuta.Term Yuta.Metatheory
variable {D : Fams} {xs : List Item} {i : Item}

private theorem previous (b : Built D (i :: xs)) : Built D xs := by cases b; assumption
private theorem lastOK (b : Built D (i :: xs)) : ItemOK D (scope xs) i := by cases b; assumption

private def extendKnown (ok : Yuta.Typing.Ready D.sig) (k : Known D (scope xs))
    (a : ItemOK D (scope xs) i) : Known D (scope (i :: xs)) :=
  let g := k.add ok i a
  cast (congrArg (Known D) g.eq) g.known

/-- Materialize the old environment using existing proofs, without checking bodies. -/
private def restoreKnown (ok : Yuta.Typing.Ready D.sig) :
    (ys : List Item) → Built D ys → Known D (scope ys)
  | [],_ => .empty
  | _::ys,b => extendKnown ok (restoreKnown ok ys (previous b)) (lastOK b)

/-- The first rejected declaration with its successfully replayed prefix. -/
structure Stopped (D : Fams) (base late : List Item) where
  after : List Item
  item : Item
  before : List Item
  cut : late = after ++ item :: before
  built : Built D (before ++ base)
  known : Known D (scope (before ++ base))
  failed : ¬ ItemOK D (scope (before ++ base)) item

inductive Replay (D : Fams) (base late : List Item) where
  | yes : Built D (late ++ base) → Known D (scope (late ++ base)) → Replay D base late
  | no : (¬ Built D (late ++ base)) → Stopped D base late → Replay D base late

private def replay (ok : Yuta.Typing.Ready D.sig) (b : Built D xs) (k : Known D (scope xs)) :
    (late : List Item) → Replay D xs late
  | [] => .yes b k
  | j::js => match replay ok b k js with
    | .no bad f => .no (fun h => bad (previous h))
        ⟨j::f.after,f.item,f.before,congrArg (j :: ·) f.cut,f.built,f.known,f.failed⟩
    | .yes prev env => match itemR ok env j with
      | .isFalse bad => .no (fun h => bad (lastOK h)) ⟨[],j,js,rfl,prev,env,bad⟩
      | .isTrue a => .yes (.cons prev a) (extendKnown ok env a)

private theorem dropLate (late : List Item) (b : Built D (late ++ xs)) : Built D xs := by
  induction late with
  | nil => exact b
  | cons _ _ ih => exact ih (previous b)

variable {m : YutaUsage.Grant} {A v t a : Expr} {late : List Item}

def Reopens (D : Fams) (ys : List Item) (t a : Expr) :=
  Built D ys ∧ CheckedTerm D (scope ys) t a

def replayAt (T : Table D) (late xs : List Item) (m : YutaUsage.Grant) (A v : Expr)
    (b : Built D (late ++ ⟨m,A,some v⟩ :: xs)) :
    Replay D (⟨m,A,none⟩ :: xs) late :=
  let base := dropLate late b
  let old := lastOK base
  let hole : ItemOK D (scope xs) ⟨m,A,none⟩ :=
    ⟨old.type,old.shown,fun _ e => by cases e⟩
  let k := restoreKnown T.ready xs (previous base)
  replay T.ready (.cons (previous base) hole) (extendKnown T.ready k hole) late

/-- Exact decision for a specified cut. The original declaration's type
and all earlier derivations survive. Later definitions keep their syntax. -/
def reopenAt (T : Table D) (late xs : List Item) (m : YutaUsage.Grant) (A v t a : Expr)
    (b : Built D (late ++ ⟨m,A,some v⟩ :: xs)) :
    Decidable (Reopens D (late ++ ⟨m,A,none⟩ :: xs) t a) :=
  match replayAt T late xs m A v b with
  | .no bad _ => .isFalse fun h => bad h.1
  | .yes built env => match termR T.ready env t a with
    | .isFalse bad => .isFalse fun h => bad h.2
    | .isTrue j => .isTrue ⟨built,j⟩

theorem Reopens.replace (T : Table D)
    (h : Reopens D (late ++ ⟨m,A,none⟩ :: xs) t a)
    (ok : ItemOK D (scope xs) ⟨m,A,some v⟩) :
    Reopens D (late ++ ⟨m,A,some v⟩ :: xs) t a ∧
    Follows D (scope (late ++ ⟨m,A,none⟩ :: xs)) (scope (late ++ ⟨m,A,some v⟩ :: xs)) :=
  let r := h.1.fill T ok
  ⟨⟨r.1,r.2.checked T.ready h.2⟩,r.2⟩

theorem Reopens.restore (T : Table D)
    (b : Built D (late ++ ⟨m,A,some v⟩ :: xs))
    (h : Reopens D (late ++ ⟨m,A,none⟩ :: xs) t a) :
    Reopens D (late ++ ⟨m,A,some v⟩ :: xs) t a ∧
    Follows D (scope (late ++ ⟨m,A,none⟩ :: xs)) (scope (late ++ ⟨m,A,some v⟩ :: xs)) :=
  h.replace T (lastOK (dropLate late b))

theorem Follows.realizes {S U : Scope} (f : Follows D S U) (t a : Expr) :
    ∃ s, Moved D s S.ctx U.ctx ∧ run s (S.at_ t) = U.at_ t ∧ run s (S.at_ a) = U.at_ a := by
  cases f with
  | mk r => exact ⟨_,r,(atMap ..).symm,(atMap ..).symm⟩

end Yuta.Admission

namespace Surface.Kernel
open Yuta.Admission Yuta.Term Yuta.Metatheory

/-- A cut in the original entry list, newest first. -/
structure Opened (d : Kernel) (name : String) (t a : Expr) where
  late : List Item
  early : List Item
  mode : YutaUsage.Grant
  ty : Expr
  value : Expr
  named : d.look name 0 = .var late.length
  original : d.module.items = late ++ ⟨mode,ty,some value⟩ :: early
  proof : Reopens d.fams (late ++ ⟨mode,ty,none⟩ :: early) (d.entry t) (d.entry a)

/-- Shared name lookup for reopening and obligation extraction. -/
def withDefinition {α : Type} (d : Kernel) (name : String)
    (keep : ∀ (late base : List Item) (m : YutaUsage.Grant) (A v : Expr),
      d.look name 0 = .var late.length →
      d.module.items = late ++ ⟨m,A,some v⟩ :: base → Option α) : Option α :=
  match e : d.look name 0 with
  | .var n =>
    let ys := d.module.items
    match cut : ys.drop n with
    | ⟨m,A,some v⟩ :: xs =>
      have eq : d.module.items = ys.take n ++ ⟨m,A,some v⟩ :: xs := by
        rw [← cut,List.take_append_drop]
      have len : (ys.take n).length = n := by
        apply List.length_take_of_le
        have h := congrArg List.length cut
        simp at h
        omega
      keep (ys.take n) xs m A v (by rw [len]; exact e) eq
    | _ => none
  | _ => none

/-- Resolve one kernel entry by name. A missing name, an already open entry,
an ill-scoped query or a failed replay yields none. The signature stays fixed. -/
def reopen? (d : Kernel) (name : String) (t a : Expr) : Option (Opened d name t a) := do
  guard (fixedAt 0 t && fixedAt 0 a)
  d.withDefinition name fun late xs m A v named eq =>
    match reopenAt d.log.tabled.table.2 late xs m A v (d.entry t) (d.entry a)
        (eq ▸ d.module.built) with
    | .isFalse _ => none
    | .isTrue j => some ⟨_,_,_,_,_,named,eq,j⟩

variable {d : Kernel} {name : String} {t a : Expr}

def Opened.project (o : Opened d name t a) : Projection :=
  let (ids,g,x,A) := o.proof.2.projectCtx
  ⟨footprint (d.entry t) ||| footprint (d.entry a),ids,g,x,A⟩

def Opened.env (o : Opened d name t a) :=
  Yuta.Admission.scope (o.late ++ ⟨o.mode,o.ty,none⟩ :: o.early)

theorem Opened.instantiate (o : Opened d name t a) (s : Sub) :
    o.project.instantiate s = (run s (o.env.at_ (d.entry t)),run s (o.env.at_ (d.entry a))) := by
  obtain ⟨⟨_,ty⟩,_,_,body⟩ := o.proof.2
  let mask := o.env.roots (d.entry t) (d.entry a)
  exact Prod.ext (body.typed.factor (m := mask) s (fun i bit => by
    simp [mask,env,Scope.roots,Nat.testBit_or,bit]))
    (ty.factor (m := mask) s (fun i bit => by simp [mask,env,Scope.roots,Nat.testBit_or,bit]))

theorem Opened.typed (o : Opened d name t a) :
    Yuta.Typing.Formed d.fams.sig o.project.context ∧
    Yuta.Typing.Types d.fams.sig o.project.context o.project.term o.project.annotation ∧
    Yuta.Typing.TypeOf d.fams.sig o.project.context o.project.annotation :=
  let ok := d.log.tabled.table.2.ready
  o.proof.2.strengthen ok (restoreKnown ok _ o.proof.1)

/-- Replace the body in its original scope. No client is rechecked here. -/
theorem Opened.replace (o : Opened d name t a) {v : Expr}
    (ok : ItemOK d.fams (Yuta.Admission.scope o.early) ⟨o.mode,o.ty,some v⟩) :
    let ys := o.late ++ ⟨o.mode,o.ty,some v⟩ :: o.early
    Reopens d.fams ys (d.entry t) (d.entry a) ∧
    ∃ s, Moved d.fams s o.env.ctx (Yuta.Admission.scope ys).ctx ∧
      o.project.instantiate s = ((Yuta.Admission.scope ys).at_ (d.entry t),
        (Yuta.Admission.scope ys).at_ (d.entry a)) := by
  obtain ⟨built,f⟩ := o.proof.replace d.log.tabled.table.2 ok
  obtain ⟨s,μ,x,y⟩ := f.realizes (d.entry t) (d.entry a)
  exact ⟨built,s,μ,by rw [o.instantiate]; exact Prod.ext x y⟩

theorem Opened.roundtrip (o : Opened d name t a) :
    ∃ s, Moved d.fams s o.env.ctx d.module.scope.ctx ∧
      o.project.instantiate s = (d.module.scope.at_ (d.entry t),d.module.scope.at_ (d.entry a)) := by
  have f : Follows d.fams o.env d.module.scope := by
    rw [d.module.eq,o.original]
    exact (o.proof.restore d.log.tabled.table.2 (o.original ▸ d.module.built)).2
  obtain ⟨s,μ,x,y⟩ := f.realizes (d.entry t) (d.entry a)
  exact ⟨s,μ,by rw [o.instantiate,x,y]⟩

end Surface.Kernel
