import research.Computation
import Yuta.Surface.Approval

/-! Acceptance and preservation of a closed observation. The checked world is
used directly. Neither the proof-only rewriting of laws nor a second build
occurs here. -/
namespace Yuta.Computation.C3
open Surface Reread Yuta.Metatheory
open Yuta.Term hiding Val
open Yuta.Admission.Moves (Even Ev)
open Yuta.Admission.Many (eraseJoin)
open Meaning (Val evalAt)

/-- Exact operational meaning of the public acceptance API. -/
theorem accepts_iff {a b} : Surface.accept a = .ok b ↔ Approved build a b := by
  rw [← certify_iff]
  unfold Surface.accept
  cases h : Surface.certify build a with
  | error => simp [Except.map]
  | ok r => simp [Except.map]

/-- Ordinary acceptance already guarantees that the original full text
exists. It does not specify the proof-erased sources used by Program. -/
theorem written {a b} (ok : Surface.accept a = .ok b) :
    ∃ full, b.core.written a = .ok full := by
  have h := (accepts_iff.mp ok).2.2
  cases e : b.core.written a with
  | ok f => exact ⟨f,rfl⟩
  | error msg =>
    unfold Reread.everything Reread.everythingWith at h
    rw [e] at h
    obtain ⟨_,_,h⟩ := Reread.passed h
    cases h

/-- If a proof-only transformation hides the body of a called declaration,
increasing the source evaluation bound cannot recover the missing answer. -/
theorem missing {a : List Surface.Spec} {m x : String} (h : Meaning.body a m x = none)
    (lo : isUpper x = false) (ne : x ≠ "refl") (p : Pos) (v : Val) :
    ¬ Meaning.Runs a m [] (.name p x []) v := by
  rintro ⟨n,r⟩
  cases n <;> simp [evalAt,local_,h,lo,ne] at r

/-- Read tags in the same linked world as Translation.ctorAt. -/
def family (w : World) (i : Inst) :=
  ((w.env.kernel.needs.get? i.family).map (·.name)).getD i.family

def tags (w : World) : Marks where
  ctor k j c := ∃ i ∈ w.insts, family w i = k ∧ (c,j) ∈ i.ctors
  eq k := ∃ p ∈ w.env.families, isEq p.1 = true ∧
    ((w.env.kernel.needs.get? p.1).map (·.name)).getD p.1 = k

abbrev D (w : World) := w.env.kernel
abbrev Reads (w : World) (v : Val) (t A : Expr) :=
  ∀ F, Rel (D w).fams.sig (tags w) F v t A
abbrev Fields (w : World) (vs : List Val) (seen : List Expr) (bs : Ctx) (ys : List Expr) :=
  ∀ F, Rels (D w).fams.sig (tags w) F vs seen bs ys

/- No step index is guessed. A finite data value works for every
interpretation of function leaves. A closure is not a data leaf. -/
mutual
def readData (w : World) (v : Val) (t A : Expr) : Option (Shown (Reads w v t A)) := do
  let .ok B := compute A | none
  let ⟨eq⟩ ← even? A B
  match hv : v, ht : t, hb : B with
  | .con c vs, .intro k j ys, .fam l ix =>
    let ⟨e⟩ ← same? l k
    let ⟨tag⟩ ← sure (∃ i ∈ w.insts, family w i = k ∧ (c,j) ∈ i.ctors)
    match f : (D w).fams.sig.find k with
    | none => none
    | some g =>
      match row : g.shape.rows[j]? with
      | none => none
      | some r => do
        let ⟨children⟩ ← readFields w vs (ix.take g.params).reverse
          ((r.fields.drop g.params).map (Field.binding k)) (ys.drop g.params)
        some ⟨by rw [hv, ht]; rw [hb,e] at eq; exact fun F => .con eq (.refl _) tag f row (children F)⟩
  | .pair a b, .pack _ x y, .sigma _ _ X Y =>
    let ⟨l⟩ ← readData w a x X
    let ⟨r⟩ ← readData w b y (Yuta.Term.subst [x] Y)
    some ⟨by rw [hv, ht]; rw [hb] at eq; exact fun F => .pair eq (.refl _) (l F) (r F)⟩
  | .proof, _, .fam k _ =>
    let ⟨mark⟩ ← sure (∃ p ∈ w.env.families, isEq p.1 = true ∧
      ((w.env.kernel.needs.get? p.1).map (·.name)).getD p.1 = k)
    some ⟨by rw [hv]; rw [hb] at eq; exact fun _ => .proof (.eq eq mark)⟩
  | _,_,_ => none
termination_by sizeOf v
def readFields (w : World) (vs : List Val) (seen : List Expr) (bs : Ctx) (ys : List Expr) :
    Option (Shown (Fields w vs seen bs ys)) := do
  match hv : vs, hb : bs, hy : ys with
  | [],[],[] => some ⟨by rw [hv,hb,hy]; exact fun _ => .nil⟩
  | v::rest,b::tail,y::more =>
    let ⟨a⟩ ← readData w v y (Yuta.Term.subst seen b.ty)
    let ⟨r⟩ ← readFields w rest (y::seen) tail more
    some ⟨by rw [hv,hb,hy]; exact fun F => .cons (a F) (r F)⟩
  | _,_,_ => none
termination_by sizeOf vs
end

/-- A named closed call. Inputs are names of values in the same module.
Checking uses the linked tables, including their exact declaration keys. -/
structure Call where
  home : String
  name : String
  args : List String := []

def Call.syn (q : Call) : Syn :=
  .call {} (.name {} q.name []) (q.args.map fun x => .name {} x [])

def lookup (w : World) (m x : String) (arity : Nat) : Option FnInfo := do
  let key := m ++ "." ++ x
  let e ← w.fns.lookup key
  let .done f := e.state | none
  guard (!f.law && f.key == key && f.names.length == arity && e.tps.isEmpty)
  return f

def Call.term (q : Call) : Expr :=
  q.args.foldl (fun t x => .app t (.global (q.home ++ "." ++ x))) (.global (q.home ++ "." ++ q.name))

def Call.type? (q : Call) (w : World) : Option Expr := do
  let f ← lookup w q.home q.name q.args.length
  q.args.foldlM (fun A x => do
    let g ← lookup w q.home x 0
    let .pi _ _ _ B ← (compute A).toOption | none
    return Yuta.Term.subst [.global g.key] B) f.ty

/-- All intermediate evidence is in Prop. The source is exactly what
World.written produced on the accepted world, including original law bodies. -/
def Preserved (input : List Surface.Spec) (q : Call) (r : Expr) : Prop :=
  ∃ b full A v, Surface.accept input = .ok b ∧ Approved build input b ∧
    b.core.written input = .ok full ∧ q.type? b.core = some A ∧
    (D b.core).accepts q.term A = true ∧
    Meaning.Runs full q.home [] q.syn v ∧
    (∀ u, Meaning.Runs full q.home [] q.syn u → u = v) ∧
    Executes (D b.core) q.term r ∧
    (∀ K, At (D b.core).fams.sig (tags b.core) full K v r (placed (D b.core) A)) ∧
    Machine.Runs (fun n => (D b.core).loadAt n q.term)
      (Realizes (D b.core) (tags b.core) full (placed (D b.core) A) v (placed (D b.core) q.term))

/-- Once a closed query is checked, the remaining semantic obligation is
exactly the existence of an independent source value related to the placed
term. No whole-program structural plan is necessary for this equivalence. -/
theorem boundary {a b full A} {q : Call} (h : Surface.accept a = .ok b)
    (w : b.core.written a = .ok full) (ty : q.type? b.core = some A)
    (closed : Yuta.Admission.Whole (D b.core).module.items)
    (ok : (D b.core).accepts q.term A = true) :
    (∃ r, Preserved a q r) ↔
      ∃ v, Meaning.Runs full q.home [] q.syn v ∧
        ∀ K, At (D b.core).fams.sig (tags b.core) full K v
          (placed (D b.core) q.term) (placed (D b.core) A) := by
  constructor
  · rintro ⟨r,c,g,B,v,e,_,u,l,_,done,_,exec,rel,_⟩
    cases Except.ok.inj (e.symm.trans h)
    cases Except.ok.inj (u.symm.trans w)
    cases Option.some.inj (l.symm.trans ty)
    exact ⟨v,done,fun K => (rel K).conv (Even.of (eraseJoin exec.normal.1.join)) (.refl _)⟩
  · rintro ⟨v,done,rel⟩
    have exec := executes closed ok
    exact ⟨_,b,full,A,v,h,accepts_iff.mp h,w,ty,ok,done,fun _ u => Meaning.Runs.unique u done,
      exec,fun K => (rel K).conv (Even.of (eraseJoin exec.normal.1.join.symm)) (.refl _),
      realize_load closed ok rel⟩

/-- Search depth belongs only to the independent source interpreter.
No bound, plan or separate program certificate occurs in Preserved. -/
def check (input : List Surface.Spec) (q : Call) (depth : Nat) :
    Err {r // Preserved input q r} := do
  match h : Surface.accept input with
  | .error e => throw e
  | .ok b =>
    match written : b.core.written input with
    | .error e => throw e
    | .ok full =>
      let d := D b.core
      match ty : q.type? b.core with
      | none => throw "unresolved call"
      | some A =>
        let some ⟨whole⟩ := sure (d.module.items.all (·.body.isSome) = true) | throw "open module"
        let some ⟨ok⟩ := sure (d.accepts q.term A = true) | throw "kernel did not accept call"
        match ev : evalAt full depth q.home [] q.syn with
        | none => throw "source result unavailable"
        | some v =>
          let r := result ok
          let some ⟨read⟩ := readData b.core v r.val (placed d A) | throw "no data witness"
          return ⟨r.val,by
            have done : Meaning.Runs full q.home [] q.syn v := ⟨depth,ev⟩
            have closed : Yuta.Admission.Whole d.module.items := List.all_eq_true.mp whole
            have rel : ∀ K, At d.fams.sig (tags b.core) full K v r.val (placed d A) :=
              fun K => by rw [At.eq]; exact read _
            refine ⟨b,full,A,v,h,accepts_iff.mp h,written,ty,ok,done,
              fun _ u => Meaning.Runs.unique u done,executes closed ok,rel,?_⟩
            exact realize_load closed ok fun K =>
              (rel K).conv (Even.of (eraseJoin r.property.1.join)) (.refl _)⟩

theorem unique {a q r s} (hr : Preserved a q r) (hs : Preserved a q s) : r = s := by
  obtain ⟨b,_,_,_,h,_,_,_,_,_,_,e,_⟩ := hr
  obtain ⟨c,_,_,_,k,_,_,_,_,_,_,f,_⟩ := hs
  cases Except.ok.inj (h.symm.trans k)
  exact Yuta.Decision.Total.normalUnique e.normal f.normal

/-! A higher-order obstruction to demanding Total on all Suits inputs. -/
open Meaning (applyAt)
open Yuta.Admission.Moves (Shut El)

def stuck : Val := .fn "M" [] ["u"] (.hole {} "absent")

theorem never (a n v) : applyAt a n stuck [v] = none := by
  cases n with
  | zero => rfl
  | succ n => cases n <;> simp [stuck,applyAt,evalAt]

theorem vacuous {s M a t k m X B} (K) : At s M a K stuck t (.pi k m X B) := by
  rw [At.eq]
  apply Rel.fn (.refl _)
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ h
  change applyAt _ _ stuck [_] = some _ at h
  rw [never] at h
  contradiction

def force (p q r : Pos) : Val :=
  .fn "M" [] ["f"] (.call p (.name q "f" []) [.name r "Z" []])

theorem blocked (a n p q r) : applyAt a n (force p q r) [stuck] = none := by
  match n with
  | 0 | 1 | 2 => rfl
  | n+3 =>
    have up : isUpper "Z" = true := by decide
    simp [force,applyAt,evalAt,local_,up,List.lookup,never]

theorem notTotal {s M a θ f k m X B j l C p q r t}
    (run : Meaning.Runs a "M" [] (.name {} "force" []) (force p q r))
    (ty : Ev (Reread.SigMap.act θ (FnInfo.ty f)) (.pi j l (.pi k m X B) C))
    (sh : Shut t) (el : El (Yuta.Typing.Sig.fams s) t (.pi k m X B)) :
    ¬ Total s M a θ "M" "force" f 1 := by
  intro total
  obtain ⟨n,h,o,ev,ap,_⟩ := total (.cons ty sh el vacuous .nil) rfl {}
  have e : h = force p q r := Meaning.Runs.unique ⟨n,ev⟩ run
  rw [e,blocked] at ap
  contradiction

/-- Check that the obstruction occurs for the actual signature and the
actual function selected by meant?, even in a certified program. -/
def obstruction (d : Kernel) (a : List Surface.Spec) (ps : List Piece)
    (_ : Certified d.fams.sig a ps) : Option (Shown
      (∃ p : Piece, ∃ f : FnInfo, (∃ v, Joined ps p.map (startOf p.world) "M" v ∧ Names v "force" f) ∧
        ¬ Total d.fams.sig (marksOf ps) a p.map "M" "force" f 1)) := do
  let ⟨(p,f),nm⟩ ← meant? ps "M" "force"
  let ⟨(_,g),_⟩ ← meant? ps "M" "identity"
  let ⟨whole⟩ ← sure (d.module.items.all (·.body.isSome) = true)
  let ⟨ok⟩ ← sure (d.accepts (.global g.key) g.ty = true)
  let t := placed d (.global g.key)
  let ⟨cl⟩ ← same? (Yuta.Metatheory.run Yuta.Admission.Moves.closing t) t
  match eq : p.map.act f.ty with
  | .pi j l (.pi k m X B) C =>
    let ⟨ty⟩ ← even? (placed d g.ty) (.pi k m X B)
    match ev : evalAt a 1 "M" [] (.name {} "force" []) with
    | some (.fn "M" [] ["f"] (.call x (.name y "f" []) [.name z "Z" []])) =>
      some ⟨by
        have closed : Yuta.Admission.Whole d.module.items := List.all_eq_true.mp whole
        obtain ⟨_,judgement⟩ := accepted ok
        have jt := judgement.typed
        rw [Yuta.Admission.wholeCtx closed] at jt
        have typed : Yuta.Typing.Types d.fams.sig [] t (placed d g.ty) := by
          unfold t placed
          rw [d.module.eq]
          exact jt
        have el := (El.of d.log.tabled.table.1 d.log.tabled.table.2.closed typed).conv ty
        have sh : Shut t := by have h := Yuta.Admission.Moves.shutClose t; rw [cl] at h; exact h
        exact ⟨p,f,nm,notTotal (j := j) (l := l) (C := C) (p := x) (q := y) (r := z) ⟨1,ev⟩ (by rw [eq]; exact .refl _) sh el⟩⟩
    | _ => none
  | _ => none

/-- The mixed-law example, after sources erased the law. -/
theorem erased {a : List Surface.Spec} {d : FnDecl} {p u pat ty q r xs b}
    (hb : Meaning.body a "M" "took" = some ("M",d)) (args : d.params = [])
    (body : d.body = some (.bind p u pat ty (.call q (.name r "some" []) xs) b))
    (gone : Meaning.body a "M" "some" = none) (pos v) :
    ¬ Meaning.Runs a "M" [] (.name pos "took" []) v := by
  have no (n) : evalAt a n "M" [] (.name r "some" []) = none := by
    cases e : evalAt a n "M" [] (.name r "some" []) with
    | none => rfl
    | some w => exact (missing gone (by decide) (by decide) r w ⟨n,e⟩).elim
  have up : isUpper "took" = false := by decide
  have down : isUpper "some" = false := by decide
  rintro ⟨n,res⟩
  match n with
  | 0 | 1 | 2 => simp [evalAt,local_,up,hb,args,body] at res
  | n+3 =>
    simp [evalAt,local_,up,hb,args,body,down,no] at res

def erased? (a : List Surface.Spec) : Option (Shown
    (∀ pos v, ¬ Meaning.Runs a "M" [] (.name pos "took" []) v)) := do
  match hb : Meaning.body a "M" "took" with
  | some ("M",d) =>
    let ⟨args⟩ ← sure (d.params.isEmpty = true)
    match body : d.body, gone : Meaning.body a "M" "some" with
    | some (.bind _ _ _ _ (.call _ (.name _ "some" []) _) _), none =>
      some ⟨erased hb (List.isEmpty_iff.mp args) body gone⟩
    | _,_ => none
  | _ => none

/-- Agreement with the very observation used in Surface.run, whenever it
succeeds. No re-execution at the source interpreter's search depth. -/
theorem observed {a q r b out} (h : Preserved a q r) (ok : Surface.accept a = .ok b)
    (_run : b.core.env.kernel.observe q.term = .ok out) : out.val = r := by
  obtain ⟨c,_,_,_,e,_,_,_,_,_,_,exec,_⟩ := h
  cases Except.ok.inj (e.symm.trans ok)
  exact exec.agrees limit _ out.property.1

end Yuta.Computation.C3
