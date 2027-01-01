import research.C3.Original
namespace Yuta.Computation.Original
open Surface Reread Yuta.Metatheory
open Yuta.Term hiding Val cost
open Yuta.Admission.Moves (Ev)
open Meaning (Val evalAt applyAt)

variable {w : World} {full : List Surface.Spec} {m x : String} {d : Kernel}

structure Root where
  home : String
  name : String
  lookup : String
  target : String
  deriving BEq

def signature (w : World) (r : Root) : Option Expr := do
  let e ← w.fns.lookup r.lookup
  let .done f := e.state | none
  guard (f.key == r.target)
  return placed w.env.kernel f.ty

/-- Include all source declarations with a body and no type parameters.
Also check every actual instance, including aliases of filled Specs. -/
def declarations (full : List Surface.Spec) : List Root := full.flatMap fun m => m.items.filterMap fun
  | .fn f => if f.tparams.isEmpty && f.body.isSome then
      let k := m.name ++ "." ++ f.name
      some ⟨m.name,f.name,k,k⟩ else none
  | _ => none

def instances (w : World) : List Root := w.fns.filterMap fun (k,e) =>
  match e.state with
  | .done f =>
    let base := (k.splitOn "[").headD k
    some ⟨(base.splitOn ".").headD "",lastName base,k,f.key⟩
  | _ => none

def entries (w : World) (full : List Surface.Spec) := declarations full ++ instances w

def Resolved (w : World) (full : List Surface.Spec) (r : Root) :=
  let d := w.env.kernel
  ∃ p : Piece, ∃ f : FnInfo, ∃ v,
    Joined (pieces w full) p.map (startOf p.world) r.home v ∧ Names v r.name f ∧
    f.key = r.target ∧ signature w r = some (placed d f.ty) ∧
    (Meaning.body full r.home r.name).isSome = true ∧
    Ev (placed d (.global f.key)) (p.map.act (.global f.key)) ∧
    Ev (placed d f.ty) (p.map.act f.ty)

def resolve? (w : World) (full : List Surface.Spec) (r : Root) :
    Option (Shown (Resolved w full r)) := do
  let d := w.env.kernel
  match head : pieces w full with
  | [] => none
  | p::_ =>
    match home : p.mods.find? (·.name == r.home) with
    | none => none
    | some mod =>
      let v := viewOf p.mods p.world mod [] false
      match decl : ownerOf v r.name, found : p.world.fns.lookup r.target with
      | some (m,g),some e =>
        match st : e.state with
        | .done f =>
          let ⟨nm⟩ ← sure (if g.tparams.isEmpty then r.target = baseOf v m g
            else r.target.startsWith (baseOf v m g ++ "[") = true)
          let ⟨key⟩ ← same? f.key r.target
          let ⟨sig⟩ ← same? (signature w r) (some (placed d f.ty))
          let ⟨body⟩ ← sure ((Meaning.body full r.home r.name).isSome = true)
          let ⟨term⟩ ← even? (placed d (.global f.key)) (p.map.act (.global f.key))
          let ⟨ty⟩ ← even? (placed d f.ty) (p.map.act f.ty)
          some ⟨by
            have mem : p ∈ pieces w full := by rw [head]; exact .head _
            exact ⟨p,f,v,⟨p,mem,rfl,rfl,mod,List.mem_of_find?_eq_some home,
              eq_of_beq (List.find?_some (p := fun n : Surface.Spec => n.name == r.home) home),_,_,_,rfl⟩,
              ⟨m,g,r.target,e,decl,List.mem_of_lookup found,st,nm⟩,key,sig,body,term,ty⟩⟩
        | _ => none
      | _,_ => none

variable {r : Root}
structure Covered (w : World) (full : List Surface.Spec) : Prop where
  basis : Basis w.env.kernel.fams.sig full (pieces w full)
  closed : Yuta.Admission.Whole w.env.kernel.module.items
  resolves : ∀ key ∈ entries w full, Resolved w full key

def cover? {prepare input} (c : CheckedWorld prepare input) :
    Option (Shown (∃ full, c.world.written input = .ok full ∧ Covered c.world full)) := do
  match e : c.world.written input with
  | .error _ => none
  | .ok full =>
    let ⟨base⟩ ← basis? c.world.env.kernel (parts c.world full) full
    let ⟨cl⟩ ← sure (c.world.env.kernel.module.items.all (·.body.isSome) = true)
    let ⟨names⟩ ← every (P := fun k => Resolved c.world full k)
      (entries c.world full) fun k _ => resolve? c.world full k
    some ⟨full,e,base,List.all_eq_true.mp cl,names⟩

theorem spine {f g : Expr} (h : Ev (placed d f) g)
    (no : Yuta.Admission.IsLambda (d.entry f) = false) (xs : List Expr) :
    Ev (placed d (xs.foldl .app f)) ((xs.map (placed d)).foldl .app g) := by
  induction xs generalizing f g with
  | nil => exact h
  | cons x xs ih =>
    simp only [List.map_cons,List.foldl_cons]
    apply ih
    · change Ev (d.module.scope.at_ (.app (d.entry f) (d.entry x))) _
      rw [Yuta.Admission.atApp no]
      exact h.app (.refl _)
    · rfl

theorem globalSpine {k g} (h : Ev (placed d (.global k)) g) (xs : List Expr) :
    Ev (placed d (xs.foldl .app (.global k))) ((xs.map (placed d)).foldl .app g) := by
  apply spine h _ xs
  change Yuta.Admission.IsLambda (d.look k 0) = false
  unfold Kernel.look
  split <;> rfl

/-- A single certificate for every covered root and every number of
arguments. The result type is fixed before evaluation. -/
theorem Covered.allCalls (c : Covered w full) (key : r ∈ entries w full) :
    let d := w.env.kernel
    let marks := marksOf (pieces w full)
    let head := Expr.global r.target
    ∃ A, signature w r = some A ∧ ∀ ws (xs : List Expr), Suits d.fams.sig marks full ws (xs.map (placed d)) A →
      ∃ B, ∀ p o, source full r.home r.name p ws o →
        (∀ K, At d.fams.sig marks full K o (placed d (xs.foldl .app head)) B) ∧
        ∀ ty, Ev (placed d ty) B → d.accepts (xs.foldl .app head) ty = true →
          Machine.Runs (fun n => d.loadAt n (xs.foldl .app head))
            (Realizes d marks full (placed d ty) o (placed d (xs.foldl .app head))) := by
  intro d marks head
  obtain ⟨p,f,v,joined,names,k,sig,_,e,ty⟩ := c.resolves _ key
  refine ⟨placed d f.ty,sig,?_⟩
  intro ws xs args
  obtain ⟨B,go⟩ := uniform args
  refine ⟨B,?_⟩
  rintro pos o ⟨h,n,l,ev,ap⟩
  have first := fun K => (c.basis.right (p := pos) (ts := []) (w := h) joined names ⟨n,ev⟩ K).conv e ty
  have rel := fun K => (go first ap K).conv (globalSpine (.refl (placed d (.global f.key))) xs) (.refl _)
  rw [k] at rel
  exact ⟨rel,fun _ typeEq ok => realize_load c.closed ok fun K => (rel K).conv (.refl _) typeEq⟩

open Contracts
/-- Compatibility with a dependent chain of termination contracts. -/
inductive Client (a : List Surface.Spec) : Contracts.Spec → List Val → Contracts.Spec → Prop where
  | nil {P} : Client a P [] P
  | cons {P Q R x xs} (arg : P x) (tail : Client a (Q x) xs R) :
      Client a (Arrow a P Q) (x::xs) R

variable {a : List Surface.Spec}
theorem combine {f v x xs n m o}
    (h : applyAt a n f [x] = some v) (g : applyAt a m v xs = some o) :
    ∃ k, applyAt a k f (x::xs) = some o := by
  cases f with
  | proof =>
    rw [applyProof] at h; cases h
    rw [applyProof] at g; cases g
    exact ⟨0,applyProof⟩
  | fn home vars ps b =>
    cases n with
    | zero => cases h
    | succ n =>
      rw [applyAt.eq_def] at h
      dsimp only at h
      split at h
      · cases h
      · rename_i y e
        obtain ⟨r,u,q⟩ := Option.bind_eq_some_iff.mp h
        rw [applyNil] at q; cases q
        refine ⟨max n m+1,?_⟩
        rw [applyAt.eq_def]; dsimp only
        rw [evalUp (Nat.le_max_left _ m) u]
        exact applyUp (Nat.le_max_right ..) g
      · rename_i _ _ _ _
        rw [applyNil] at h; cases h
        refine ⟨m+1,?_⟩
        rw [applyAt.eq_def]; dsimp only
        split
        · rename_i bad; cases bad
        · rename_i bad; cases bad; contradiction
        · rename_i same; cases same; exact g
  | con | pair => cases n <;> cases h

theorem Client.progress {P ws R} (c : Client a P ws R) {v} (h : P v) :
    ∃ o, Meaning.Comp.gives (applyAt a · v ws) o ∧ R o := by
  induction c generalizing v with
  | nil => exact ⟨v,⟨0,applyNil⟩,h⟩
  | cons arg _ ih =>
    obtain ⟨y,⟨n,e⟩,post⟩ := h _ arg
    obtain ⟨o,⟨l,q⟩,ok⟩ := ih post
    exact ⟨o,combine e q,ok⟩

/-- Obtain a result for every call satisfying a source contract, not just
for executions for which a source result is supplied afterwards. -/
theorem Covered.totalCalls (c : Covered w full) (key : r ∈ entries w full)
    {P : Contracts.Spec} {p : Pos} {v : Val}
    (start : Meaning.Runs full r.home [] (.name p r.name []) v) (live : P v) :
    let d := w.env.kernel
    let marks := marksOf (pieces w full)
    let head := Expr.global r.target
    ∀ A, signature w r = some A → ∀ ws (xs : List Expr) R, Client full P ws R →
      Suits d.fams.sig marks full ws (xs.map (placed d)) A →
      ∃ B o, source full r.home r.name p ws o ∧ R o ∧
        (∀ K, At d.fams.sig marks full K o (placed d (xs.foldl .app head)) B) ∧
        ∀ ty, Ev (placed d ty) B → d.accepts (xs.foldl .app head) ty = true →
          Machine.Runs (fun n => d.loadAt n (xs.foldl .app head))
            (Realizes d marks full (placed d ty) o (placed d (xs.foldl .app head))) := by
  intro d marks head A sig ws xs R client suits
  obtain ⟨_,e,calls⟩ := c.allCalls key
  cases Option.some.inj (sig.symm.trans e)
  obtain ⟨B,f⟩ := calls ws xs suits
  obtain ⟨o,⟨k,ap⟩,post⟩ := client.progress live
  obtain ⟨n,ev⟩ := start
  have run : source full r.home r.name p ws o := ⟨v,n,k,ev,ap⟩
  exact ⟨B,o,run,post,f p o run⟩
end Yuta.Computation.Original
