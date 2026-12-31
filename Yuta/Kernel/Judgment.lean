import Yuta.Kernel.Induction
import Yuta.Kernel.NormalForm
import Yuta.Kernel.Environment
import Yuta.Kernel.SubstitutionAction
namespace Yuta.Typing.Ordered
open Yuta.Term Yuta.Metatheory Expr

abbrev Entries := List (String × Bool × Family)
/-- The transparency bit and copying policy do not enter either family reading. -/
def decl (k : String) (f : Family) : Decl := ⟨k,0,none,f⟩
def table (fs : Entries) : Table := fs.map fun x => decl x.1 x.2.2

variable {fs : Entries} {k : String} {f : Family}

theorem find (fs : Entries) (k : String) :
    (table fs).find k = (fs.lookup k).map fun p => decl k p.2 := by
  induction fs with
  | nil => rfl
  | cons a fs ih =>
    obtain ⟨l,c,g⟩ := a
    by_cases h : k = l
    · subst l; simp [table,Table.find,decl]
    · simpa [table,Table.find,decl,List.lookup_cons,show (k == l) = false by simpa using h,Ne.symm h] using ih

def signature (fs : Entries) : Sig := {fams := table fs}

theorem family_iff {d : Env} : Yuta.Term.family d k = .ok f ↔
    ∃ b, d.families.lookup k = some (b,f) := by
  cases h : d.families.lookup k with
  | none => simp [Yuta.Term.family,h,throw,throwThe]
  | some p =>
    obtain ⟨b,g⟩ := p
    simp [Yuta.Term.family,h,Pure.pure,Except.pure,-Bool.exists_bool]

variable {d : Env} {g : Ctx} {t a : Expr}

def asConst (e : Entry) : Const := ⟨e.name,e.binding,none⟩

/-- Families have zero parameters. Globals are represented by holes. -/
def asSig (d : Env) : Sig := {signature d.families with holes := d.globals.map asConst}

theorem found {d : Env} (a : Yuta.Term.family d k = .ok f) :
    (asSig d).find k = some (decl k f) := by
  obtain ⟨b,h⟩ := family_iff.mp a
  change (table _).find _ = _
  rw [find,h]; rfl

theorem listedEntry {e i key} (h : (e,i) ∈ d.globals.zipIdx) (n : e.name = key) :
    Listed (asSig d) key (asConst e) :=
  ⟨List.mem_map.mpr ⟨e,List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp h),rfl⟩,n⟩

theorem sourceEntry {key c} (h : Listed (asSig d) key c) :
    ∃ e i, (e,i) ∈ d.globals.zipIdx ∧ e.name = key ∧ c = asConst e := by
  obtain ⟨e,mem,rfl⟩ := List.mem_map.mp h.1
  obtain ⟨i,z⟩ := List.mem_iff_getElem?.mp mem
  exact ⟨e,i,List.mem_zipIdx_iff_getElem?.mpr z,h.2,rfl⟩

theorem sourceFamily {key f} (h : (asSig d).find key = some f) :
    ∃ u, Yuta.Term.family d key = .ok u ∧ f = decl key u := by
  change (table _).find _ = _ at h
  rw [find] at h
  obtain ⟨⟨b,u⟩,e,rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨u,family_iff.mpr ⟨b,e⟩,rfl⟩

theorem motiveZero (key : String) (f : Family) (ix : List Expr) (l : Nat) :
    (decl key f).motive key (ix.take (decl key f).params) l =
    Yuta.Term.motiveTy key f l := by simp [Decl.motive,decl,given,motiveTy,Yuta.Term.motiveTy]

/-- The layout checked by the source is forced by the branch construction. -/
private theorem layoutGrow {key m s fs bits out} (h : grow key m s fs bits = .ok out)
    (pre : List Bool) (eq : layout pre = (s.ctx.length,s.originals)) :
    layout (bits.reverse ++ pre) = (out.ctx.length,out.originals) := by
  induction fs generalizing s bits pre with
  | nil => cases bits <;> simp [grow,throw] at h; cases h; exact eq
  | cons f fs ih =>
    cases bits with
    | nil => simp [grow,throw] at h
    | cons b bits =>
      rw [List.reverse_cons,List.append_assoc,List.singleton_append]
      cases b with
      | false =>
        rw [grow] at h
        apply ih h
        simp [layout,eq,Branch.push,Nat.add_comm]
      | true =>
        cases f with
        | stored => simp [grow,throw] at h
        | child =>
          rw [grow] at h
          apply ih h
          simp [layout,eq,Branch.push,Binder.descend,Nat.add_comm]; omega

theorem scopeZero {key row bits m s} :
    Yuta.Term.branchScope key row bits m = .ok s ↔ branchScope 0 key [] row bits m = .ok s := by
  constructor
  · intro h
    exact scopeOf rfl (built h).2 (built h).1
  · intro h
    obtain ⟨_,len,gr⟩ := scopeOK h
    have grow0 : grow key m {} row.fields bits = .ok s := gr
    have ly := layoutGrow grow0 [] rfl
    rw [List.append_nil] at ly
    simp [Yuta.Term.branchScope,buildScope,grow0,ly,len,Bind.bind,Except.bind,Pure.pure,Except.pure]

end Yuta.Typing.Ordered

namespace Yuta.Typing
open Yuta.Term Yuta.Metatheory Ordered

/-- A parameter-free declaration needs neither a parameter telescope nor an idle
prefix. This specialization is independent of how the signature resolves names. -/
theorem Derivation.elimZero {D : Sig} {R : Resolution} {g : Ctx} {key : String} {f : Family}
    {m l x ty ix} {routes : Routes} {bs : List Expr} (h : D.find key = some (decl key f))
    (p : routes.length = f.rows.length) (b : bs.length = f.rows.length)
    (r : TypesWith R D g m (Yuta.Term.motiveTy key f l)) (u : TypesWith R D g x ty) (v : Join ty (.fam key ix))
    (z : ArmsWith R D g 0 [] key [] m (f.rows.zipIdx.zip (routes.zip bs))) :
    TypesWith R D g (.elim key routes m bs x) (apps m (ix ++ [x])) := by
  refine Derivation.elim (l := l) h p b u v rfl .zero ?_ z
  rwa [motiveZero]

end Yuta.Typing

namespace Yuta.Metatheory
open Yuta.Term Yuta.Typing.Ordered
open Yuta.Typing (TypesWith InstsWith ArmsWith Listed)

/-- The zero-parameter instance admits any listed entry, before name validation. -/
abbrev Inst (d : Env) := InstsWith Listed (asSig d)
abbrev Methods (d : Env) (g : Ctx) (key : String) := ArmsWith Listed (asSig d) g 0 [] key []

-- The checker compares with `compute`. The kernel's own steps reach its result.
theorem Join.runBoth {a b} (p : Join a b) (s) : Join (run s a) (run s b) :=
  p.map _ (fun h => h.sub (fun _ => .same _))

theorem Join.app {a b x y} (p : Join a b) (q : Join x y) : Join (.app a x) (.app b y) :=
  (p.map (fun f => .app f x) (fun h => .app h (.same _))).trans
    (q.map (fun t => .app b t) (fun h => .app (.same _) h))

theorem Join.computed {a b} (h : compute a = .ok b) : Join a b := (Compute.star h).join
theorem Join.both {a b t} (l : compute a = .ok t) (r : compute b = .ok t) : Join a b :=
  ⟨t,Compute.star l,Compute.star r⟩

variable {d : Env} {n : Nat}
def Sound (d : Env) (n : Nat) := ∀ {live g t p}, infer d n live g t = .ok p → TypesWith Listed (asSig d) g t p.ty

theorem level {a l} (h : sortLevel a = .ok l) : Join a (.univ l) := by
  unfold sortLevel at h
  rw [bindOK] at h
  obtain ⟨v,h,e⟩ := h
  split at e
  · cases e
    exact .computed h
  · contradiction

theorem discardOK {α : Type} {u : E α} {v : PUnit} :
    discard u = .ok v ↔ ∃ a, u = .ok a := by
  cases v
  cases u <;> simp <;> first | rfl | exact fun h => nomatch h

end Yuta.Metatheory
