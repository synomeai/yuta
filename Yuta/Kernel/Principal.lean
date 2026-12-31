import Yuta.Kernel.TypeUniqueness
import Yuta.Kernel.Conservation

namespace Yuta.Metatheory
open Yuta.Term

def UniqueNames (es : List Entry) := ∀ e ∈ es, ∀ f ∈ es, e.name = f.name → e = f

end Yuta.Metatheory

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

theorem found {d : Env} (a : Yuta.Term.family d k = .ok f) :
    (signature d.families).find k = some (decl k f) := by
  obtain ⟨b,h⟩ := family_iff.mp a
  change (table _).find _ = _
  rw [find,h]; rfl

variable {d : Env} {g : Ctx} {t a : Expr}

def asConst (e : Entry) : Const := ⟨e.name,e.binding,none⟩

/-- Families have zero parameters. Globals are represented by holes. -/
def asSig (d : Env) : Sig := {signature d.families with holes := d.globals.map asConst}

/-- The source may select any entry of a name. Their types must agree up to reduction. -/
def AgreeGlobals (d : Env) := ∀ e ∈ d.globals, ∀ x ∈ d.globals,
  e.name = x.name → Join e.binding.ty x.binding.ty

theorem agreeOfUnique (ok : UniqueNames d.globals) : AgreeGlobals d := by
  intro e he x hx eq
  rw [ok e he x hx eq]
  exact .refl _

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

theorem typesOfAgreement (ok : AgreeGlobals d) (j : Judges d g t a) :
    Types (asSig d) g t a := by
  induction j using Judges.rec
    (motive_2 := fun g seen bs xs _ => Insts (asSig d) g seen bs xs)
    (motive_3 := fun g key m cs _ => Arms (asSig d) g 0 [] key [] m cs) with
  | var h => exact .var h
  | @global e i key g h eq =>
    subst key
    have mem := List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp h)
    cases z : d.globals.find? (fun x => x.name == e.name) with
    | none => exact (List.find?_eq_none.mp z e mem (by simp)).elim
    | some x =>
      refine .conv (.global (c := asConst x) ?_) (ok x (List.mem_of_find?_eq_some z) e mem
        (by simpa using List.find?_some z))
      unfold asSig Sig.hole?
      rw [List.find?_map]
      exact congrArg (Option.map asConst) z
  | univ => exact .univ
  | pi _ _ l r => exact .pi l r
  | sigma _ _ l r => exact .sigma l r
  | lam _ _ l r => exact .lam l r
  | app _ v _ l r => exact .app l v r
  | pack _ v _ l r => exact .pack l v r
  | split _ v _ _ x m e => exact .split x v m e
  | fam h _ i => exact .fam (found h) i
  | intro h tag _ i => exact .intro (found h) tag i
  | @elim key f g m l x ty ix routes bs h p b _ _ v _ r u z =>
    refine .elim (l := l) (found h) p b u v rfl .zero ?_ z
    simpa [decl,given,Yuta.Typing.motiveTy,Yuta.Term.motiveTy] using r
  | conv _ c i => exact .conv i c
  | nil => exact .nil
  | cons _ _ i j => exact .cons i j
  | empty => exact .empty
  | branch h _ _ i j => exact .branch (scopeZero.mp h) .zero i j

private theorem source {key f} (h : (asSig d).find key = some f) :
    ∃ u, Yuta.Term.family d key = .ok u ∧ f = decl key u := by
  change (table _).find _ = _ at h
  rw [find] at h
  obtain ⟨⟨b,u⟩,e,rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨u,family_iff.mpr ⟨b,e⟩,rfl⟩

theorem judges (h : Types (asSig d) g t a) : Judges d g t a := by
  induction h using Types.induct
    (motive_2 := fun g seen bs xs _ => Inst d g seen bs xs)
    (motive_3 := fun g n Ps k ps m cs _ => n = 0 → Ps = [] → ps = [] → Methods d g k m cs) with
  | var h => exact .var h
  | global h =>
    obtain ⟨e,mem,rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some h)
    obtain ⟨i,z⟩ := List.mem_iff_getElem?.mp mem
    exact .global (e := e) (i := i) (List.mem_zipIdx_iff_getElem?.mpr z) (by simpa [asConst] using List.find?_some h)
  | univ => exact .univ
  | pi _ _ l r => exact .pi l r
  | sigma _ _ l r => exact .sigma l r
  | lam _ _ l r => exact .lam l r
  | app _ v _ l r => exact .app l v r
  | pack _ v _ l r => exact .pack l v r
  | split _ v _ _ x m e => exact .split x v m e
  | fam h _ i => obtain ⟨_,z,rfl⟩ := source h; exact .fam z i
  | intro h tag _ i => obtain ⟨_,z,rfl⟩ := source h; exact .intro z tag i
  | @elim key f g x ty ix m l routes bs h p b _ v _ _ _ _ u r z =>
    obtain ⟨_,w,rfl⟩ := source h
    refine .elim (l := l) w p b ?_ u v (z rfl rfl rfl)
    simpa [decl,given,Yuta.Typing.motiveTy,Yuta.Term.motiveTy] using r
  | conv _ c i => exact .conv i c
  | nil => exact .nil
  | cons _ _ i j => exact .cons i j
  | empty => intros; exact .empty
  | branch h _ _ _ i j =>
    subst_vars
    exact .branch (scopeZero.mpr h) i (j rfl rfl rfl)

/-- Exact criterion for identifying the two typing relations, at every
context and type, even for environments that have not been audited. -/
theorem judges_eq_iff : Judges d = Types (asSig d) ↔ AgreeGlobals d := by
  constructor
  · intro eq e he x hx name
    obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp he
    obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hx
    have l : Judges d [] (.global x.name) e.binding.ty :=
      .global (i := i) (List.mem_zipIdx_iff_getElem?.mpr hi) name
    have r : Judges d [] (.global x.name) x.binding.ty :=
      .global (i := j) (List.mem_zipIdx_iff_getElem?.mpr hj) rfl
    rw [eq] at l r
    exact typeUnique l r
  · intro ok
    funext g t a
    exact propext ⟨typesOfAgreement ok,judges⟩

theorem types (closed : d.globals = []) (j : Judges d g t a) :
    Types (signature d.families) g t a := by
  rw [judges_eq_iff.mpr (by simp [AgreeGlobals,closed]),asSig,closed] at j
  exact j

end Yuta.Typing.Ordered

namespace Yuta.Metatheory
open Yuta.Term Yuta.Typing

theorem uniqueByNames {d g t a b} (ok : UniqueNames d.globals)
    (j : Judges d g t a) (k : Judges d g t b) : Join a b := by
  rw [Ordered.judges_eq_iff.mpr (Ordered.agreeOfUnique ok)] at j k
  exact typeUnique j k

end Yuta.Metatheory
