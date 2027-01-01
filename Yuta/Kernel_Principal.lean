import Yuta.Kernel_TypeUniqueness
import Yuta.Kernel_Conservation
import Yuta.Kernel_DataRules

open Yuta.Typing (TypesWith Listed)
open Yuta.Typing.Ordered (asSig)

namespace Yuta.Metatheory
open Yuta.Term

def UniqueNames (es : List Entry) := ∀ e ∈ es, ∀ f ∈ es, e.name = f.name → e = f

end Yuta.Metatheory

namespace Yuta.Typing.Ordered
open Yuta.Term Yuta.Metatheory Expr

variable {d : Env} {g : Ctx} {t a : Expr}

/-- The source may select any entry of a name. Their types must agree up to reduction. -/
def AgreeGlobals (d : Env) := ∀ e ∈ d.globals, ∀ x ∈ d.globals,
  e.name = x.name → Join e.binding.ty x.binding.ty

theorem agreeOfUnique (ok : UniqueNames d.globals) : AgreeGlobals d := by
  intro e he x hx eq
  rw [ok e he x hx eq]
  exact .refl _

open Yuta.Decision.Total (avoids earlier)

/-- A change in family lookup matters only where the term names that family.
Global names may be realized by conversion at their original types. -/
theorem resolveOn {D E : Sig} {R S : Resolution}
    (onGlobal : ∀ g k c, R D k c → TypesWith S E g (.global k) c.binding.ty)
    (j : TypesWith R D g t a)
    (safe : ∀ k f, D.find k = some f → E.find k ≠ some f → avoids k t = true) :
    TypesWith S E g t a := by
  induction j using Types.induct
    (motive_2 := fun g seen bs xs _ =>
      (∀ k f, D.find k = some f → E.find k ≠ some f → earlier k xs = true) →
        InstsWith S E g seen bs xs)
    (motive_3 := fun g n Ps k ps m cs _ =>
      (∀ l f, D.find l = some f → E.find l ≠ some f → earlier l (cs.map fun z => z.2.2) = true) →
        ArmsWith S E g n Ps k ps m cs) with
  | var h => exact .var h
  | global h => exact onGlobal _ _ _ h
  | univ => exact .univ
  | pi _ _ l r | sigma _ _ l r | lam _ _ l r =>
    simp only [Yuta.Decision.Total.avoids,Bool.and_eq_true] at safe
    specialize l fun k f h n => (safe k f h n).1
    specialize r fun k f h n => (safe k f h n).2
    first | exact .pi l r | exact .sigma l r | exact .lam l r
  | app _ v _ l r =>
    simp only [Yuta.Decision.Total.avoids,Bool.and_eq_true] at safe
    exact .app (l fun k f h n => (safe k f h n).1) v
      (r fun k f h n => by simpa [earlier] using (safe k f h n).2)
  | pack _ v _ l r =>
    simp only [Yuta.Decision.Total.avoids,Bool.and_eq_true] at safe
    refine .pack (l fun k f h n => (safe k f h n).1.1) v (r fun k f h n => ?_)
    simp [earlier,(safe k f h n).1.2,(safe k f h n).2]
  | split _ v _ _ x m e =>
    simp only [Yuta.Decision.Total.avoids,Bool.and_eq_true] at safe
    exact .split (x fun k f h n => (safe k f h n).1.1) v
      (m fun k f h n => (safe k f h n).1.2) (e fun k f h n => (safe k f h n).2)
  | fam h _ i | intro h _ _ i =>
    simp only [Yuta.Decision.Total.avoids,Bool.and_eq_true] at safe
    have found := Classical.byContradiction fun n => (bne_iff_ne.mp (safe _ _ h n).1) rfl
    specialize i fun k f h n => (safe k f h n).2
    first | exact .fam found i | exact .intro found (by assumption) i
  | elim h p b _ v len idle _ _ u r z =>
    simp only [Yuta.Decision.Total.avoids,Bool.and_eq_true] at safe
    have found := Classical.byContradiction fun n => (bne_iff_ne.mp (safe _ _ h n).1.1.1) rfl
    refine .elim found p b (u fun k f h n => (safe k f h n).2) v len idle
      (r fun k f h n => (safe k f h n).1.1.2) (z fun k f h n => ?_)
    rw [caseBodies p b]
    exact (safe k f h n).1.2
  | conv _ c i => exact .conv (i safe) c
  | nil => exact .nil
  | cons _ _ i j | branch _ _ _ _ i j =>
    rename_i s
    simp only [earlier,List.map_cons,List.all_cons,id_eq,Bool.and_eq_true] at s
    specialize i fun k f h n => (s k f h n).1
    specialize j fun k f h n => (s k f h n).2
    first | exact .cons i j | exact .branch (by assumption) (by assumption) i j
  | empty => exact .empty

/-- Transport across signatures that preserve family lookup and realize
each source global at its original type. -/
theorem resolveWith {D E : Sig} {R S : Resolution}
    (onFamily : ∀ k f, D.find k = some f → E.find k = some f)
    (onGlobal : ∀ g k c, R D k c → TypesWith S E g (.global k) c.binding.ty)
    (j : TypesWith R D g t a) : TypesWith S E g t a :=
  resolveOn onGlobal j fun k f h n => (n (onFamily k f h)).elim

theorem listed {D : Sig} (j : Types D g t a) : TypesWith Listed D g t a :=
  resolveWith (fun _ _ => id) (fun _ _ c h => .global (c := c)
    ⟨List.mem_of_find?_eq_some h,by simpa using List.find?_some h⟩) j

def Coherent (D : Sig) := ∀ k c e, Listed D k c → Listed D k e → Join c.binding.ty e.binding.ty

theorem selectedOfCoherent {D : Sig} (ok : Coherent D) (j : TypesWith Listed D g t a) :
    Types D g t a := by
  refine resolveWith (fun _ _ => id) ?_ j
  intro g k c h
  cases z : D.holes.find? (·.name == k) with
  | none => exact (List.find?_eq_none.mp z c h.1 (by simp [h.2])).elim
  | some x =>
    exact .conv (.global (c := x) z)
      (ok k x c ⟨List.mem_of_find?_eq_some z,by simpa using List.find?_some z⟩ h)

theorem coherent_iff {D : Sig} : Coherent D ↔
    ∀ g t a b, TypesWith Listed D g t a → TypesWith Listed D g t b → Join a b := by
  constructor
  · exact fun ok _ _ _ _ l r => typeUnique (selectedOfCoherent ok l) (selectedOfCoherent ok r)
  · exact fun h k c e x y => h [] (.global k) _ _ (.global x) (.global y)

theorem coherent_asSig : Coherent (asSig d) ↔ AgreeGlobals d := by
  constructor
  · exact fun h e he x hx eq => h x.name (asConst e) (asConst x)
      ⟨List.mem_map.mpr ⟨e,he,rfl⟩,eq⟩ ⟨List.mem_map.mpr ⟨x,hx,rfl⟩,rfl⟩
  · rintro ok k c e ⟨hc,rfl⟩ ⟨he,n⟩
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hc
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp he
    exact ok x hx y hy n.symm

theorem typesOfAgreement (ok : AgreeGlobals d) (j : TypesWith Listed (asSig d) g t a) : Types (asSig d) g t a :=
  selectedOfCoherent (coherent_asSig.mpr ok) j

/-- Lookup and arbitrary membership type exactly the same terms precisely
when all entries for a name agree up to conversion. -/
theorem resolution_eq_iff {D : Sig} : TypesWith Listed D = Types D ↔ Coherent D := by
  constructor
  · intro eq
    rw [coherent_iff,eq]
    exact fun _ _ _ _ => typeUnique
  · intro ok
    funext g t a
    exact propext ⟨selectedOfCoherent ok,listed⟩

theorem judges_eq_iff : TypesWith Listed (asSig d) = Types (asSig d) ↔ AgreeGlobals d :=
  resolution_eq_iff.trans coherent_asSig

theorem types (closed : d.globals = []) (j : TypesWith Listed (asSig d) g t a) :
    Types (signature d.families) g t a := by
  rw [judges_eq_iff.mpr (by simp [AgreeGlobals,closed]),asSig,closed] at j
  exact j

end Yuta.Typing.Ordered

namespace Yuta.Metatheory
open Yuta.Term Yuta.Typing

theorem uniqueByNames {d g t a b} (ok : UniqueNames d.globals)
    (j : TypesWith Listed (asSig d) g t a) (k : TypesWith Listed (asSig d) g t b) : Join a b := by
  rw [Ordered.judges_eq_iff.mpr (Ordered.agreeOfUnique ok)] at j k
  exact typeUnique j k

end Yuta.Metatheory

namespace Yuta.Typing
open Yuta.Term Yuta.Metatheory Expr

private def SameAt (n : Nat) (s r : Sub) (i : Nat) := i < n → s i = r i

private theorem underBinder {s r : Sub} {n m : Nat}
    (h : On (SameAt n s r) (m >>> 1)) : On (SameAt (n+1) (up s) (up r)) m :=
  h.shift ⟨fun _ => rfl,fun _ eq lt => by simp only [up,eq (Nat.lt_of_succ_lt_succ lt)]⟩

/-- Simultaneously for derivations, instantiations and all branches.
The type in a conversion rule need not be well formed, so agreement on
an annotation will be obtained from its own derivation. -/
theorem Types.agreeOn {R : Resolution} {d : Sig} {g t a} (j : TypesWith R d g t a) {s r : Sub}
    (same : On (fun i => i < g.length → s i = r i) (footprint t)) :
    run s t = run r t := by
  change On (SameAt g.length s r) _ at same
  induction j using Types.induct
    (motive_2 := fun g _ _ xs _ => ∀ {s r}, On (SameAt g.length s r) (footprint.all xs) →
      xs.map (run s) = xs.map (run r))
    (motive_3 := fun g _ _ _ _ _ cs _ => ∀ {s r}, ∀ z ∈ cs,
      On (SameAt g.length s r) (footprint z.2.2) → run s z.2.2 = run r z.2.2)
    generalizing s r with
  | var e =>
    rw [footprint,On.var] at same
    exact (runVar ..).trans ((same (List.getElem?_eq_some_iff.mp e).choose).trans (runVar ..).symm)
  | global | univ => simp
  | pi _ _ l b | lam _ _ l b | sigma _ _ l b =>
    rw [footprint,On.union] at same
    simp only [runPi,runLam,runSigma,l same.1,b (underBinder same.2)]
  | app _ _ _ l b =>
    rw [footprint,On.union] at same
    have z := b (On.union.mpr ⟨same.2,On.zero⟩)
    simp only [List.map_cons,List.map_nil,List.cons.injEq] at z
    rw [runApp,runApp,l same.1,z.1]
  | pack _ _ _ l b =>
    simp only [footprint,On.union] at same
    have z := b (On.union.mpr ⟨same.1.2,On.union.mpr ⟨same.2,On.zero⟩⟩)
    simp only [List.map_cons,List.map_nil,List.cons.injEq] at z
    rw [runPack,runPack,l same.1.1,z.1,z.2.1]
  | split _ _ _ _ x m b =>
    simp only [footprint,On.union] at same
    have u := same.2
    rw [show 2 = 1+1 by rfl,Nat.shiftRight_add] at u
    rw [runSplit,runSplit,x same.1.1,m (underBinder same.1.2),b (underBinder (underBinder u))]
  | fam _ _ h | intro _ _ _ h =>
    rw [footprint] at same
    simp only [runFam,runIntro,h same]
  | elim _ routes arms _ _ _ _ _ _ hx hm hs =>
    simp only [footprint,On.union] at same
    rw [runElim,runElim,hx same.2,hm same.1.1]
    congr 1
    refine List.map_congr_left fun b mem => ?_
    obtain ⟨z,hz,rfl⟩ := caseOfArm routes arms mem
    exact hs z hz (same.1.2.mem mem)
  | conv _ _ ih => exact ih same
  | nil => intros; rfl
  | cons _ _ h t =>
    rename_i same
    rw [footprint.all,On.union] at same
    simp only [List.map_cons,h same.1,t same.2]
  | empty => intros; contradiction
  | branch _ _ _ _ h t =>
    rename_i s r z mem agree
    rcases List.mem_cons.mp mem with rfl | rest
    · exact h agree
    · exact t z rest agree

/-- Agreement with the identity is enough on variables in the context. -/
theorem typedFixed {R : Resolution} {d : Sig} {g t a} (j : TypesWith R d g t a)
    (s : Sub) (h : ∀ i, i < g.length → s i = .var i) : run s t = t := by
  simpa only [idRun,id_eq] using Types.agreeOn j (s := s) (r := Expr.var) (On.ofAll h)

theorem instHas {R : Resolution} {d : Sig} {g seen bs xs} (h : InstsWith R d g seen bs xs) :
    ∀ x ∈ xs, ∃ a, TypesWith R d g x a := by
  induction bs generalizing seen xs with
  | nil => cases h; simp
  | cons _ _ ih =>
    cases h with
    | cons j r => exact List.forall_mem_cons.mpr ⟨⟨_,j⟩,ih r⟩

theorem armsHave {R : Resolution} {d : Sig} {g n Ps k ps m cs}
    (h : ArmsWith R d g n Ps k ps m cs) : ∀ z ∈ cs, ∃ a, TypesWith R d g z.2.2 a := by
  rintro ⟨⟨row,j⟩,bits,arm⟩ mem
  obtain ⟨_,_,typed⟩ := selected h mem
  exact ⟨_,typed⟩

end Yuta.Typing
