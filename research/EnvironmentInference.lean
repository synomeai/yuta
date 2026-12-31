import Yuta.Kernel.ColumnCheck
import research.OrderedDeclarations
import research.EnvironmentAdmission
import research.EnvironmentNormalization
import research.ValidEnvironment

open Yuta.Typing (TypesWith Listed Head TelescopeFor)
open Yuta.Typing.Ordered (asSig)

namespace Yuta.Decision.Total
open Yuta.Term Yuta.Metatheory
open Yuta.Typing (Answer Types)

variable {d : Env} {g : Ctx} {t a : Expr}

/-- Minimal evidence for the type algorithm, independent of any audit procedure. -/
structure Basis (d : Env) : Prop where
  scopeOK : d.scoped = true
  names : UniqueNames d.globals
  strong : ∀ {g t a}, Formed d g → TypesWith Listed (asSig d) g t a → SN t

theorem Basis.legacy (ok : d.audit true = .ok ()) : Basis d :=
  ⟨Env.auditScoped ok,auditNames ok,fun w j =>
    (typedStrong ok w (auditTyping ok ▸ j)).1⟩

theorem rawSN (ok : Basis d) (w : Formed d g) (j : TypesWith Listed (asSig d) g t a) : SN t :=
  ok.strong w j

/-- Independent of how the candidate's first type was obtained. -/
theorem exactTarget (ok : Basis d) (j : TypesWith Listed (asSig d) g t a)
    {b} (x : SN a) (y : SN b) :
    same a b x y = true ↔ TypesWith Listed (asSig d) g t b :=
  ⟨fun e => j.conv ((exactJoin x y).mp e),fun e => (exactJoin x y).mpr (uniqueByNames ok.names j e)⟩

theorem typeSN (ok : Basis d) (w : Formed d g) (u : TypeOf d g a) : SN a := by
  obtain ⟨_,j⟩ := u
  exact rawSN ok w j

theorem lookupType (sc : d.scoped = true) (w : Formed d g)
    {i b} (e : g[i]? = some b) : TypeOf d g (lift (i+1) b.ty) :=
  w.lookup (weaken (signature sc)) e

theorem stepType (ok : Basis d) (u : TypeOf d g a) {b} (r : Star a b) :
    TypeOf d g b := by
  obtain ⟨l,j⟩ := u
  exact ⟨l,multiType (ok.scopeOK) j r⟩

theorem piParts {k b A B} (u : TypeOf d g (.pi k b A B)) :
    TypeOf d g A ∧ TypeOf d (⟨b,A⟩::g) B := by
  obtain ⟨_,j⟩ := u
  obtain ⟨_,_,l,r,_⟩ := j.shape
  exact ⟨⟨_,l⟩,⟨_,r⟩⟩

variable {A B S T m t u : Expr} {b c : YutaUsage.Grant}

theorem changeTwo (sig : Signature d) {C D} (p : Join A C) (q : Join B D)
    (h : TypesWith Listed (asSig d) (⟨c,B⟩::⟨b,A⟩::g) t u) :
    TypesWith Listed (asSig d) (⟨c,D⟩::⟨b,C⟩::g) t u :=
  retype sig (.cons (.cons .refl p) q) h

theorem exposedType (sig : Signature d)
    (ty : TypeOf d g (.sigma b c A B)) (mt : TypeOf d (.index (.sigma b c A B)::g) m) :
    TypeOf d (⟨c,B⟩::⟨b,A⟩::g) (exposePair (.sigma b c A B) m) :=
  (Sends.unit sig).links.exposedType sig.tidy ty mt

theorem pairScope {b c A B} (w : Formed d g) (ty : TypeOf d g (.sigma b c A B)) :
    Formed d (⟨c,B⟩::⟨b,A⟩::g) := by
  obtain ⟨_,p⟩ := ty
  obtain ⟨_,_,l,z,_⟩ := p.shape
  exact .cons (.cons w l) z

variable {x : Expr}

/-- What a `split` asks of its motive and body, at the computed pair type. -/
theorem splitNeeds (ok : Basis d) (j : TypesWith Listed (asSig d) g x (.sigma b c A B))
    (h : Yuta.Typing.Has (asSig d) g (.split x m t) Listed) :
    TypeOf d (.index (.sigma b c A B)::g) m ∧
      TypesWith Listed (asSig d) (⟨c,B⟩::⟨b,A⟩::g) t (exposePair (.sigma b c A B) m) := by
  have sig := signature (ok.scopeOK)
  obtain ⟨_,q⟩ := h
  obtain ⟨_,_,_,_,_,k,p,⟨l,z⟩,v,_⟩ := q.shape
  have a := uniqueByNames ok.names k j
  obtain ⟨rfl,rfl,left,right⟩ := (p.symm.trans a).sigma
  exact ⟨⟨l,changeDomain sig a z⟩,(changeTwo sig left right v).conv (Yuta.Typing.exposeEq a m)⟩

-- This schema also studies environments with conflicting declarations.
structure Schema (d : Env) : Prop where
  globalType : ∀ g, ∀ e ∈ d.globals, TypeOf d g e.binding.ty
  indices : ∀ g k f, family d k = .ok f →
    TelescopeFor (TypesWith Listed (asSig d) g) [] (f.indices.map Binder.index)
  fields : ∀ g k f, family d k = .ok f → ∀ r ∈ f.rows,
    TelescopeFor (TypesWith Listed (asSig d) g) [] (r.fields.map (Field.binding k))
  result : ∀ g k f, family d k = .ok f → ∀ r ∈ f.rows,
    ∀ xs, Inst d g [] (r.fields.map (Field.binding k)) xs →
    TypeOf d g (.fam k (r.result.map (Yuta.Term.subst xs.reverse)))
  motive : ∀ g k f, family d k = .ok f → ∀ l,
    TypeOf d g (motiveTy k f l)
  arm : ∀ g, Formed d g → ∀ k f, family d k = .ok f → ∀ m l, TypesWith Listed (asSig d) g m (motiveTy k f l) →
    ∀ r i, f.rows[i]? = some r → ∀ bits s, branchScope k r bits m = .ok s →
    TypeOf d g (s.expected k i r m)
  target : ∀ g k f, family d k = .ok f → ∀ m l, TypesWith Listed (asSig d) g m (motiveTy k f l) →
    ∀ x ix, TypeOf d g (.fam k ix) → TypesWith Listed (asSig d) g x (.fam k ix) → TypeOf d g (apps m (ix ++ [x]))

theorem emptySchema : Schema {} := by
  constructor
  · intro _ e h; contradiction
  all_goals first | (intro _ k f h; simp [family,throw,throwThe] at h; done) | intro _ _ k f h; simp [family,throw,throwThe] at h

theorem motiveLands (k f l) : Lands l (motiveTy k f l) := Lands.fold l _ _

variable {d : Env} {g : Ctx}
open Yuta.Typing.Ordered (sourceEntry sourceFamily asConst decl judges_eq_iff agreeOfUnique scopeZero)

theorem Basis.judgments (b : Basis d) : TypesWith Listed (asSig d) = Yuta.Typing.Types (asSig d) :=
  judges_eq_iff.mpr (agreeOfUnique b.names)

theorem Basis.formed (b : Basis d) : Formed d = Yuta.Typing.Formed (asSig d) := by
  unfold Formed Yuta.Typing.Formed
  rw [b.judgments]

theorem Basis.typeOf (b : Basis d) : TypeOf d = Yuta.Typing.TypeOf (asSig d) := by
  unfold TypeOf Yuta.Typing.TypeOf; rw [b.judgments]

/-- The ordered environment has no family parameters. A signature can select
one binding per name once the environment has established uniqueness. -/
theorem Basis.ready (b : Basis d) (s : Schema d) : Yuta.Typing.Ready (asSig d) := by
  have eq := b.judgments
  have entry {k c} (h : (asSig d).hole? k = some c) :
      ∃ e ∈ d.globals, c = asConst e := by
    obtain ⟨e,i,m,_,rfl⟩ := sourceEntry (d := d) (key := k) (c := c)
      ⟨List.mem_of_find?_eq_some h,by simpa using List.find?_some h⟩
    exact ⟨e,List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp m),rfl⟩
  have ty := b.typeOf
  refine ⟨(signature b.scopeOK).tidy,?_,⟨?_,?_,?_,?_,?_,?_,?_⟩⟩
  · rw [← b.formed,← eq]; exact b.strong
  · intro g k c h
    obtain ⟨e,m,rfl⟩ := entry h
    rw [← ty]; exact s.globalType g e m
  · intro g k f h
    obtain ⟨u,r,rfl⟩ := sourceFamily h
    rw [← eq]; exact s.indices g k u r
  · intro g k f h
    obtain ⟨u,r,rfl⟩ := sourceFamily h
    rw [← eq]; exact s.fields g k u r
  · intro g k f h row mem xs args
    obtain ⟨u,r,rfl⟩ := sourceFamily h
    rw [← ty]
    exact s.result g k u r row mem xs (args.resolve Yuta.Typing.Ordered.listed)
  · intro g k f h ps p l
    obtain ⟨u,r,rfl⟩ := sourceFamily h
    cases p
    rw [← ty]; simpa [Yuta.Typing.Decl.motive,decl,Yuta.Typing.given,Yuta.Typing.motiveTy,Yuta.Term.motiveTy] using s.motive g k u r l
  · intro g k f w h ps p m l j row i atRow bits a scope
    obtain ⟨u,r,rfl⟩ := sourceFamily h
    cases p
    rw [← ty]
    rw [← eq] at j
    apply s.arm g (b.formed.symm ▸ w) k u r m l _ row i atRow bits a (scopeZero.mpr scope)
    simpa [Yuta.Typing.Decl.motive,decl,Yuta.Typing.given,Yuta.Typing.motiveTy,Yuta.Term.motiveTy] using j
  · intro g k f h m l x ix j a z
    obtain ⟨u,r,rfl⟩ := sourceFamily h
    rw [← eq,Yuta.Typing.Ordered.motiveZero] at j
    rw [← ty] at a ⊢
    exact s.target g k u r m l j x ix a (Yuta.Typing.Ordered.listed z)

open Yuta.Typing (Access flat flatAct flatReady)
open Yuta.Typing.Ordered (find)

instance : Access Env (fun d => flat (asSig d)) where
  family d k := ⟨(d.families.lookup k).map fun (p : Bool × Family) => decl k p.2,find d.families k⟩
  Entry := Entry
  entries := Env.globals
  slot e := ⟨⟨e.name,e.binding,none⟩,none⟩
  slots _ := List.map_map.trans rfl
  act _ t := ⟨t,(flatAct _ _).symm⟩

def infer (ok : Basis d) (sc : Schema d) (w : Yuta.Typing.Formed (asSig d) g) (t : Expr) :
    Answer (asSig d) g t :=
  Access.infer d (flatReady (ok.ready sc)) (flatAct _) w t

/-- A checked answer supplies a stable, formed representative also for
proofs stated with arbitrary membership. -/
theorem Basis.head (b : Basis d) (sc : Schema d) (w : Formed d g)
    (j : TypesWith Listed (asSig d) g t a) :
    ∃ n, Head (TypesWith Listed (asSig d)) g t n ∧ Join a n ∧ TypeOf d g n := by
  have ans := infer b sc (b.formed ▸ w) t
  unfold Yuta.Typing.Answer at ans
  rw [← b.judgments] at ans
  cases ans with
  | no bad => exact (bad ⟨_,j⟩).elim
  | yes A f ty =>
    obtain ⟨p,z⟩ := reaches (typeSN b w ty)
    have h := f.conv p.join
    exact ⟨_,⟨w,h,stableOfSettled z⟩,uniqueByNames b.names j h,stepType b ty p⟩

def check (ok : Basis d) (sc : Schema d) (w : Yuta.Typing.Formed (asSig d) g)
    (t a : Expr) : Bool :=
  match Yuta.Typing.asSort (ok.ready sc) w (infer ok sc w a) with
  | .yes _ u => @decide _ (Yuta.Typing.against (cv := Yuta.Typing.Conversion.direct)
      (ok.ready sc) w ⟨_,u⟩ (infer ok sc w t))
  | .no _ => false

theorem complete (ok : Basis d) (sc : Schema d) (w : Yuta.Typing.Formed (asSig d) g)
    (t a : Expr) :
    check ok sc w t a = true ↔ Yuta.Typing.TypeOf (asSig d) g a ∧ Types (asSig d) g t a := by
  unfold check
  split
  · rename_i l u _
    rw [and_iff_right (show Yuta.Typing.TypeOf (asSig d) g a from ⟨l,u⟩)]
    exact @decide_eq_true_iff _ (Yuta.Typing.against (cv := Yuta.Typing.Conversion.direct)
      (ok.ready sc) w ⟨l,u⟩ (infer ok sc w t))
  · rename_i bad _
    exact ⟨by simp,fun h => (bad h.1).elim⟩

def contextOK (ok : Basis d) (sc : Schema d) :
    (g : Ctx) → Decidable (Yuta.Typing.Formed (asSig d) g)
  | [] => .isTrue .nil
  | b :: g => by
    cases contextOK ok sc g with
    | isFalse bad => exact .isFalse fun | .cons w _ => bad w
    | isTrue w =>
      cases Yuta.Typing.asSort (ok.ready sc) w (infer ok sc w b.ty) with
      | yes _ j => exact .isTrue (.cons w j)
      | no bad => exact .isFalse fun | .cons _ j => bad ⟨_,j⟩

def verify (ok : Basis d) (sc : Schema d) (g : Ctx) (t a : Expr) : Bool :=
  match contextOK ok sc g with
  | .isTrue w => check ok sc w t a
  | .isFalse _ => false

theorem verifyComplete (ok : Basis d) (sc : Schema d) (g : Ctx) (t a : Expr) :
    verify ok sc g t a = true ↔ Yuta.Typing.Formed (asSig d) g ∧ Yuta.Typing.TypeOf (asSig d) g a ∧
      Types (asSig d) g t a := by
  unfold verify
  cases contextOK ok sc g with
  | isTrue w => simp [complete, w]
  | isFalse h => simp [h]

#print axioms verifyComplete

theorem emptyOK : Env.audit {} true = .ok () := by rfl

def closed (t a : Expr) : Bool := check (Basis.legacy emptyOK) emptySchema .nil t a

theorem closedComplete (t a : Expr) :
    closed t a = true ↔ Yuta.Typing.TypeOf {} [] a ∧ Types {} [] t a :=
  complete (Basis.legacy emptyOK) emptySchema .nil t a

#print axioms complete
#print axioms closedComplete
end Yuta.Decision.Total
