import research.Copyable.DirectInference
import research.ResourceOrigin.ResourceBalance
import Yuta.Kernel.Minimality

namespace Yuta.Admission.Requirements
open Yuta.Term Yuta.Typing Yuta.ResourceBalance Yuta.Minimality
open Yuta.Structural (Clear released)
open Yuta.Metatheory
variable {n s : List Nat} {i : Nat}

/-- A copy permission is evidence: a successful check returns the same permission. -/
def checkAt (n : List Nat) (i : Nat) : Flow :=
  if i ∈ n then ⟨1,1⟩ else ⟨0,0⟩

theorem check_seq (n s : List Nat) (i : Nat) :
    (checkAt n i).seq (checkAt s i) = checkAt (n ++ s) i := by
  by_cases a : i ∈ n <;> by_cases b : i ∈ s <;> simp [checkAt,a,b,Flow.seq]

theorem check_rel (i x y : Nat) :
    (checkAt n i).rel x y ↔ (i ∈ n → 1 ≤ x) ∧ y = x := by
  unfold checkAt Flow.rel
  split <;> simp_all <;> omega

theorem unique_flow (n : List Nat) (i : Nat) (u : Flow) :
    (∀ x y, u.rel x y ↔ (i ∈ n → 1 ≤ x) ∧ y = x) ↔ u = checkAt n i :=
  ⟨fun h => Flow.faithful _ _ fun x y => (h x y).trans (check_rel i x y).symm,
    fun e => e.symm ▸ check_rel i⟩

theorem repeat_check (n : List Nat) (i : Nat) :
    (checkAt n i).seq (checkAt n i) = checkAt n i := by
  rw [Flow.repeatable]
  unfold checkAt
  split <;> rfl

/-- Keep the initial check and the check after asking to copy.
Using only their composition would lose the time at which a mark is needed. -/
abbrev Policy := List Nat × List Nat

def demand (p : Policy) (t : Bool × Nat) : Prop :=
  1 ≤ (if t.1 then (checkAt p.1 t.2).seq (checkAt p.2 t.2) else checkAt p.1 t.2).need

theorem demand_iff (p : Policy) (b : Bool) (i : Nat) :
    demand p (b,i) ↔ i ∈ p.1 ∨ b = true ∧ i ∈ p.2 := by
  cases b <;> simp [demand,check_seq] <;> unfold checkAt <;> split <;> simp_all

theorem timing :
    (∀ i, (checkAt [0] i).seq (checkAt [] i) = (checkAt [] i).seq (checkAt [0] i)) ∧
    demand ([0],[]) (false,0) ∧ ¬ demand ([],[0]) (false,0) := by
  simp [check_seq,demand_iff]

private theorem memIds {r : Req} :
    i ∈ (r.filterMap id).eraseDups ↔ some i ∈ r := by simp

theorem solve_need (a : Log) :
    i ∈ a.solve.1 ↔ some i ∈ a.need ∨ a.loop = true ∧ some i ∈ a.share := by
  unfold Log.solve
  simp only [memIds]
  cases a.loop <;> simp

theorem solve_share {a : Log} (ok : a.solve.2 = some s) :
    i ∈ s ↔ some i ∈ a.share ∧ i ∉ a.solve.1 := by
  have e : a.solve.2 = if none ∈ a.share then none else
      some (((a.share.filterMap id).eraseDups).filter fun j => j ∉ a.solve.1) := rfl
  rw [e] at ok
  split at ok
  · contradiction
  · cases ok; simp

/-- Repeated recursive use pulls the copying test forward to construction. -/
def covers (a : Log) (p : Policy) :=
  holds p.1 a.need ∧ holds (p.1 ++ p.2) a.share ∧ (a.loop = true → holds p.1 a.share)

theorem holds_iff {r : Req} :
    holds n r ↔ none ∉ r ∧ ∀ i, some i ∈ r → i ∈ n := by
  simp [holds,Clear,Option.forall,released]

theorem least_log {a : Log} (clean : none ∉ a.need) (ok : a.solve.2 = some s) :
    Least (covers a) demand (a.solve.1,s) := by
  have clean' : none ∉ a.share := by
    intro h
    simp [Log.solve,h] at ok
  constructor
  · simp only [covers,holds_iff,clean,clean',List.mem_append,solve_share ok,solve_need]
    grind
  · rintro ⟨m,t⟩ h ⟨b,j⟩
    simp only [covers,holds_iff,List.mem_append] at h
    simp only [demand_iff,solve_share ok,solve_need]
    grind

theorem share_possible (a : Log) :
    (∃ p, covers a p) ↔ none ∉ a.need ∧ a.solve.2 ≠ none := by
  constructor
  · rintro ⟨p,h,k,_⟩
    exact ⟨(holds_iff.mp h).1,by simp [Log.solve,(holds_iff.mp k).1]⟩
  · rintro ⟨clean,enabled⟩
    obtain ⟨s,ok⟩ := Option.ne_none_iff_exists'.mp enabled
    exact ⟨_,(least_log clean ok).1⟩

theorem checked {D : Fams} (K : Declared D.sig) {f : Decl}
    (h : inferDirect K f = some (n,some s)) :
    DataOK D {f with share := some s} n ∧
    ∃ a, propose K f = some a ∧ (none ∉ a.need ↔ Least (covers a) demand (n,s)) := by
  refine ⟨sound K h,?_⟩
  obtain ⟨a,p,z⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_,_,eq⟩ := Option.map_eq_some_iff.mp z
  obtain ⟨rfl,q⟩ := Prod.mk.inj eq
  exact ⟨a,p,fun clean => least_log clean q,fun l => (holds_iff.mp l.1.1).1⟩

open Examples

private theorem var_copy {d : Sig} {free : Nat → Bool} :
    Copyable d free (.var i) ↔ free i = true := by
  constructor
  · rintro ⟨t,h,c⟩
    rw [← h.stable (by simp [normal])] at c
    simpa [copies] using c
  · exact fun h => ⟨_,.refl,by simpa [copies] using h⟩

private theorem modes : YutaUsage.Grant.index ≠ YutaUsage.Grant.copied := by decide

private theorem field {m : YutaUsage.Grant}
    (h : DataOK empty {box m with share := some s} n) :
    (Multi m → 0 ∈ n) ∧ (m.consumes = true → 0 ∈ n ∨ 0 ∈ s) := by
  have ok := h.2 _ (List.mem_cons_self ..)
  simp only [box,List.drop_succ_cons,List.drop_zero,RowW] at ok
  obtain ⟨_,_,⟨a,b⟩,_⟩ := ok
  constructor
  · intro hm
    have c := var_copy (i := 0) |>.mp (a hm)
    simpa [paramCtx,pmode,marks,modes] using c
  · intro hm
    have c := var_copy (i := 0) |>.mp (b rfl hm)
    simpa [allowed,granted,paramCtx,pmode,marks,modes,or_comm] using c

theorem box_iff {m : YutaUsage.Grant} :
    DataOK empty {box m with share := some s} n ↔
      (∀ i ∈ n, i < 1) ∧ (∀ i ∈ s, i < 1) ∧
      (Multi m → 0 ∈ n) ∧ (m.consumes = true → 0 ∈ n ∨ 0 ∈ s) := by
  constructor
  · intro h
    exact ⟨h.1.2.2.2.2.1,h.1.2.2.2.1 _ rfl,field h⟩
  rintro ⟨bn,bs,many,paid⟩
  let f := {box m with share := some s}
  let D := empty.opened f n
  let b : Binder := ⟨pmode n 0,.univ 0⟩
  have fd : D.sig.find "Box" = some (declStill f).header := by rfl
  refine ⟨⟨⟨(by decide : "Box" ≠ self),rfl,rfl⟩,?_,?_,?_,bn,?_,?_⟩,?_⟩
  · rfl
  · simp [familyScoped,declStill,rowStill,box,param,Field.still,Field.binding,still,place,
      fixedAt,mapVars,restrictVars,scopedTel,rowClosed,Binder.index,Yuta.Term.motiveTy]
  · intro t eq
    cases eq
    exact bs
  · exact ⟨⟨⟨1,.univ⟩,_,.useUniv⟩,trivial⟩
  · trivial
  · intro r mem
    simp only [box,List.mem_singleton] at mem
    subst r
    simp only [box,List.drop_succ_cons,List.drop_zero,RowW]
    refine ⟨?_,?_,⟨?_,?_⟩,?_,?_⟩
    · simp [QuietW,still,place,Yuta.Decision.Total.avoids]
    · have t : Types D.sig [b] (.var 0) (lift 1 b.ty) := .var (i := 0) (b := b) rfl
      refine ⟨?_,_,.useVar (Nat.zero_lt_succ _)⟩
      simpa [lift,b,mapVars,Field.binding,still,place,paramCtx] using! t
    · intro a
      apply (var_copy (i := 0)).mpr
      simp [paramCtx,pmode,marks,many a]
    · intro _ a
      apply (var_copy (i := 0)).mpr
      simpa [allowed,granted,paramCtx,pmode,marks,modes,or_comm] using paid a
    · simp [Yuta.Decision.Total.earlier,still,place,Yuta.Decision.Total.avoids]
    · have t : Types D.sig [⟨m,.var 0⟩,b] (.var 1) (lift 2 b.ty) := .var (i := 1) (b := b) rfl
      refine ⟨.fam fd (.cons ?_ .nil),_,.useFam fd
        (.useCons (.useVar ?_) (by intro h; contradiction) .useNil) ?_⟩
      · simpa [lift,b,mapVars,Field.binding,still,place,paramCtx,subst,Binder.index] using! t
      · exact Nat.lt_succ_self 1
      · intro j hj t eq
        have e : j = 0 := by have := bn j hj; omega
        subst j
        simp [Scope.at_,place,over] at eq
        subst t
        apply var_copy.mpr
        change 0 ∈ n at hj
        simp [paramCtx,pmode,marks,hj,over]

/-- Minimal marks for a single stored parameter. A multi-use field
requires the mark immediately. Otherwise a paid field requires it only
when the enclosing value is copied. -/
def boxMarks (m : YutaUsage.Grant) : Policy :=
  if Multi m then ([0],[]) else if m.consumes then ([],[0]) else ([],[])

theorem box_least (m : YutaUsage.Grant) :
    Least (fun p : Policy => DataOK empty {box m with share := some p.2} p.1)
      demand (boxMarks m) := by
  constructor
  · apply box_iff.mpr
    unfold boxMarks
    split <;> simp_all <;> split <;> simp_all
  · rintro ⟨n,s⟩ h ⟨b,i⟩
    obtain ⟨_,_,a,c⟩ := box_iff.mp h
    rw [demand_iff,demand_iff]
    unfold boxMarks
    split <;> simp_all <;> split <;> simp_all <;> grind

private theorem smallIndex {D : Fams} {g : Ctx} {as : List Expr} {l : Nat}
    (h : IndexW D g as) (e : as[i]? = some (.univ l)) : False := by
  induction as generalizing i g with
  | nil => simp at e
  | cons a as ih =>
    cases i with
    | succ i => exact ih h.2 e
    | zero =>
      cases (Option.some.inj e : a = .univ l)
      have bad : Types D.sig g (.univ l) (.univ 0) := h.1.1
      obtain ⟨_,o,j⟩ := bad.origin
      cases o with
      | univ => cases j.unique (by simp [normal]) (by simp [normal])

theorem universe_parameter {D : Fams} {f : Decl} {l : Nat} (h : HeadW D f n)
    (e : f.shape.indices[i]? = some (.univ l)) : i < f.params := by
  apply Nat.lt_of_not_ge
  intro le
  apply smallIndex (i := i - f.params) (l := l) h.2.2.2.2.2.2
  rw [List.getElem?_drop,Nat.add_sub_of_le le,e]

/-- This parameter cannot be reclassified as a small index: its type
is itself a universe. Unlike uniformity, full typing detects the difference. -/
theorem box_params {m : YutaUsage.Grant} {p : Nat} {q : Option (List Nat)}
    (h : DataOK empty {box m with params := p, share := q} n) : p = 1 := by
  have bound : p ≤ 1 := paramsBound h.1
  have low : 0 < p := universe_parameter (i := 0) (l := 0) h.1 rfl
  omega

/-- Try each possible prefix once; inferDirect supplies and validates
the two copy conditions. Failure of a proposal is not rejection by DataOK. -/
def fromFamily {D : Fams} (K : Declared D.sig) (key : String) (f : Family) :=
  (List.range (f.indices.length + 1)).filterMap fun p =>
    (inferDirect K ⟨key,p,none,f⟩).map fun out => (p,out)

theorem fromFamily_iff {D : Fams} (K : Declared D.sig) (key : String) (f : Family)
    (p : Nat) (q : Option (List Nat)) :
    (p,n,q) ∈ fromFamily K key f ↔ inferDirect K ⟨key,p,none,f⟩ = some (n,q) := by
  constructor
  · intro h
    obtain ⟨a,_,e⟩ := List.mem_filterMap.mp h
    obtain ⟨v,hv,eq⟩ := Option.map_eq_some_iff.mp e
    cases eq
    exact hv
  · intro h
    have b : p ≤ f.indices.length := paramsBound (sound K h).1
    exact List.mem_filterMap.mpr ⟨p,List.mem_range.mpr (by omega),by simp [h]⟩

theorem fromFamily_sound {D : Fams} {K : Declared D.sig} {key : String} {f : Family}
    {p : Nat} {q : Option (List Nat)} (a : (p,n,q) ∈ fromFamily K key f) :
    DataOK D ⟨key,p,q,f⟩ n :=
  sound K ((fromFamily_iff K key f p q).mp a)

#guard fromFamily K "Seq" (seq .reuse).shape == [(1,[0],some [])]

/- In contrast, a small type supplied by a previous declaration can
serve either role. No constructor equations constrain this empty family. -/
namespace Prefix
def base : Decl := ⟨"Base",0,none,⟨[],[]⟩⟩
def prior := empty.push base []
def item (p : Nat) : Decl := ⟨"Item",p,none,⟨[.fam "Base" []],[]⟩⟩

theorem both : Tabled prior ∧ DataOK prior (item 0) [] ∧ DataOK prior (item 1) [] := by
  have first : DataOK empty base [] := by
    refine ⟨⟨⟨by decide,rfl,rfl⟩,rfl,?_,by simp [base],by simp,trivial,trivial⟩,by simp [base]⟩
    simp [familyScoped,declStill,base,Yuta.Term.motiveTy,fixedAt,mapVars,scopedTel]
  have fd : prior.sig.find "Base" = some (declStill base) := rfl
  have small : SmallW prior [] (.fam "Base" []) :=
    ⟨.fam fd .nil,_,.useFam fd .useNil (by intro i h; cases h)⟩
  have fresh : Fresh prior.sig "Item" := ⟨by decide,rfl,rfl⟩
  have scopeOKHere (p) : familyScoped "Item" (declStill (item p)).shape = true := by
    simp [familyScoped,declStill,item,Yuta.Term.motiveTy,fixedAt,mapVars,scopedTel,
      Binder.index,still,place,placeAll]
  refine ⟨.push Tabled.nil first,?_,?_⟩
  · exact ⟨⟨fresh,rfl,scopeOKHere 0,by simp [item],by simp,trivial,⟨small,trivial⟩⟩,by simp [item]⟩
  · exact ⟨⟨fresh,rfl,scopeOKHere 1,by simp [item],by simp,⟨⟨⟨0,small.1⟩,small.2⟩,trivial⟩,trivial⟩,
      by simp [item]⟩
#guard (fromFamily both.1.table.1 "Item" (item 0).shape).map Prod.fst == [0,1]
end Prefix

#guard [YutaUsage.Grant.index,.copied,.linear,.erased,.ghostReuse,.mixed,.reuse].all
  (fun m => fromFamily K "Box" (box m).shape == [(1,(boxMarks m).1,some (boxMarks m).2)])
#guard fromFamily K "Once" (onceField .linear).shape == [(1,[],none)]

theorem demand_complete {p q : Policy}
    (hp : ∀ i ∈ p.2, i ∉ p.1) (hq : ∀ i ∈ q.2, i ∉ q.1) :
    demand p = demand q ↔
      (∀ i, i ∈ p.1 ↔ i ∈ q.1) ∧ (∀ i, i ∈ p.2 ↔ i ∈ q.2) := by
  constructor
  · intro h
    have first (i : Nat) := congrFun h (false,i)
    have both (i : Nat) := congrFun h (true,i)
    simp only [demand_iff] at first both
    grind
  · rintro ⟨a,b⟩
    funext t
    cases t
    simp only [demand_iff,a,b]

theorem solve_disjoint {a : Log} (h : a.solve.2 = some s) :
    ∀ i ∈ s, i ∉ a.solve.1 := fun _ hi => ((solve_share h).mp hi).2

#print axioms repeat_check
#print axioms share_possible
#print axioms unique_flow
#print axioms timing
#print axioms least_log
#print axioms checked
#print axioms box_iff
#print axioms box_least
#print axioms universe_parameter
#print axioms box_params
#print axioms Prefix.both
#print axioms fromFamily_iff
#print axioms fromFamily_sound
#print axioms demand_complete
#print axioms solve_disjoint

end Yuta.Admission.Requirements
