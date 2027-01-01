import Yuta.Ownership_RuleMemory
import Tests.Witnesses

namespace AutoRegion.IssuedMemory.Tests
open Yuta.Term Yuta.Metatheory Yuta.Admission Regions Surface.Machine
open _root_.Tests.ContextExchange _root_.Tests.Witnesses

private def flip (x : Expr) : Expr :=
  .elim "B" [[],[]] (.lam .many .index B B) [tag "B" 1,tag "B" 0] x

-- Run the same checker as the ordinary execution path. The slot chosen
-- by the rule is translated through a non-identity layout.
private def check (xs : List Item) (t a : Expr) : Option (Option Nat) := do
  let ⟨_,log⟩ ← table
  let ok := (founds log).2.ready
  let c ← checked ok xs
  let r ← Direct.checked ok c.known t a
  return target r.consume (fun i => some (13 - i))

private def pair := Expr.sigma many many B B
#guard check [⟨lin,B,none⟩] (.var 0) B == some none
#guard check [⟨lin,B,none⟩] (flip (.var 0)) B == some (some 13)
#guard check [⟨many,B,none⟩] (flip (.var 0)) B == some none
#guard check [⟨lin,pair,none⟩] (.split (.var 0) B (.var 0)) B == some (some 13)
#guard check [⟨lin,B,none⟩,⟨lin,.pi .once lin B B,none⟩] (.app (.var 1) (.var 0)) B ==
  some (some 12)
#guard (check [⟨lin,B,none⟩] (.pack pair (.var 0) (.var 0)) pair).isNone

-- Compare two layouts for the same demand and modes. Shared inputs may
-- alias one another and a field, but not the exclusive outer cell.
private def items : List Item := [⟨lin,pair,none⟩,⟨many,B,none⟩,⟨many,B,none⟩]
private def ctx := scope items
private def term := Expr.split (.var 0) pair (.pack pair (.var 3) (.var 4))

private def issued : Option ((D : Fams) × Issued D ctx term) := do
  let ⟨D,log⟩ ← table
  let ok := (founds log).2.ready
  let c ← checked ok items
  return ⟨D,← Direct.checked ok c.known term pair⟩

private def pay : Uses := fun i => if i < 3 then 1 else 0
private def box : Ref := ⟨0,4⟩
private def field : Ref := ⟨0,8⟩
private def base : Regions.Heap := add (fun _ => none) field ⟨2,[]⟩
private def initial : Mem := fun x => ⟨0,if x = 8 then some 2 else none⟩
private def frame := Research.Ownership.active initial
private def shared := push (some field) (fun _ => none)
private def slots := push (some box) (push (some field) shared)
private def graph := add base box ⟨1,[field,field]⟩
private def mem := Research.Ownership.put initial 4 ⟨0,some 1⟩
private def rights := Research.Ownership.ticket 4 0

private theorem baseFits : Fits {} (fun _ => none) Ref.slot (fun _ => 1) base initial
    Research.Ownership.noneHeld frame := by
  apply start (addOK (by intro _ _ e; contradiction) (by simp))
  intro p n load
  unfold base add at load
  split at load
  · subst p; cases load; rfl
  · contradiction

private theorem sharedFits :
    Fits (scope [⟨many,B,none⟩]) shared Ref.slot (fun _ => 1) base initial
      Research.Ownership.noneHeld frame := by
  apply baseFits.share (b := many) rfl
  rintro q eq _; cases eq; exact ⟨by decide,⟨_,rfl⟩,rfl⟩

private theorem sample : Fits ctx slots Ref.slot (fun _ => 1) graph mem rights frame := by
  have two : Fits (scope [⟨many,B,none⟩,⟨many,B,none⟩]) (push (some field) shared)
      Ref.slot (fun _ => 1) base initial Research.Ownership.noneHeld frame := by
    apply sharedFits.share (b := many) rfl
    rintro q eq _; cases eq; exact ⟨by decide,⟨_,rfl⟩,rfl⟩
  apply two.fresh (p := box) (n := ⟨1,[field,field]⟩) rfl (by unfold used; decide) rfl
  intro q mem
  simp at mem
  subst q
  exact ⟨by decide,⟨_,rfl⟩,rfl⟩

-- The checked split returns the two shared inputs. Its linear shell
-- can be reused immediately while the shared payload stays unchanged.
#guard (issued.map fun r => target r.2.consume (fun i => [4,8,8][i]?)) == some (some 4)

theorem checkedReuse {D} (r : Issued D ctx term) (value : Nat) :
    ∃ m' b, Research.Ownership.Valid m' b frame ∧ (m' 4).value = some value ∧
      m' 8 = mem 8 ∧ b 4 ≠ rights 4 := by
  obtain ⟨m',b,_,ok,val,_,fresh,kept⟩ :=
    reuse r (sample.budget r.budget) (z := 4) rfl value
  exact ⟨m',b,ok,val,kept field ⟨field,.inr ⟨box,_,rfl,by simp⟩,.here⟩,fresh⟩

-- Only change the second slot, keeping the placement and payloads intact.
private def badAlias : Env := fun i => if i = 1 then some box else slots i

example : ¬ Fits ctx badAlias Ref.slot pay graph mem rights frame := by
  intro bad
  have impossible := bad.privateRoot 0 box rfl (by unfold used pay; decide) rfl
    1 box (by unfold used pay; decide) rfl rfl
  contradiction

#print axioms checkedReuse
-- A shared argument may be used linearly by the body. This does not
-- transfer ownership of the caller's slot to the new binder.
private def call (b : YutaUsage.Grant) :=
  Expr.app (.lam .once b B (flip (.var 0))) (.var 0)

#guard check [⟨many,B,none⟩] (call lin) B == some none
#guard check [⟨many,B,none⟩] (call many) B == some none
#guard check [⟨lin,B,none⟩] (call lin) B == some none
#guard (check [⟨lin,B,none⟩] (call many) B).isNone

private def src := scope [⟨many,B,none⟩]
private def inside (b : YutaUsage.Grant) := src.put b (src.at_ (.var 0))

theorem borrow {D} (r : Issued D src (call many)) :
    ∃ v, Admit D (inside many) true (flip (.var 0)) v ∧
      Fits (inside many) (push (some field) shared) Ref.slot v base initial
        Research.Ownership.noneHeld frame := by
  obtain ⟨v,ad,_,_,w⟩ := issuedBeta r (sharedFits.budget r.budget)
  have same : shared ∘ IssuedMemory.alias 0 = push (some field) shared := by
    funext j; cases j <;> rfl
  rw [same] at w
  exact ⟨v,ad,w⟩

-- Moving a linear root keeps exactly the original ticket, even though
-- the substituted environment contains two occurrences of its address.
theorem move {D} (r : Issued D (scope [⟨lin,B,none⟩]) (call lin)) :
    ∃ v, ¬ used v 1 ∧
      Fits ((scope [⟨lin,B,none⟩]).put lin (.var 0))
        (push (some box) (push (some box) (fun _ => none))) Ref.slot v
        (add base box ⟨1,[]⟩) mem rights frame ∧
      Research.Ownership.Valid (retire mem (some 4)) (residual rights (some 4)) frame := by
  let input := push (some box) (fun _ => none)
  have ini : Fits (scope [⟨lin,B,none⟩]) input Ref.slot (fun _ => 1)
      (add base box ⟨1,[]⟩) mem rights frame :=
    baseFits.fresh (p := box) (n := ⟨1,[]⟩) rfl (by unfold used; decide) rfl (by simp)
  obtain ⟨v,ad,last,perm,w⟩ := issuedBeta r (ini.budget r.budget)
  have same : input ∘ IssuedMemory.alias 0 = push (some box) input := by
    funext j; cases j <;> rfl
  rw [same] at w
  obtain ⟨rest,part⟩ := ad.useSplit (i := 0) rfl
  have done := w.discharge (t := flip (.var 0)) (v := rest) perm part last
  have first : used v 0 := by
    rw [part]; apply used.left; simp [used,delta]
  refine ⟨v,?_,w,done.1.valid⟩
  intro bad
  have impossible := w.privateRoot 0 box rfl first rfl 1 box bad rfl rfl
  contradiction

-- The logical head is consumed by elim. Neither the caller's address
-- nor the generation is changed. No free address is a premise.
theorem sharedToLinear {D} (r : Issued D src (call lin)) :
    let P := view src lin 0
    (inside lin).consume (flip (.var 0)) = some 0 ∧
    P.consume (flip (.var 0)) = none ∧
    ∃ v rest, Admit D (inside lin) true (flip (.var 0)) v ∧
      v = plus (delta 0) rest ∧ ¬ used rest 0 ∧
      Fits P (shared ∘ IssuedMemory.alias 0) Ref.slot rest base initial
        Research.Ownership.noneHeld frame := by
  obtain ⟨v,ad,last,perm,w⟩ := issuedBeta r (sharedFits.budget r.budget)
  obtain ⟨skip,rest,part,dead,done⟩ := w.endBorrow ad last perm (i := 0) rfl (by decide)
  exact ⟨rfl,skip,v,rest,ad,part,dead,done⟩

-- The second formal is fed by a name with logical mode linear, but
-- substitution must still trace the permission back to the shared input.
private def nested := Expr.app (.lam .once lin B (call lin)) (.var 0)
#guard check [⟨many,B,none⟩] nested B == some none

theorem forwarded {D} (r : Issued D src nested) :
    let P := view (view src lin 0) lin 0
    P.consume (flip (.var 0)) = none ∧
    ∃ rest, ¬ used rest 0 ∧ Fits P (shared ∘ IssuedMemory.alias 0 ∘ IssuedMemory.alias 0)
      Ref.slot rest base initial Research.Ownership.noneHeld frame := by
  obtain ⟨_,ad,last,perm,w⟩ := issuedBeta r (sharedFits.budget r.budget)
  obtain ⟨_,ad',last',perm',w'⟩ := beta ad last (fun _ => by decide) perm w
  obtain ⟨skip,rest,_,dead,done⟩ := w'.endBorrow ad' last' perm' (i := 0) rfl (by decide)
  exact ⟨skip,rest,dead,done⟩

-- Returning the argument is not an elimination. The caller retains
-- its ticket and the result still denotes the original field.
private def identityCall := Expr.app (.lam .once lin B (.var 0)) (.var 0)
#guard check [⟨many,B,none⟩] identityCall B == some none

theorem returned {D} (r : Issued D src identityCall) :
    ∃ v, used v 0 ∧ (view src lin 0).consume (.var 0) = none ∧
      Fits (view src lin 0) (shared ∘ IssuedMemory.alias 0) Ref.slot v base initial
        Research.Ownership.noneHeld frame ∧
      (shared ∘ IssuedMemory.alias 0) 0 = some field ∧ frame 8 = some 0 := by
  obtain ⟨v,ad,_,_,w⟩ := issuedBeta r (sharedFits.budget r.budget)
  have kept := w.external (i := 0) (p := field) (varPaid ad) rfl (by decide)
  exact ⟨v,varPaid ad,rfl,w,rfl,kept.2⟩

-- A borrowed function can also be the direct operand of app.
private def fnTy := Expr.pi .many lin B B
private def applyHead := Expr.app (.var 0) (tag "B" 0)
private def fnCall := Expr.app (.lam .once lin fnTy applyHead) (.var 0)
#guard check [⟨many,fnTy,none⟩] fnCall B == some none
#guard ((scope [⟨many,fnTy,none⟩]).put lin (.var 0)).consume applyHead == some 0
#guard (view (scope [⟨many,fnTy,none⟩]) lin 0).consume applyHead == none

-- The second name is still needed after the first one is opened.
-- The two fields and the borrowed outer shell can all be shared.
private def pairSrc := scope [⟨many,pair,none⟩]
private def openAndReturn := Expr.split (.var 0) pair (.var 3)
private def aliasCall := Expr.app (.lam .once lin pair openAndReturn) (.var 0)
#guard check [⟨many,pair,none⟩] aliasCall pair == some none

private theorem splitCharge {D S u} (ad : Admit D S true openAndReturn u) :
    u = plus (delta 0) (tail (tail (delta 3))) := by
  cases ad with
  | useSplit _ _ x _ body _ => cases x; cases body; rfl

theorem callerAlias {D} (r : Issued D pairSrc aliasCall) :
    let P := view pairSrc lin 0
    let roots := push (some box) (push (some box) (fun _ => none))
    P.consume openAndReturn = none ∧
    ∃ rest, ¬ used rest 0 ∧ used rest 1 ∧
      Fits P roots Ref.slot rest graph mem Research.Ownership.noneHeld
        (Research.Ownership.active mem) := by
  have baseOK := start sample.ok sample.stored (u := fun _ => 1)
  have ini : Fits pairSrc (push (some box) (fun _ => none)) Ref.slot (fun _ => 1)
      graph mem Research.Ownership.noneHeld (Research.Ownership.active mem) := by
    apply baseOK.share (b := many) rfl
    rintro q eq _; cases eq; exact ⟨by decide,⟨⟨1,[field,field]⟩,rfl⟩,rfl⟩
  obtain ⟨v,ad,last,perm,w⟩ := issuedBeta r (ini.budget r.budget)
  obtain ⟨skip,rest,part,dead,done⟩ := w.endBorrow ad last perm (i := 0) rfl (by decide)
  have still : used rest 1 := by
    have eq := congrFun (part.symm.trans (splitCharge ad)) 1
    simp [plus,delta,tail,YutaUsage.Rig.za] at eq
    unfold used; rw [eq]; decide
  have same : push (some box) (fun _ => none) ∘ IssuedMemory.alias 0 =
      push (some box) (push (some box) (fun _ => none)) := by
    funext j; cases j <;> rfl
  rw [same] at done
  exact ⟨skip,rest,dead,still,done⟩

#print axioms callerAlias
-- A higher-order expression produces the function before the outer call.
private def identityFn := Expr.lam .many lin B (.var 0)
private def selectFn := Expr.split
  (.pack (.sigma many many fnTy fnTy) identityFn identityFn) fnTy (.var 1)
private def indirect := Expr.app selectFn (.var 0)
#guard check [⟨many,B,none⟩] indirect B == some none

theorem indirectReturn {D} (T : Table D) (built : Built D [⟨many,B,none⟩])
    (r : Issued D src indirect) :
    ∃ v, Yuta.Typing.Spends (Yuta.Typing.flat D.sig) src.ctx (.var 0) v ∧
      Fits src shared Ref.slot v base initial Research.Ownership.noneHeld frame ∧
      Present base field ∧ frame (Ref.slot field) = some (initial (Ref.slot field)).gen := by
  have path : Star (src.at_ indirect) (.var 0) := by
    have p : Star selectFn identityFn := by
      unfold selectFn
      refine .cons Red.pair.par ?_
      rw [← runPlug,runVar]; exact .refl
    have closed : src.at_ indirect = indirect := by
      simp [Scope.at_,indirect,selectFn,identityFn,fnTy,B,Yuta.Admission.place,placeAll,
        src,scope,Scope.add,Scope.bind,up,lift,mapVars]
    rw [closed]
    refine (Compute.starApp p (.refl (t := .var 0))).trans (.cons Red.beta.par ?_)
    rw [← runPlug,runVar]; exact .refl
  have perm : Permits src (layout (Yuta.Typing.frame D.sig src.ctx)) := by
    intro i e
    cases i <;> contradiction
  obtain ⟨_,_,v,_,s,_,_,done,_⟩ := transport T built r path perm sharedFits
  obtain ⟨present,_,kept⟩ := done.returned s (p := field) rfl
  exact ⟨v,s,done,present,kept (by decide)⟩

#print axioms indirectReturn

-- Both outer slots are live and share the same physical child.
private theorem needsField {D u} (ad : Admit D ctx true term u) :
    ∃ rem, u = plus (delta 0) rem ∧ used rem 1 ∧ used rem 2 := by
  cases ad with
  | useSplit _ _ x _ body _ =>
    cases x
    cases body with
    | usePack eq _ first second _ _ =>
      cases first; cases second
      simp only [Scope.at_,pair,Yuta.Admission.place] at eq
      obtain ⟨rfl,rfl,_⟩ := eq.sigma
      refine ⟨_,rfl,?_⟩
      simp [used,tail,plus,times,delta,many]
      <;> decide

-- Compose the two physical transitions. The rebuilt graph has two
-- references to the same field and a new generation at the old address.
private def Rebuilt (ty : Expr) (value : Nat) (kept : Uses) :=
    ∃ h' m' a' f',
      Fits (ctx.put lin ty) (push (some box) slots) Ref.slot (Yuta.Metatheory.push 1 kept)
        h' m' a' f' ∧
      h' box = some ⟨value,[field,field]⟩ ∧ (m' 4).value = some value ∧
      a' 4 = some 1 ∧ m' 8 = mem 8

private theorem rebuildWith {D} (r : Issued D ctx term) (value : Nat)
    {spent kept : Uses} (split : r.remaining = plus spent kept) (read : used spent 1) :
    Rebuilt r.ty value kept := by
  have last : ∀ i, ctx.names[i]? = some lin → Last r.cost.den i :=
    fun _ l => linearLast r.budget l
  have w := sample.budget r.budget
  obtain ⟨_,_,f',_,_,_,_,ok⟩ := w.rebuild (T := ctx.put lin r.ty) (p := box) (n := ⟨value,[field,field]⟩)
    (i := 0) (t := term) rfl rfl ((r.residual_iff rfl _).mpr split.symm) last rfl (by
      intro q e
      simp at e
      subst q
      exact ⟨by decide,.inl ⟨1,read,rfl⟩⟩)
  have ticket := (ok.assigned 4).mpr ⟨0,box,rfl,by change YutaUsage.Q.once ≠ .none; decide,rfl,rfl⟩
  obtain ⟨_,g⟩ := ticket
  have current := (Research.Ownership.current ok.valid g).1
  exact ⟨_,_,_,f',ok,by simp [Regions.add],rfl,by rw [g,← current]; rfl,rfl⟩

theorem rebuild {D} (r : Issued D ctx term) (value : Nat) : Rebuilt r.ty value zero := by
  obtain ⟨_,part,read,_⟩ := needsField r.admit
  exact rebuildWith r value (plusZero _).symm ((r.residual_iff rfl _).mp part ▸ read)

-- Transfer slot 1 and leave slot 2 with the continuation. Both refer
-- to address 8, so retaining it cannot depend on address disjointness.
example {D} (r : Issued D ctx term) (value : Nat) :
    ∃ kept, used kept 2 ∧ Rebuilt r.ty value kept := by
  obtain ⟨rem,part,first,second⟩ := needsField r.admit
  have eq : rem = r.remaining := (r.residual_iff rfl _).mp part
  subst rem
  have cut := (Bridge.cut r.remaining (fun i => i == 1) (by
    intro i hit
    obtain rfl := beq_iff_eq.mp hit
    simpa [Bridge.support,used] using first)).1
  exact ⟨_,by simpa [Bridge.select,used] using second,
    rebuildWith r value cut (by simpa [Bridge.select,used] using first)⟩

#print axioms rebuild

-- Drive the real checker, keeping only the local operation. The same
-- address is first occupied, then retired and constructed into again.
private def runRule (xs : List Item) (t a : Expr) (m : Mem := mem)
    (addresses : List Nat := [4,8,8]) : Option Mem := do
  let ⟨_,log⟩ ← table
  let ok := (founds log).2.ready
  let c ← checked ok xs
  let r ← Direct.checked ok c.known t a
  (generate r (scope xs) (fun _ => id)).2 (fun i => addresses[i]?) m 4 33

private def cell (x : Option Mem) := x.map fun m =>
  ((m 4).gen,(m 4).value,(m 8).value)

#guard cell (runRule items term pair) == some (1,none,some 2)
#guard cell (runRule [⟨many,B,none⟩] (flip (.var 0)) B) == some (0,some 1,some 2)
#guard cell (runRule [⟨lin,B,none⟩] (flip (.var 0)) B) == some (1,none,some 2)

-- The logical rule is identical to the preceding linear elimination.
-- The borrowed placement emits the same code and skips retirement.
private def borrowedCell : Option Mem := do
  let ⟨_,log⟩ ← table
  let ok := (founds log).2.ready
  let c ← checked ok [⟨lin,B,none⟩]
  let r ← Direct.checked ok c.known (flip (.var 0)) B
  let p := generate r src (by intro i e; cases i <;> contradiction)
  p.2 (fun _ => some 4) mem 4 33

#guard cell borrowedCell == some (0,some 1,some 2)
#guard cell (runRule [⟨lin,fnTy,none⟩] applyHead B) == some (1,none,some 2)
#guard cell (runRule [⟨lin,B,none⟩] (.var 0) B) == some (0,some 1,some 2)
#guard cell (runRule [] identityFn fnTy initial) == some (0,some 33,some 2)
#guard cell (runRule [] (tag "B" 0) B initial) == some (0,some 33,some 2)
#guard (runRule [] identityFn fnTy mem).isNone
#guard cell (do
  let freed ← runRule items term pair
  runRule [⟨many,B,none⟩] (.pack pair (.var 0) (.var 0)) pair freed [8]) ==
    some (1,some 33,some 2)
#print axioms move
#print axioms borrow
#print axioms sharedToLinear
#print axioms forwarded
#print axioms returned
end AutoRegion.IssuedMemory.Tests
