import Yuta.Ownership_Memory_Acceptance
import Yuta.Ownership_Memory_Witness

namespace Tests.Memory
open Yuta.Term Yuta.Admission Yuta.Memory

private def empty : Surface.Kernel := { log := .nil, module := .empty }
private def U := Expr.univ 1
private def F (k : YutaUsage.Calls) := Expr.pi k linear U U
private def idF (k : YutaUsage.Calls) := Expr.lam k linear U (.var 0)
-- The inner application disappears in place. The outer beta step remains.
private def expose (fn : Expr) := Expr.app (.lam .once .index U fn) (.univ 0)
private def pass := Expr.app (expose (.lam .once linear (F .once) (.var 0))) (idF .once)
private def box := Frag.fn linear (.var 0)
private def passCode := (Frag.call box [box]).program

#guard empty.accepts pass (F .once)
#guard match run 16 (init passCode) with
  | .done [some ⟨.fn _ _,[],none⟩,none] (.ptr 0) => true
  | _ => false

private def pair (T : Expr) := Expr.sigma linear linear T T
private def twice (T : Expr) := Expr.pack (pair T) (.var 0) (.var 0)
private def duplicate := Expr.lam .once reuse (F .many) (twice (F .many))
private def duplicateCode (x : Frag) :=
  (Frag.call (.fn reuse (.make (.pack linear linear) [.var 0,.var 0])) [x]).program
private def share := Expr.app (expose duplicate) (idF .many)
private def shareCode := duplicateCode box

#guard empty.accepts share (pair (F .many))
#guard match run 4 (init shareCode) with
  | .active s => (s.heap[0]?.join.bind Box.refs) == some 2
  | _ => false
#guard match run 32 (init shareCode) with
  | .done [some ⟨.fn _ _,[],some 2⟩,none,some ⟨.pair,[⟨_,.ptr 0⟩,⟨_,.ptr 0⟩],none⟩] (.ptr 2) => true
  | _ => false

#guard !empty.accepts (.lam .once linear U (twice U)) (.pi .once linear U (pair U))
#guard !empty.accepts (.lam .once linear U (.univ 0)) (.pi .once linear U U)
-- Asks distinguishes the two domains even though both bodies use the argument once.
#guard empty.accepts (.lam .once reuse (F .many) (.var 0)) (.pi .once reuse (F .many) (F .many))
#guard !empty.accepts (.lam .once reuse (F .once) (.var 0)) (.pi .once reuse (F .once) (F .once))

private def decl (m : YutaUsage.Grant) : Yuta.Typing.Decl :=
  ⟨"N",0,some [],⟨[],[⟨[],[]⟩,⟨[.child m []],[]⟩]⟩⟩
private def N := Expr.fam "N" []
private def zero := Expr.intro "N" 0 []
private def succ (x : Expr) := Expr.intro "N" 1 [x]
private def fold (m : YutaUsage.Grant) :=
  Expr.elim "N" [[],[true]] (.lam .many .index N N)
    [zero,.lam .once (keep m) N (.lam .once m N (.var 0))] (succ (succ zero))

-- Only return a certificate for the exact program exercised by the guards.
private def certify (d : Surface.Kernel) (t ty src : Expr) (p : Program)
    (whole : Whole d.module.items) (gen : Compiles d.fams.sig src p) :
    Option (PLift (Guarantees d.fams.sig src p)) :=
  if ok : d.accepts t ty = true then
    if same : ((scope d.module.items).at_ (d.entry t)).eqb src = true then
      some ⟨by
        have all := Surface.Kernel.referenceMemory ok whole
        rw [Expr.eqb_iff _ _ |>.mp same] at all
        exact all.2 p gen⟩
    else none
  else none

private theorem passImage : Compiles empty.fams.sig
    (.app (.lam .once linear (F .once) (.var 0)) (idF .once)) passCode := by
  refine ⟨_,.app (ty := .pi .once linear (F .once) (F .once)) (k := .once)
    (a := F .once) (t := F .once) ?_ (.refl _) (.lam .var) (.keep rfl (.lam .var) .nil),rfl⟩
  rw [Yuta.Typing.flatAct]
  apply Yuta.Typing.Derivation.lam (.pi .univ .univ)
  simpa [lift,F,U,mapVars] using (Yuta.Typing.Derivation.var (d := (Yuta.Typing.flat empty.fams.sig).sig)
    (g := [⟨linear,F .once⟩]) (i := 0) (b := ⟨linear,F .once⟩) rfl)

private theorem shareImage {x e} (arg : Erase (Yuta.Typing.flat empty.fams.sig) [] x e) :
    Compiles empty.fams.sig (.app duplicate x) (duplicateCode e) := by
  refine ⟨_,.app (ty := .pi .once reuse (F .many) (pair (F .many))) (k := .once)
    (a := F .many) (t := pair (F .many)) ?_ (.refl _)
    (.lam (.pack (l := F .many) (r := F .many) ?_ (.keep rfl .var (.keep rfl .var .nil))))
    (.keep rfl arg .nil),rfl⟩
  · rw [Yuta.Typing.flatAct]
    have h : Yuta.Typing.Types (Yuta.Typing.flat empty.fams.sig).sig [⟨reuse,F .many⟩] (.var 0) (F .many) :=
      by simpa [lift,F,U,mapVars] using (Yuta.Typing.Derivation.var (d := (Yuta.Typing.flat empty.fams.sig).sig)
        (g := [⟨reuse,F .many⟩]) (i := 0) (b := ⟨reuse,F .many⟩) rfl)
    exact .lam (.pi .univ .univ)
      (.pack (.sigma (.pi .univ .univ) (.pi .univ .univ)) (.refl _) (.cons (by simpa [subst,F,U,mapVars] using h)
        (.cons (by simpa [subst,F,U,mapVars] using h) .nil)))
  · rw [Yuta.Typing.flatAct]; exact .refl _

#guard (certify empty pass (F .once) _ passCode (by simp [empty,Module.empty,Whole]) passImage).isSome
#guard (certify empty share (pair (F .many)) _ shareCode (by simp [empty,Module.empty,Whole])
  (shareImage (x := idF .many) (.lam .var))).isSome

private def leaf := Frag.make (.intro "N" 0 []) []
private def next (m : YutaUsage.Grant) (x : Frag) := Frag.make (.intro "N" 1 [m]) [x]
private def foldCode (m : YutaUsage.Grant) :=
  (Frag.dispatch "N" (next m (next m leaf))
    [⟨[],[],leaf⟩,⟨[m],[true],.fn (keep m) (.fn m (.var 0))⟩]).program

private theorem foldImage {m : YutaUsage.Grant} (live : m.live = true) :
    Compiles (empty.fams.push (decl m) []).sig (fold m) (foldCode m) := by
  let d := Yuta.Typing.flat (empty.fams.push (decl m) []).sig
  have key : d.sig.find "N" = some (decl m) := rfl
  have base : Erase d [] zero leaf := .intro key (r := ⟨[],[]⟩) rfl .nil
  have step {x e} (h : Erase d [] x e) : Erase d [] (succ x) (next m e) :=
    .intro key (r := ⟨[.child m []],[]⟩) rfl (.keep live h .nil)
  exact ⟨_,.elim key rfl rfl (step (step base))
    (.cons base (.cons (.lam (.lam .var)) .empty)),rfl⟩

private def checkedFold (m : YutaUsage.Grant) (live : m.live = true) : Bool :=
  match dataR (D := empty.fams) Yuta.Typing.Declared.nil (decl m) [] with
  | .isFalse _ => false
  | .isTrue ok =>
    let d : Surface.Kernel := {
      fams := empty.fams.push (decl m) []
      log := .push .nil _ _ ok, module := .empty, needs := ({} : Std.HashMap String Surface.Needs).insert "N" {name := "N"} }
    (certify d (fold m) N _ (foldCode m) (by simp [d,Whole,Module.empty]) (foldImage live)).isSome

#guard checkedFold linear rfl
#guard checkedFold reuse rfl

private def folded (m : YutaUsage.Grant) :=
  match run 128 (init (foldCode m)) with
  | .done h (.ptr i) => h.length == 8 && (h.filterMap id).length == 1 && i == 7 &&
      match h[i]?.join with | some ⟨.node "N" 0,[],_⟩ => true | _ => false
  | _ => false

#guard folded linear
#guard folded reuse

-- A reusable definition of once type is expanded separately at each use.
#guard match empty.extend "id" ReusedName.it id with
  | some d =>
    let t := Expr.pack ReusedName.S (.global "id") (.global "id")
    d.accepts t ReusedName.S &&
      (scope d.module.items).at_ (d.entry t) == Expr.pack ReusedName.S ReusedName.f ReusedName.f &&
      match run 4 (init ReusedName.p) with
      | .done [some _,some _,some b] (.ptr 2) => Model.vals b.fields == [.ptr 1,.ptr 0]
      | _ => false
  | none => false

-- At step six the returned closure is live and its only capture is Token.
private def closeToken := Expr.lam .once linear Token.ty (.lam .once .index U (.var 1))
private def capture := Expr.app (expose closeToken) Token.value
private def captureTy := Expr.pi .once .index U Token.ty
private def captureCode :=
  (Frag.call (.fn linear (.fn .index (.var 1))) [Token.tree.lower]).program

private theorem captureImage :
    Compiles Token.data.sig (.app closeToken Token.value) captureCode := by
  refine ⟨_,.app (ty := .pi .once linear Token.ty captureTy) (k := .once)
    (a := Token.ty) (t := captureTy) ?_ (.refl _) (.lam (.lam .var))
    (.keep rfl (.intro Token.found (r := ⟨[],[]⟩) rfl .nil) .nil),rfl⟩
  rw [Yuta.Typing.flatAct]
  apply Yuta.Typing.Derivation.lam (.fam Token.found .nil)
  apply Yuta.Typing.Derivation.lam .univ
  simpa [lift,Token.ty,U,mapVars] using (Yuta.Typing.Derivation.var (d := Token.data.sig)
    (g := [⟨.index,U⟩,⟨linear,Token.ty⟩]) (i := 1) (b := ⟨linear,Token.ty⟩) rfl)

open Yuta.Memory.Model

private def ExclusiveAt (s : State) (i : Nat) :=
  ∃ b, cell (heapOf s) i = some b ∧ b.refs = none ∧ incoming (heapOf s) (roots s) i = 1

-- Inspect only the addresses and the edge. Both counts and both reference
-- representations follow from D, including the one for the enclosing closure.
private theorem captureOwned
    (g : Guarantees Token.data.sig (.app closeToken Token.value) captureCode) :
    ExclusiveAt (run 6 (init captureCode)) 0 ∧ ExclusiveAt (run 6 (init captureCode)) 2 := by
  obtain ⟨names,ty,_,own⟩ := g.2.2.2.2
  have facts := own 6
  have shape : ∃ f a b, run 6 (init captureCode) = .active f ∧
      cell f.heap 0 = some a ∧ a.kind = .node "Token" 0 ∧
      cell f.heap 2 = some b ∧ Value.ptr 0 ∈ vals b.fields :=
    ⟨_,_,_,rfl,rfl,rfl,rfl,.head _⟩
  obtain ⟨f,a,b,step,child,kind,parent,edge⟩ := shape
  rw [step] at facts ⊢
  obtain ⟨typed,allowed,unique⟩ := facts
  have token := typed.exclusiveNode child kind Token.found rfl
  have fn : ¬ shareAt Token.data.sig ty 2 :=
    fun cp => token (allowed.2 2 b parent cp 0 edge)
  exact ⟨⟨a,child,unique 0 a child token⟩,⟨b,parent,unique 2 b parent fn⟩⟩

private def checkCapture : Bool :=
  match dataR (D := Token.base) Yuta.Typing.Declared.nil Token.decl [] with
  | .isFalse _ => false
  | .isTrue ok =>
    let d : Surface.Kernel := {
      fams := Token.data, log := .push .nil _ _ ok, module := .empty
      needs := ({} : Std.HashMap String Surface.Needs).insert "Token" {name := "Token"} }
    let cert := certify d capture captureTy _ captureCode (by simp [d,Whole,Module.empty]) captureImage
    (cert.map fun g => PLift.up (captureOwned g.down)).isSome

#guard checkCapture
#guard match run 6 (init captureCode) with
  | .active f => match f.heap with
    | [some ⟨.node "Token" 0,[],_⟩,none,some ⟨.fn .index _,[⟨_,.ptr 0⟩],_⟩] => true
    | _ => false
  | _ => false
#guard match run 16 (init captureCode) with
  | .done [some _,none,some _] (.ptr 2) => true
  | _ => false

-- A many closure captures a reusable identity. Both fields point to the
-- same closure, whose environment still points to the identity.
private def wrap := Expr.lam .once reuse (F .many)
  (.lam .many linear U (.app (.var 1) (.var 0)))
private def wrapped := Expr.app (expose duplicate) (.app (expose wrap) (idF .many))
private def wrapCode := Frag.call (.fn reuse (.fn linear (.call (.var 1) [.var 0]))) [box]

private theorem wrappedImage :
    Compiles empty.fams.sig (.app duplicate (.app wrap (idF .many))) (duplicateCode wrapCode) := by
  let g : Ctx := [⟨linear,U⟩,⟨reuse,F .many⟩]
  have fn : Yuta.Typing.Types (Yuta.Typing.flat empty.fams.sig).sig g (.var 1) (F .many) := by
    simpa [lift,F,U,mapVars] using (Yuta.Typing.Derivation.var (d := (Yuta.Typing.flat empty.fams.sig).sig)
      (g := g) (i := 1) (b := ⟨reuse,F .many⟩) rfl)
  apply shareImage
  refine .app (ty := .pi .once reuse (F .many) (F .many)) (k := .once)
    (a := F .many) (t := F .many) ?_ (.refl _)
    (.lam (.lam (.app (ty := F .many) (k := .many) (a := U) (t := U) ?_
      (.refl _) .var (.keep rfl .var .nil)))) (.keep rfl (.lam .var) .nil)
  · rw [Yuta.Typing.flatAct]
    apply Yuta.Typing.Derivation.lam (.pi .univ .univ)
    apply Yuta.Typing.Derivation.lam .univ
    have x : Yuta.Typing.Types (Yuta.Typing.flat empty.fams.sig).sig g (.var 0) U := by
      simpa [lift,U,mapVars] using (Yuta.Typing.Derivation.var (d := (Yuta.Typing.flat empty.fams.sig).sig)
        (g := g) (i := 0) (b := ⟨linear,U⟩) rfl)
    simpa [g,F,U,subst,mapVars] using (Yuta.Typing.Derivation.app fn (.refl _) (x := .var 0)
      (.cons (by simpa [U,subst,mapVars] using x) .nil))
  · simpa only [Yuta.Typing.flatAct] using fn

#guard (certify empty wrapped (pair (F .many)) _ (duplicateCode wrapCode)
  (by simp [empty,Module.empty,Whole]) wrappedImage).isSome
#guard match run 6 (init (duplicateCode wrapCode)) with
  | .active f => (f.heap[0]?.join.bind Box.refs) == some 2
  | _ => false
#guard match run 64 (init (duplicateCode wrapCode)) with
  | .done [some _,none,some ⟨.fn _ _,[⟨_,.ptr 0⟩],some 2⟩,none,
      some ⟨.pair,[⟨_,.ptr 2⟩,⟨_,.ptr 2⟩],none⟩] (.ptr 4) => true
  | _ => false

end Tests.Memory
