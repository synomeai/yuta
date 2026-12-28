import Yuta.Surface.Memory
import Yuta.Kernel.Memory.Witness

namespace Tests.Memory
open UK2 OneContext Yuta.Memory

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
private def share := Expr.app (expose (.lam .once reuse (F .many) (twice (F .many)))) (idF .many)
private def shareCode := (Frag.call (.fn reuse (.make (.pack linear linear) [.var 0,.var 0])) [box]).program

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

private def decl (m : YutaUsage.Mode) : Param.Decl :=
  ⟨"N",0,some [],⟨[],[⟨[],[]⟩,⟨[.child m []],[]⟩]⟩⟩
private def N := Expr.fam "N" []
private def zero := Expr.intro "N" 0 []
private def succ (x : Expr) := Expr.intro "N" 1 [x]
private def fold (m : YutaUsage.Mode) :=
  Expr.elim "N" [[],[true]] (.lam .many .index N N)
    [zero,.lam .once (keep m) N (.lam .once m N (.var 0))] (succ (succ zero))

-- Only return a certificate for the exact program exercised by the guards.
private def certify (d : Surface.Kernel) (t ty src : Expr) (p : Program)
    (whole : Whole d.module.items) (gen : Compiles d.fams.sig src p) :
    Option (PLift (Guarantees d.fams.sig src p)) :=
  if ok : d.accepts t ty = true then
    if same : ((scope d.module.items).at_ (d.entry t)).eqb src = true then
      some ⟨by
        have all := Surface.Kernel.memory ok whole
        rw [Expr.eqb_iff _ _ |>.mp same] at all
        exact all.2 p gen⟩
    else none
  else none

private theorem passImage : Compiles empty.fams.sig
    (.app (.lam .once linear (F .once) (.var 0)) (idF .once)) passCode := by
  refine ⟨_,.app (ty := .pi .once linear (F .once) (F .once)) (k := .once)
    (a := F .once) (t := F .once) ?_ (.refl _) (.lam .var) (.keep rfl (.lam .var) .nil),rfl⟩
  rw [Param.flatAct]
  apply Param.Types.lam (.pi .univ .univ)
  simpa [lift,F,U,mapVars] using (Param.Types.var (d := (Param.flat empty.fams.sig).sig)
    (g := [⟨linear,F .once⟩]) (i := 0) (b := ⟨linear,F .once⟩) rfl)

private theorem shareImage : Compiles empty.fams.sig
    (.app (.lam .once reuse (F .many) (twice (F .many))) (idF .many)) shareCode := by
  refine ⟨_,.app (ty := .pi .once reuse (F .many) (pair (F .many))) (k := .once)
    (a := F .many) (t := pair (F .many)) ?_ (.refl _)
    (.lam (.pack (l := F .many) (r := F .many) ?_ (.keep rfl .var (.keep rfl .var .nil))))
    (.keep rfl (.lam .var) .nil),rfl⟩
  · rw [Param.flatAct]
    have h : Param.Types (Param.flat empty.fams.sig).sig [⟨reuse,F .many⟩] (.var 0) (F .many) :=
      by simpa [lift,F,U,mapVars] using (Param.Types.var (d := (Param.flat empty.fams.sig).sig)
        (g := [⟨reuse,F .many⟩]) (i := 0) (b := ⟨reuse,F .many⟩) rfl)
    exact .lam (.pi .univ .univ)
      (.pack (.sigma (.pi .univ .univ) (.pi .univ .univ)) (.refl _) (.cons (by simpa [subst,F,U,mapVars] using h)
        (.cons (by simpa [subst,F,U,mapVars] using h) .nil)))
  · rw [Param.flatAct]; exact .refl _

#guard (certify empty pass (F .once) _ passCode (by simp [empty,Module.empty,Whole]) passImage).isSome
#guard (certify empty share (pair (F .many)) _ shareCode (by simp [empty,Module.empty,Whole]) shareImage).isSome

private def leaf := Frag.make (.intro "N" 0 []) []
private def next (m : YutaUsage.Mode) (x : Frag) := Frag.make (.intro "N" 1 [m]) [x]
private def foldCode (m : YutaUsage.Mode) :=
  (Frag.dispatch "N" (next m (next m leaf))
    [⟨[],[],leaf⟩,⟨[m],[true],.fn (keep m) (.fn m (.var 0))⟩]).program

private theorem foldImage {m : YutaUsage.Mode} (live : m.live = true) :
    Compiles (empty.fams.push (decl m) []).sig (fold m) (foldCode m) := by
  let d := Param.flat (empty.fams.push (decl m) []).sig
  have key : d.sig.find "N" = some (decl m) := rfl
  have base : Erase d [] zero leaf := .intro key (r := ⟨[],[]⟩) rfl .nil
  have step {x e} (h : Erase d [] x e) : Erase d [] (succ x) (next m e) :=
    .intro key (r := ⟨[.child m []],[]⟩) rfl (.keep live h .nil)
  exact ⟨_,.elim key rfl rfl (step (step base))
    (.cons base (.cons (.lam (.lam .var)) .empty)),rfl⟩

private def checkedFold (m : YutaUsage.Mode) (live : m.live = true) : Bool :=
  match dataR (D := empty.fams) Param.Declared.nil (decl m) [] with
  | .isFalse _ => false
  | .isTrue ok =>
    let d : Surface.Kernel := {
      fams := empty.fams.push (decl m) []
      log := .push .nil _ _ ok, module := .empty, needs := ({} : Std.HashMap String Surface.Needs).insert "N" {name := "N"} }
    (certify d (fold m) N _ (foldCode m) (by simp [d,Whole,Module.empty]) (foldImage live)).isSome

#guard checkedFold linear rfl
#guard checkedFold reuse rfl

private def folded (m : YutaUsage.Mode) :=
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

end Tests.Memory
