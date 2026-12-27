import Yuta.Surface.Paths
import research.Right.Request5

/-! A nonempty table at the split, with different results in the two arms. -/
namespace Right.Retry6
open Surface Surface.Reread Surface.Reread.Derivation UK2 UK3 OneContext.Moves
open Waiting3.Example (N A z nm)
open Flip5 (yes flip flipBody)
open Request5 (v frame tag test)
open Kept3 (s θ live)

set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

def src := Syn.bind {} none (.wild {}) none test
  (.cases {} (nm "tag") "" [(.ctor {} "Z" [],nm "S"),(.ctor {} "S" [],nm "Z")])
def target := Expr.app flip tag
def work (t : Expr) := sameBody {} "run" src N t
def slot : Reread.Waiting := ⟨waitName 0,v,(frame.more N).toFrame,{},Flip5.params,flipBody,A⟩
def kept := frame.keep [slot]
def atValue (x : Expr) := {kept with facts := [(tag,x)]}

theorem request : check deep src N v frame = .error (.open_ tag N [slot]) := by cbv
theorem asks (t) : work t v frame = .error (.open_ tag N [slot]) := by
  unfold work Reread.sameBody
  change Except.bind (check deep src N v frame) _ = _
  rw [request]; rfl

theorem plan : shapes tag N v kept = .ok ([tagShape tag "N" 0,tagShape tag "N" 1],kept) := by cbv

def localTest (x : String) : R Bool := do
  match v.vars.lookup x,slot.view.vars.lookup x with
  | some (t,a),some (u,b) =>
    return (← settle t) == (← settle u) && (← settle a) == (← settle b)
  | none,none => return true
  | _,_ => return false

theorem everyTest {view : View} {c : Case} {f : String → R Bool} {names : List String}
    (one : ∀ x, f x view c = .ok (true,c)) :
    List.allM f names view c = .ok (true,c) := by
  induction names with
  | nil => rfl
  | cons x xs ih =>
    rw [List.allM]
    exact runBind.mpr ⟨_,_,one x,ih⟩

theorem testTrue (q : Expr) (h : q = z ∨ q = yes) (x : String) :
    localTest x v ((atValue q).more N) = .ok (true,(atValue q).more N) := by
  unfold localTest
  change (match v.vars.lookup x,v.vars.lookup x with
    | some (t,a),some (u,b) => do
      return (← settle t) == (← settle u) && (← settle a) == (← settle b)
    | none,none => pure true
    | _,_ => pure false : R Bool) v _ = _
  cases eq : v.vars.lookup x with
  | none => rfl
  | some z' =>
    have mem := lookupMem eq
    simp only [Request5.v,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
    rcases mem with ⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩ <;> rcases h with rfl|rfl <;> cbv

theorem left : check deep src N v (atValue z) = .ok (yes,(atValue z).more N) := by
  cbv
  rw [everyTest]
  · cbv
  · exact testTrue z (.inl rfl)

theorem right : check deep src N v (atValue yes) = .ok (z,(atValue yes).more N) := by
  cbv
  rw [everyTest]
  · cbv
  · exact testTrue yes (.inr rfl)

theorem run : everywhere 256 (work target) v frame = .ok ((),frame) := by
  cbv
  rw [everyTest]
  · cbv
    rw [everyTest]
    · cbv
    · exact testTrue yes (.inr rfl)
  · exact testTrue z (.inl rfl)

inductive Outcome : Facts → Expr → Prop where
  | zero : Outcome [(tag,z)] yes
  | one : Outcome [(tag,yes)] z

theorem quiet (y : Expr) (hy : y = z ∨ y = yes) (r : Expr) (hr : r = z ∨ r = yes) :
    Unused ((atValue y).more N) r := by
  refine .apart (J := fun k => k = freshName 1) ?_ ?_ ?_ ?_
  · rcases hr with rfl|rfl <;> trivial
  · intro f i
    cases List.mem_singleton.mp i
    exact ⟨rfl,by rcases hy with rfl|rfl <;> trivial⟩
  · rintro _ rfl h
    change [waitName 0].contains (freshName 1) = true at h
    exact (by decide : [waitName 0].contains (freshName 1) ≠ true) h
  · intro i h
    apply waitFresh (i := 0) (j := i)
    simpa [Waits,atValue,kept,Case.keep,slot,Case.more,eq_comm] using h

theorem extract {t y} (ok : everywhere 256 (work t) v frame = .ok y) :
    Paths v (ReadSubject v) (ResultAt v frame.next N t Outcome) (atSplit frame) := by
  have read : ReadSubject v (atSplit frame) tag N :=
    ⟨trivial,nm "tag",.var rfl⟩
  refine Paths.opened (everywhereCovers ok) (asks t) plan read ?_
  intro y which e step branch
  rcases List.mem_cons.mp which with rfl | last
  · change Except.ok ((),atValue z) = _ at step
    cases step
    exact .done ⟨yes,3,.zero,by decide,
      leafOfCheck (d := (atValue z).more N) (c := atValue z) branch left
        (quiet z (.inl rfl) yes (.inr rfl))⟩
  · cases List.mem_singleton.mp last
    change Except.ok ((),atValue yes) = _ at step
    cases step
    exact .done ⟨z,3,.one,by decide,
      leafOfCheck (d := (atValue yes).more N) (c := atValue yes) branch right
        (quiet yes (.inr rfl) z (.inl rfl))⟩

def interp (u : Expr) := Reread.SigMap.set θ (freshName 1) u

theorem made : Made Request5.L v frame := by
  have m := Request5.start
  exact ⟨m.known,m.plain,m.fresh,m.parts,m.below,fun _ h => (by cases h),m.typed,m.vars,
    ⟨m.reserved.live,m.reserved.entries,m.reserved.table⟩,m.scope⟩

theorem good {u} (sh : Shut u) (j : El s.fams u N) : Good Request5.L (interp u) s v frame := by
  have g := Kept3.good.more Kept3.made (a := N) (u := u) trivial
    (by simpa [θ,N,Reread.SigMap.act] using j) sh
  apply g.view (v' := v) rfl rfl
  intro x hx
  simp only [Request5.v,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl
  · change El _ ((interp u).act tag) ((interp u).act N)
    simpa [interp,tag,θ,N,Reread.SigMap.set,Reread.SigMap.act] using j
  · change El _ ((interp u).act Request5.arg) ((interp u).act N)
    rw [show (interp u).act Request5.arg = z by cbv,show (interp u).act N = N by cbv]
    exact Kept3.zv
  · have h : El s.fams Request5.ignore Request5.ty :=
      .lam (.pi Flip5.arrow fun _ _ _ => by simpa [N,UK2.subst,mapVars] using Kept3.zv.ty)
        fun _ _ _ => by simpa [z,N,UK2.subst,mapVars] using Kept3.zv
    simpa [interp,θ,A,N,z,Request5.ignore,Request5.ty,Reread.SigMap.set,Reread.SigMap.act] using h

theorem meets {t y u} (ok : everywhere 256 (work t) v frame = .ok y)
    (kt : In Request5.L 0 t) (sh : Shut u) (j : El s.fams u N) :
    ∃ fs r, Holds (interp u) fs ∧ Outcome fs r ∧
      Meets s N ((interp u).act t) ((interp u).act r) := by
  have hN : (interp u).act N = N := by cbv
  have scope : ∀ {d L' r}, Made L' v d → Outcome d.facts r → In L' 0 r := by
    intro d L' r md out
    generalize d.facts = fs at out
    cases out <;> trivial
  obtain ⟨d,L',η,r,out,ext,_,gd,_,cmp⟩ :=
    Paths.meets Kept3.declared rfl (extract ok) made (good sh j) kt trivial
      (by rw [hN]; exact j.ty) scope
  rw [hN] at cmp
  have facts := gd.facts
  generalize d.facts = fs at out facts
  refine ⟨fs,r,?_,out,?_⟩
  · intro f mem
    have sc : In Request5.L 0 f.1 ∧ In Request5.L 0 f.2 := by
      cases out <;> cases List.mem_singleton.mp mem <;> exact ⟨.inr rfl,trivial⟩
    exact (ext.agree sc.1 sc.2).mp (facts f mem)
  · have sc : In Request5.L 0 r := by cases out <;> trivial
    rw [ext.act sc] at cmp
    exact cmp

def marks : Marks :=
  ⟨fun k i x => k = "N" ∧ ((i = 0 ∧ x = "Z") ∨ (i = 1 ∧ x = "S")),fun _ => False⟩

def inputs (arg : Meaning.Val) : List (String × Meaning.Val) :=
  [("tag",arg),("n",.con "Z" []),("h",.fn "M" [] ["unused"] (nm "Z"))]

theorem constructorName {K w i}
    (h : At s marks Waiting3.Example.mods K w (.intro "N" i []) N) :
    ∃ name, w = .con name [] ∧ marks.ctor "N" i name := by
  obtain ⟨name,vs,g,row,rfl,mark,found,tag,args⟩ :=
    At.ofFam (as := []) (as' := []) (ix := []) (ys := []) (k := "N") (k' := "N")
      (j := i) (fun h => h) h
      (by intro g eq; change some Kept3.n = some g at eq; cases eq; rfl) (fun _ => rfl)
  generalize fieldsAt g "N" [] row = fields at args
  cases args
  exact ⟨name,rfl,mark⟩

theorem outcomeAt {u fs r arg J K}
    (facts : Holds (interp u) fs) (out : Outcome fs r)
    (input : At s marks Waiting3.Example.mods J arg u N) :
    ∃ w, Meaning.evalAt Waiting3.Example.mods 32 "M" (inputs arg) src = some w ∧
      At s marks Waiting3.Example.mods K w ((interp u).act r) N := by
  cases out with
  | zero =>
    have eq : Ev ((interp u).act tag) ((interp u).act z) := facts _ (.head _)
    rw [show (interp u).act tag = u by cbv,show (interp u).act z = z by cbv] at eq
    obtain ⟨name,rfl,_,m⟩ := constructorName (i := 0) (input.conv eq.symm (.refl _))
    have : name = "Z" := by simpa using m
    subst name
    refine ⟨.con "S" [],by cbv,?_⟩
    rw [show (interp u).act yes = yes by cbv]
    exact At.con (k := "N") (j := 1) (g := Kept3.n) (r := ⟨[],[]⟩) (as := []) (as' := [])
      (ix := []) (ys := []) ⟨rfl,.inr ⟨rfl,rfl⟩⟩ rfl rfl rfl .nil rfl
  | one =>
    have eq : Ev ((interp u).act tag) ((interp u).act yes) := facts _ (.head _)
    rw [show (interp u).act tag = u by cbv,show (interp u).act yes = yes by cbv] at eq
    obtain ⟨name,rfl,_,m⟩ := constructorName (i := 1) (input.conv eq.symm (.refl _))
    have : name = "S" := by simpa using m
    subst name
    refine ⟨.con "Z" [],by cbv,?_⟩
    rw [show (interp u).act z = z by cbv]
    exact At.con (k := "N") (j := 0) (g := Kept3.n) (r := ⟨[],[]⟩) (as := []) (as' := [])
      (ix := []) (ys := []) ⟨rfl,.inl ⟨rfl,rfl⟩⟩ rfl rfl rfl .nil rfl

theorem retryRight {t y u arg J} (ok : everywhere 256 (work t) v frame = .ok y)
    (kt : In Request5.L 0 t) (sh : Shut u) (j : El s.fams u N)
    (input : At s marks Waiting3.Example.mods J arg u N) (K : Nat) :
    ∃ w, Meaning.evalAt Waiting3.Example.mods 32 "M" (inputs arg) src = some w ∧
      At s marks Waiting3.Example.mods K w ((interp u).act t) N := by
  obtain ⟨fs,r,facts,out,eq⟩ := meets ok kt sh j
  obtain ⟨w,ev,h⟩ := outcomeAt (K := K) facts out input
  exact ⟨w,ev,At.meets eq h⟩

theorem targetScoped : In Request5.L 0 target := by
  refine ⟨?_,.inr rfl⟩
  simp [Flip5.flip,yes,z,N,UK3.In,Ins]

theorem exampleRight {u arg J} (sh : Shut u) (j : El s.fams u N)
    (input : At s marks Waiting3.Example.mods J arg u N) (K : Nat) :
    ∃ w, Meaning.evalAt Waiting3.Example.mods 32 "M" (inputs arg) src = some w ∧
      At s marks Waiting3.Example.mods K w ((interp u).act target) N :=
  retryRight run targetScoped sh j input K

/-- The same split with an irrefutable first pattern. A nonempty table
is present already on entry. No obligation on its denotation occurs
when interpreting the extracted body tree from the original frame. -/
def inspectTag := Syn.cases {} (nm "tag") ""
  [(.wild {},nm "tag"),(.ctor {} "Z" [],nm "Z")]

def inspectWork (t : Expr) := sameBody {} "inspect" inspectTag N t

theorem inspectRun : everywhere 256 (inspectWork tag) v kept = .ok ((),kept) := by cbv

theorem inspectTree {t y} (ok : everywhere 256 (inspectWork t) v kept = .ok y) :
    BodyTree v inspectTag N t frame.next (atSplit frame) := by
  have req : inspectWork t v kept = .error (.open_ tag N [slot]) := by
    have h : check deep inspectTag N v kept = .error (.open_ tag N [slot]) := by cbv
    unfold inspectWork Reread.sameBody
    change Except.bind (check deep inspectTag N v kept) _ = _
    rw [h]; rfl
  have same : kept.keep [slot] = kept := by rfl
  have p : shapes tag N v (kept.keep [slot]) = .ok ([tagShape tag "N" 0,tagShape tag "N" 1],kept) :=
    same.symm ▸ plan
  have read : ReadSubject v (atSplit kept) tag N := ⟨trivial,nm "tag",.var rfl⟩
  have validSyntax : BodySyntax (v.vars.map Prod.fst) inspectTag :=
    .inspect (.var (.head _)) (.var (.head _))
  have each : ∀ x, x = z ∨ x = yes → Covered (inspectWork t) v (atValue x) →
      BodyTree v inspectTag N t frame.next (atSplit (atValue x)) := by
    intro x hx tree
    have h : check deep inspectTag N v (atValue x) = .ok (tag,atValue x) := by
      rcases hx with rfl|rfl <;> cbv
    have unused : Unused (atValue x) tag := by
      refine .apart (J := fun k => k = freshName 1) rfl ?_ ?_ ?_
      · intro f i
        cases List.mem_singleton.mp i
        exact ⟨rfl,by rcases hx with rfl|rfl <;> trivial⟩
      · rintro _ rfl h
        exact (by decide : [waitName 0].contains (freshName 1) ≠ true) h
      · intro i w
        apply waitFresh (i := 0) (j := i)
        simpa [Waits,atValue,kept,Case.keep,slot,eq_comm] using w
    exact BodyTree.checked validSyntax tree h unused
  refine Paths.opened (c := kept) (everywhereCovers ok) req p read ?_
  intro y which e step branch
  rcases List.mem_cons.mp which with rfl | last
  · change Except.ok ((),atValue z) = _ at step
    cases step
    exact each z (.inl rfl) branch
  · cases List.mem_singleton.mp last
    change Except.ok ((),atValue yes) = _ at step
    cases step
    exact each yes (.inr rfl) branch

theorem inspectRight {t y u K N' ρ w} (ok : everywhere 256 (inspectWork t) v kept = .ok y)
    (kt : In Request5.L 0 t) (sh : Shut u) (j : El s.fams u N)
    (env : Reread.Env s marks Waiting3.Example.mods (K+Reread.cost N') (interp u) ρ v.vars)
    (ev : Meaning.evalAt Waiting3.Example.mods N' "M" ρ inspectTag = some w) :
    At s marks Waiting3.Example.mods K w ((interp u).act t) ((interp u).act N) :=
  BodyTree.sound Kept3.declared rfl (inspectTree ok) made (good sh j) kt trivial
    (by rw [show (interp u).act N = N by cbv]; exact j.ty) env ev

#print axioms inspectRun
#print axioms inspectTree
#print axioms inspectRight
#print axioms request
#print axioms run
#print axioms extract
#print axioms meets
#print axioms retryRight
#print axioms exampleRight
end Right.Retry6





