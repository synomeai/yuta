import Yuta.Kernel.Memory.Path
import Yuta.Kernel.Memory.Prefix

namespace Yuta.Memory
open Model
open YutaUsage (Mode)

variable {s : Nat → Prop} {p : Program} {h w u : World} {a : History}
  {o : Object} {k : Kind} {fs xs : List Slot} {vs : List Value} {v : Value}
  {x y : Emit} {ms : List Mode}

structure Corresponds (s : Nat → Prop) (p : Program) (h : World) (a : History) : Prop where
  size : a.length = h.length
  records : Records s p h a

theorem Corresponds.push (rel : Corresponds s p h a) (shape : Shape p o k)
    (slots : fs = o.slots) (grant : Grant s h.length o) :
    Corresponds s p (h ++ [o]) (a ++ [(k,fs)]) := by
  refine ⟨by simp [rel.size],?_⟩
  intro i l ys e
  by_cases lt : i < a.length
  · rw [List.getElem?_append_left lt] at e
    obtain ⟨b,z,rest⟩ := rel.records _ _ _ e
    rw [rel.size] at lt
    exact ⟨b,by rw [List.getElem?_append_left lt,z],rest⟩
  · rw [List.getElem?_append_right (by omega)] at e
    cases eq : i-a.length with
    | succ => simp [eq] at e
    | zero =>
      have r : i = a.length := by omega
      subst i
      simp at e
      obtain ⟨rfl,rfl⟩ := e
      rw [rel.size]
      exact ⟨o,by simp,shape,slots,grant⟩

def temps (vs : List Value) := vs.map (Slot.mk linear)

theorem SlotsOK.temps (ok : SlotsOK s xs) (vs : List Value) :
    SlotsOK s (Yuta.Memory.temps vs ++ xs) := by
  intro x m
  rcases List.mem_append.mp m with q | q
  · obtain ⟨_,_,rfl⟩ := List.mem_map.mp q
    simp [Allows,linear,reuse]
  · exact ok _ q

def Builds (s : Nat → Prop) (h : World) (x : Emit) (w : World) (vs : List Value) :=
  ∀ (p : Program) (bs : Blocks), (x bs).2 <+: p.blocks →
    ∀ a xs tail, Corresponds s p h a → SlotsOK s xs →
    ∃ z, Corresponds s p w z ∧ Path s p.blocks ⟨a,xs,(x bs).1 ++ tail⟩ ⟨z,temps vs ++ xs,tail⟩

theorem Builds.thenPush (r : Builds s h x u vs) (l : Builds s u y w [v])
    (ext : ∀ bs, bs <+: (y bs).2) :
    Builds s h (do let ops ← x; return ops ++ (← y)) w (v::vs) := by
  intro p bs pre a xs tail rel ok
  obtain ⟨b,d,f⟩ := r p bs ((ext _).trans pre) a xs ((y (x bs).2).1 ++ tail) rel ok
  obtain ⟨c,e,g⟩ := l p (x bs).2 pre b _ tail d (ok.temps vs)
  refine ⟨c,e,?_⟩
  change Path _ _ ⟨_,_,((x bs).1 ++ (y (x bs).2).1) ++ tail⟩ _
  rw [List.append_assoc]
  exact f.trans g

theorem paintTemps (ms : List Mode) (vs : List Value) :
    paint ms (temps vs) = ms.zipWith Slot.mk vs := by
  induction ms generalizing vs with
  | nil => rfl
  | cons m ms ih =>
    cases vs with
    | nil => rfl
    | cons v vs => exact congrArg (List.cons ⟨m,v⟩) (ih vs)

theorem Builds.box {op} (r : Builds s h x u vs)
    (mk : Build op k ms) (len : vs.length = (ms.filter Mode.live).length)
    (shape : ∀ p, Shape p o k) (slots : paintValues ms vs = o.slots)
    (grant : Grant s u.length o) :
    Builds s h (do return (← x) ++ [op]) (u ++ [o]) [.ptr u.length] := by
  intro p bs pre a xs tail rel ok
  obtain ⟨b,d,f⟩ := r p bs pre a xs (op::tail) rel ok
  refine ⟨_,d.push (shape p) (fs := paint (ms.filter Mode.live) (temps vs))
    ((paintTemps _ _).trans slots) grant,?_⟩
  change Path _ _ ⟨_,_,((x bs).1 ++ [op]) ++ tail⟩ _
  rw [List.append_assoc,← d.size]
  refine f.trans (.cons (.new mk (by simpa [temps] using len) ?_) (ok.temps [.ptr b.length]) .nil)
  intro x mem
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem
  rfl

theorem buildsFn {m body A src calls} (s : Nat → Prop) (h : World) :
    Builds s h ((Tree.fn calls m A src body).lower.code [])
      (h ++ [.fn calls m A src body []]) [.ptr h.length] := by
  intro p bs pre a xs tail rel ok
  let out := body.lower.code (Frag.extend [m] []) bs
  let block := out.1 ++ Frag.cleanup (0 + if m.live then 1 else 0)
  change out.2 ++ [block] <+: p.blocks at pre
  have code : closureCode p out.2.length m body [] := by
    obtain ⟨extra,eq⟩ := pre
    refine ⟨bs,rfl,(body.extendsCode _ bs).length_le,?_,?_⟩
    · intro i _ bound
      rw [← eq,List.append_assoc,List.getElem?_append_left bound]
      rfl
    · rw [← eq,List.append_assoc,List.getElem?_append_right (Nat.le_refl _)]
      simp [block,out]
  have grant : Grant s h.length (.fn calls m A src body []) := by simp [Grant,Object.slots]
  refine ⟨_,rel.push (.fn code) (fs := []) rfl grant,?_⟩
  rw [← rel.size]
  exact .cons (.new (args := []) (xs := xs) .closure rfl (by simp)) (ok.temps [.ptr a.length]) .nil

theorem Builds.finish {t : Tree} (q : Builds s [] (t.lower.code []) w [v]) :
    Realizes s t.lower.program w v := by
  obtain ⟨a,rel,path⟩ := q t.lower.program [] (List.prefix_refl _) [] [] []
    ⟨rfl,by simp [Records]⟩ (by simp [SlotsOK])
  rw [List.append_nil] at path
  exact Path.realizes rel.records path

mutual
def Intro : Tree → Prop
  | .imm | .fn .. => True
  | .pair _ _ xs | .node _ _ _ xs => IntroArgs xs
  | _ => False
def IntroArgs : Trees → Prop
  | .nil => True
  | .cons x xs => Intro x ∧ IntroArgs xs
end

theorem Eval.construct {r t out} (q : Eval s h r t w out v) :
    r = [] → Intro t → out = [] ∧ Builds s h (t.lower.code []) w [v] := by
  induction q using Eval.rec
    (motive_2 := fun h r xs w out vs _ => r = [] → IntroArgs xs →
      out = [] ∧ Builds s h (Frag.args xs.lower []) w vs)
    (motive_3 := fun _ _ _ _ _ _ => True)
    (motive_4 := fun _ _ _ _ _ _ _ _ => True)
    (motive_5 := fun _ _ _ _ _ _ _ _ _ _ _ => True) with
  | imm =>
    rintro rfl _
    exact ⟨rfl,fun _ _ _ a _ _ d ok => ⟨a,d,.cons .unit (ok.temps [.unit]) .nil⟩⟩
  | var e _ => rintro rfl; simp at e
  | fn g _ =>
    rintro rfl _
    cases g
    exact ⟨rfl,buildsFn _ _⟩
  | pair _ len grant ih =>
    intro z introArgs
    obtain ⟨eq,r⟩ := ih z introArgs
    exact ⟨eq,r.box .pack len (fun _ => .pair) rfl grant⟩
  | node _ len grant ih =>
    intro z introArgs
    obtain ⟨eq,r⟩ := ih z introArgs
    exact ⟨eq,r.box .intro len (fun _ => .node) rfl grant⟩
  | nil =>
    rename_i z _
    exact ⟨z,fun _ _ _ a _ _ d _ => ⟨a,d,.nil⟩⟩
  | cons _ _ rs l =>
    rename_i z both
    obtain ⟨z',r⟩ := rs z both.2
    obtain ⟨eq,f⟩ := l z' both.1
    refine ⟨eq,?_⟩
    rw [Trees.lower,Frag.args]
    exact r.thenPush f (Tree.extendsCode _ [])
  | _ => intros; first | trivial | contradiction | simp [Intro] at *

theorem introBack {t} (form : Intro t) (q : Eval s [] [] t w [] v) :
    Realizes s t.lower.program w v :=
  (q.construct rfl form).2.finish

end Yuta.Memory
