import Yuta.Kernel.Tables

/-! 同じ Spec を何回でも埋める形(README.md)について、核の側で成り立つ主張。

`is` は Spec の穴の上で1回だけ検査した部品 `Δ ⊢ P`。`fills` が代入 `σ : Γ → Δ` で、新しい順に、
`out` の中で穴に入る項目の番号(古い方から数える)を持つ。 -/
namespace Yuta.Admission.Instances
open Yuta.Term Yuta.Metatheory

/-- 穴には全部、入るものが書いてある。 -/
def Filled (is : List Item) (fills : List (Option Nat)) : Prop :=
  ∀ (i : Nat) (x : Item), is[i]? = some x → x.body = none → ∃ j, fills[i]? = some (some j)

/-- `out` で古い方から `l` 番目の項目の、閉じた値。 -/
def value {D : Fams} (m : Module D) (l : Nat) : Expr := m.scope.sub (m.items.length-1-l)

variable {D : Fams} (T : Table D)

private theorem namesLen (is : List Item) : (scope is).names.length = is.length := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    unfold scope Scope.add
    cases i.body <;> simp [Scope.bind, Scope.put, ih]

/-- 穴に書いた番号だけが元の出力内になければならない。 -/
def InRange (is : List Item) (f : List (Option Nat)) (n : Nat) :=
  ∀ (i : Nat) (x : Item) (j : Nat), is[i]? = some x → x.body = none → f[i]? = some (some j) → j < n

def Droppable (m : Module D) :=
  ∀ (i : Nat) b, m.scope.names[i]? = some b → YutaUsage.Fits b 0

private structure Effect (a : Module D) (is : List Item) (f : List (Option Nat))
    (l : Linked D is) : Prop where
  le : a.items.length ≤ l.out.items.length
  old : Whole a.items → ∀ i, i < a.items.length → value l.out i = value a i
  whole : Whole a.items → Filled is f → Whole l.out.items
  hit : Whole a.items → Filled is f → ∀ (i : Nat) (x : Item) (j : Nat), is[i]? = some x → x.body = none →
    f[i]? = some (some j) → j < a.items.length → l.out.scope.sub (l.ren.to i) = value a j
  free : Droppable a → ∀ i b, l.ren.back i = none → l.out.scope.names[i]? = some b → YutaUsage.Fits b 0

include T in
private theorem more {a : Module D} {is f} {p : Linked D is} {i : Item} {l : Linked D (i::is)}
    (ih : Effect a is f.tail p) (rn : l.ren = p.ren.up) (y : Item)
    (items : l.out.items = y :: p.out.items)
    (defn : i.body ≠ none → y.body ≠ none)
    (hole : ∀ j, i.body = none → f[0]? = some (some j) →
      y.body = some (.var (p.out.items.length-1-j))) :
    Effect a (i::is) f l := by
  have sc : l.out.scope = p.out.scope.add y := by rw [l.out.eq,items,p.out.eq]; rfl
  have tailF : Filled (i::is) f → Filled is f.tail := by
    intro h n x e z
    simpa only [List.getElem?_tail] using h (n+1) x e z
  have body : Filled (i::is) f → ∃ t, y.body = some t := by
    intro h
    by_cases z : i.body = none
    · obtain ⟨j,e⟩ := h 0 i rfl z
      exact ⟨_,hole j z e⟩
    · exact Option.ne_none_iff_exists'.mp (defn z)
  refine ⟨by rw [items,List.length_cons]; exact Nat.le.step ih.le,?_,?_,?_,?_⟩
  · intro w n lt
    have old := ih.old w n lt
    have ln := ih.le
    unfold value at *
    rw [sc,items,List.length_cons,show p.out.items.length + 1 - 1 - n =
      (p.out.items.length - 1 - n) + 1 by omega]
    unfold Scope.add
    cases y.body with
    | some t => exact old
    | none =>
      change lift 1 _ = _
      rw [old,← runShift]
      obtain ⟨_,typed⟩ := ((a.built.stands T).shown (a.items.length-1-n) (by rw [namesLen]; omega)).1
      rw [a.eq]
      exact Yuta.Typing.typedFixed typed _ (by rw [wholeCtx w]; simp)
  · intro w f'
    rw [items]
    obtain ⟨t,e⟩ := body f'
    exact List.forall_mem_cons.mpr ⟨by rw [e]; rfl,ih.whole w (tailF f')⟩
  · intro w f' n x j e z found lt
    rw [rn,sc]
    cases n with
    | zero =>
      have eq : i = x := Option.some.inj e
      subst x
      rw [Scope.add,hole j z found]
      exact ih.old w j lt
    | succ n =>
      obtain ⟨t,eq⟩ := body f'
      rw [Scope.add,eq]
      exact ih.hit w (tailF f') n x j e z (by rwa [List.getElem?_tail]) lt
  · intro drop n b back mem
    rw [rn] at back
    rw [sc] at mem
    cases n with
    | zero => contradiction
    | succ n =>
      apply ih.free drop n b
      · simpa [Ren.up] using back
      · unfold Scope.add at mem
        split at mem <;> exact mem

private theorem effect {a : Module D} {is h f l} (made : linkAll T a is h f = some l) :
    Effect a is f l := by
  induction is generalizing f with
  | nil =>
    cases made
    exact ⟨Nat.le_refl _,fun _ _ _ => rfl,fun w _ => w,
      fun i _ n x j e => by simp at e,fun d i b _ e => d i b e⟩
  | cons i is ih =>
    rw [linkAll,linkEntries,linkSuffix,← linkEntries] at made
    cases prev : linkEntries T a is h.tail f.tail with
    | none => rw [prev] at made; contradiction
    | some pair =>
      obtain ⟨p,fixed⟩ := pair
      rw [prev] at made
      have e := ih (h := h.tail) (f := f.tail) (l := p) (by rw [linkAll,prev]; rfl)
      dsimp only at made
      split at made
      · rename_i j z head
        split at made
        · contradiction
        · rename_i next success
          cases made
          obtain ⟨rn,y,ys,eq,_⟩ := Linked.fillShape success
          refine more T e rn y ys (fun h => (h z).elim) ?_
          intro k _ g
          rw [List.head?_eq_getElem?] at head
          rw [head] at g
          cases g
          exact eq
      · rename_i no
        cases made
        refine more T e rfl i rfl id ?_
        intro j z g
        exact (no j z (by rwa [List.head?_eq_getElem?])).elim

/-- 1. 何回つないでも閉じている。2回目の `out` が1回目の結果である場合を含む。 -/
theorem whole {out : Module D} {is h fills l} (w : Whole out.items) (f : Filled is fills)
    (made : linkAll T out is h fills = some l) : Whole l.out.items := (effect T made).whole w f

/-- 2. 後からつないだものは、前からあるものの値を変えない。1つ目の実体は、2つ目で壊れない。 -/
theorem keeps {out : Module D} {is h fills l} (w : Whole out.items)
    (made : linkAll T out is h fills = some l) :
    out.items.length ≤ l.out.items.length ∧ ∀ i, i < out.items.length → value l.out i = value out i := ⟨(effect T made).le,(effect T made).old w⟩

-- 文脈では、本体のある項目は番号を消費しない。
private def slot : List Item → Nat → Nat
  | [], n => n
  | x::xs, n => match x.body with
    | some _ => slot xs n + 1
    | none => match n with
      | 0 => 0
      | j+1 => slot xs j + 1

private theorem fromHole {is : List Item} {i : Nat} {x : Item} (hx : is[i]? = some x)
    (ox : x.body = none) : ∃ n, (scope is).sub i = .var n ∧ slot is n = i := by
  induction is generalizing i with
  | nil => simp at hx
  | cons y ys ih =>
    cases i with
    | zero =>
      have : y = x := Option.some.inj hx
      subst y
      exact ⟨0,by simp [scope,Scope.add,ox,Scope.bind,up],by simp [slot,ox]⟩
    | succ i =>
      obtain ⟨n,e,a⟩ := ih (i := i) hx
      cases z : y.body with
      | some t => exact ⟨n,by simp [scope,Scope.add,z,Scope.put,Sub.put,e],by simp [slot,z,a]⟩
      | none => exact ⟨n+1,by simp [scope,Scope.add,z,Scope.bind,up,e,lift,mapVars],by simp [slot,z,a]⟩

private theorem toHole {is : List Item} {n : Nat} (lt : n < (scope is).ctx.length) :
    ∃ (i : Nat) (x : Item), is[i]? = some x ∧ x.body = none ∧ (scope is).sub i = .var n := by
  induction is generalizing n with
  | nil => exact (Nat.not_lt_zero n lt).elim
  | cons y ys ih =>
    cases z : y.body with
    | some t =>
      obtain ⟨i,x,h,o,e⟩ := ih (n := n) (by simpa [scope,Scope.add,z,Scope.put] using lt)
      exact ⟨i+1,x,h,o,by simp [scope,Scope.add,z,Scope.put,Sub.put,e]⟩
    | none =>
      cases n with
      | zero => exact ⟨0,y,rfl,z,by simp [scope,Scope.add,z,Scope.bind,up]⟩
      | succ n =>
        obtain ⟨i,x,h,o,e⟩ := ih (n := n) (by simpa [scope,Scope.add,z,Scope.bind] using lt)
        exact ⟨i+1,x,h,o,by simp [scope,Scope.add,z,Scope.bind,up,e,lift,mapVars]⟩

private theorem agree {d : Yuta.Typing.Sig} {g t a} (j : Yuta.Typing.Types d g t a) {s r : Yuta.Metatheory.Sub}
    (h : ∀ i, i < g.length → s i = r i) : run s t = run r t := by
  let cut : Yuta.Metatheory.Sub := fun i => if i < g.length then .var i else .univ 0
  have fixed := Yuta.Typing.typedFixed j cut (fun i l => ite_eq_left l)
  have eq : run s ∘ cut = run r ∘ cut := by
    funext i
    by_cases l : i < g.length
    · simp [cut,l,h i l]
    · simp [cut,l,runUniv]
  calc
    _ = run s (run cut t) := by rw [fixed]
    _ = run r (run cut t) := by rw [runRun,runRun,eq]
    _ = _ := by rw [fixed]

/-- 3. 範囲内の穴に入る値が同じなら、部品内の全項目の値が同じ。
    同じ D 上で表の証拠、構築の証拠が異なってもよい。 -/
theorem coherent {a b : Module D} {is h h' f g l m} {T' : Table D}
    (wa : Whole a.items) (wb : Whole b.items) (ff : Filled is f) (fg : Filled is g)
    (rf : InRange is f a.items.length) (rg : InRange is g b.items.length)
    (la : linkAll T a is h f = some l) (lb : linkAll T' b is h' g = some m)
    (same : ∀ (i : Nat) (x : Item) (j k : Nat), is[i]? = some x → x.body = none →
      f[i]? = some (some j) → g[i]? = some (some k) → value a j = value b k) :
    ∀ i, i < is.length → l.out.scope.sub (l.ren.to i) = m.out.scope.sub (m.ren.to i) := by
  have left := effect T la
  have right := effect T' lb
  obtain ⟨s,_,es⟩ := l.values (left.whole wa ff)
  obtain ⟨r,_,er⟩ := m.values (right.whole wb fg)
  intro i lt
  rw [es,er]
  obtain ⟨_,j⟩ := ((h.built.stands T).shown i (by rwa [namesLen])).1
  apply agree j
  intro n bound
  obtain ⟨p,x,hx,ox,e⟩ := toHole bound
  obtain ⟨j,hj⟩ := ff p x hx ox
  obtain ⟨k,hk⟩ := fg p x hx ox
  have aeq := left.hit wa ff p x j hx ox hj (rf p x j hx ox hj)
  have beq := right.hit wb fg p x k hx ox hk (rg p x k hx ox hk)
  rw [es,e,runVar] at aeq
  rw [er,e,runVar] at beq
  exact aeq.trans ((same p x j k hx ox hj hk).trans beq.symm)

/-- 4. 既存の項目がすべて使用回数ゼロを許せば、利用者の項を移せる。
    項の移送自体には閉性も完全な充足も不要。 -/
theorem client {out : Module D} {us h fills l t a u} (drop : Droppable out)
    (made : linkAll T out us h fills = some l) (j : TermOK D (scope us) t a u) :
    ∃ v, TermOK D (scope l.out.items) (run l.ren.sub t) (run l.ren.sub a) v :=
  ⟨_,l.term T.ready j ((effect T made).free drop)⟩

/-- 5. 型、値、印の区別によらず、異なる穴は異なる自由変数に展開される。 -/
theorem apart {us : List Item} (_b : Built D us) {i j : Nat} {x y : Item} (ne : i ≠ j)
    (hx : us[i]? = some x) (hy : us[j]? = some y) (ox : x.body = none) (oy : y.body = none) :
    ¬ Join ((scope us).at_ (.var i)) ((scope us).at_ (.var j)) := by
  obtain ⟨n,en,an⟩ := fromHole hx ox
  obtain ⟨k,ek,ak⟩ := fromHole hy oy
  simp only [Scope.at_,place,en,ek]
  rintro ⟨z,p,q⟩
  have eq := Expr.var.inj ((Yuta.Typing.starVar p).symm.trans (Yuta.Typing.starVar q))
  exact ne (an.symm.trans ((congrArg (slot us) eq).trans ak))

/-- 同じ核の項を、異なる型の穴の両方で受理することはできない。 -/
theorem noMix {us : List Item} (b : Built D us) {i j : Nat} {x y : Item} (ne : i ≠ j)
    (hx : us[i]? = some x) (hy : us[j]? = some y) (ox : x.body = none) (oy : y.body = none)
    {t u v} (a : TermOK D (scope us) t (.var i) u) :
    ¬ TermOK D (scope us) t (.var j) v :=
  fun c => apart b ne hx hy ox oy (Yuta.Typing.typeUnique a.typed c.typed)

#print axioms noMix
#print axioms whole
#print axioms keeps
#print axioms coherent
#print axioms client
#print axioms apart

namespace Witness

abbrev D₀ : Fams := {sig := {}}
theorem tab : Table D₀ := Log.nil.tabled.table.2
abbrev hole : Item := ⟨.index,.univ 1,none⟩
abbrev body (m : YutaUsage.Mode) : Item := ⟨m,.univ 1,some (.univ 0)⟩

theorem bodyOK (m : YutaUsage.Mode) (ne : m ≠ .copied) : ItemOK D₀ {} (body m) := by
  refine ⟨⟨2,.univ⟩,⟨_,.useUniv⟩,?_⟩
  intro t e
  cases e
  exact ⟨.univ,fun h => (ne h).elim,_,.useUniv,fun _ => Yuta.Typing.reusableZero⟩

def base (m : YutaUsage.Mode) (ne : m ≠ .copied) :=
  Module.grow tab.ready .empty (body m) (bodyOK m ne)
    (saveBody (t := .univ 0) rfl (.pure (Surface.Machine.Direct.absent _ _ _ trivial)) .none .useUniv)
theorem ok (S : Scope) : ItemOK D₀ S hole :=
  ⟨⟨2,.univ⟩,⟨_,.useUniv⟩,fun _ h => by cases h⟩

def preparedOne : Prepared D₀ [hole] := .cons .nil (ok _) (noBody _ rfl)
def prepared : Prepared D₀ [hole,hole] := .cons preparedOne (ok _) (noBody _ rfl)
theorem built : Built D₀ [hole,hole] := prepared.built

private theorem fillable {is} (p : Linked D₀ is) (j : Nat)
    (size : j < p.out.items.length) (v : Yuta.Typing.Types D₀.sig p.out.scope.ctx (p.out.scope.sub j) (.univ 1)) :
    ∃ l, p.fill tab hole (ok _) rfl j = some l := by
  have lt : j < p.out.known.cells.length := by
    rw [p.out.known.length,p.out.eq,namesLen]
    exact size
  unfold Linked.fill
  split
  · rename_i no; rw [List.getElem?_eq_getElem lt] at no; contradiction
  dsimp only
  split
  · rename_i no _
    exfalso
    apply no
    rw [runUniv]
    exact v
  split
  · rename_i no _
    exact (no (fun eq => by cases eq)).elim
  split
  · rename_i no _
    exact (no (fun eq => by cases eq)).elim
  exact ⟨_,rfl⟩

abbrev out := base .index (by decide)
abbrev fs : List (Option Nat) := [some 0,some 0]

theorem closedBase : Whole out.items := by
  change Whole [body .index]
  simp [Whole,body]

theorem canDrop : Droppable out := by
  intro i b e
  rw [out.eq] at e
  change [YutaUsage.Mode.index][i]? = some b at e
  cases i with
  | zero => cases e; decide
  | succ => simp at e

theorem full : Filled [hole,hole] fs := by
  intro i x h _
  refine ⟨0,?_⟩
  match i with
  | 0 | 1 => rfl
  | _+2 => simp at h

theorem range : InRange [hole,hole] fs out.items.length := by
  intro i x j _ _ h
  have mem := List.mem_of_getElem? h
  simp [fs] at mem
  subst j
  exact Nat.zero_lt_succ _

theorem accepted : TermOK D₀ (scope [hole,hole]) (.univ 0) (.univ 1) Yuta.Metatheory.zero := by
  refine ⟨.univ,.useUniv,?_⟩
  intro i b e
  have mem := List.mem_of_getElem? e
  change b ∈ [Binder.index (.univ 0),Binder.index (.univ 0)] at mem
  simp at mem
  subst b
  change YutaUsage.Fits .index 0
  decide

private theorem plug {is} {h : Prepared D₀ is} {f p j l}
    (prev : linkAll tab out is h f = some p)
    (fill : p.fill tab hole (ok _) rfl (p.out.items.length-1-j) = some l) :
    linkAll tab out (hole::is) (h.cons (ok _) (noBody _ rfl)) (some j::f) = some l := by
  obtain ⟨⟨p,fixed⟩,e,rfl⟩ := Option.map_eq_some_iff.mp prev
  rw [linkAll,linkEntries,linkSuffix,← linkEntries]
  simp only [List.tail_cons,show (h.cons (ok _) (noBody hole rfl)).tail = h from rfl,e,List.head?_cons]
  split
  · rename_i miss; cases fill.symm.trans miss
  · rename_i next success
    cases Option.some.inj (fill.symm.trans success)
    rfl

theorem made : ∃ l, linkAll tab out [hole,hole] prepared fs = some l := by
  let z : Linked D₀ [] := ⟨.over out.items.length,out,by rw [out.eq]; exact .empty tab out.built⟩
  obtain ⟨p,ep⟩ := fillable z 0 (Nat.zero_lt_succ _) .univ
  have first : linkAll tab out [hole] preparedOne [some 0] = some p :=
    plug (h := .nil) (f := []) (p := z) rfl ep
  have kept := keeps tab closedBase first
  have last : p.out.scope.sub (p.out.items.length-1-0) = .univ 0 :=
    (kept.2 0 (Nat.zero_lt_succ _)).trans rfl
  obtain ⟨l,el⟩ := fillable p (p.out.items.length-1-0) (by
    have : 1 ≤ p.out.items.length := kept.1
    omega) (by rw [last]; exact .univ)
  exact ⟨l,plug first el⟩

theorem simultaneous :
    Whole out.items ∧ Droppable out ∧ Filled [hole,hole] fs ∧ InRange [hole,hole] fs out.items.length ∧
    (∃ l, linkAll tab out [hole,hole] prepared fs = some l) ∧
    (∀ i j k : Nat, fs[i]? = some (some j) → fs[i]? = some (some k) → value out j = value out k) ∧
    TermOK D₀ (scope [hole,hole]) (.univ 0) (.univ 1) Yuta.Metatheory.zero ∧
    ¬ Join ((scope [hole,hole]).at_ (.var 0)) ((scope [hole,hole]).at_ (.var 1)) := by
  refine ⟨closedBase,canDrop,full,range,made,?_,accepted,
    apart built (x := hole) (y := hole) (by decide) rfl rfl rfl rfl⟩
  intro i j k e f
  cases e.symm.trans f
  rfl

abbrev linear := base (.pass .linear) (by decide)
theorem clientCounter :
    Whole linear.items ∧ Filled [] [] ∧ TermOK D₀ (scope []) (.univ 0) (.univ 1) Yuta.Metatheory.zero ∧
    ∃ l, linkAll tab linear [] .nil [] = some l ∧
      ¬ ∃ v, TermOK D₀ (scope l.out.items) (run l.ren.sub (.univ 0)) (run l.ren.sub (.univ 1)) v := by
  refine ⟨?_,fun i _ h => by simp at h,⟨.univ,.useUniv,fun i b h => by simp [scope,Scope.frame] at h⟩,_,rfl,?_⟩
  · change Whole [body (.pass .linear)]
    simp [Whole,body]
  · rintro ⟨v,h⟩
    rw [runUniv,runUniv] at h
    have a := h.admit
    cases a
    have bad := h.budget 0 ⟨.pass .linear,.univ 0⟩ rfl
    exact (by decide : ¬ YutaUsage.Fits (.pass .linear) 0) bad

abbrev other := Expr.pi .many .index (.univ 0) (.univ 0)
abbrev defn : Item := ⟨.index,.univ 1,some other⟩

theorem okDef : ItemOK D₀ {} defn := by
  refine ⟨⟨2,.univ⟩,⟨_,.useUniv⟩,?_⟩
  intro t e
  cases e
  exact ⟨.pi (l := 1) (r := 1) .univ .univ,(fun h => by cases h),_,
    .usePi (fun h => by cases h) .useUniv .useUniv,fun h => by cases h⟩

abbrev mix := [hole,defn]
def savedDef : Saved D₀ {} defn := saveBody (t := other) rfl
  (.pure (Surface.Machine.Direct.absent _ _ _ trivial)) .none
  (.usePi (fun h => by cases h) .useUniv .useUniv)
def checkedMix : Prepared D₀ mix := .cons (.cons .nil okDef savedDef) (ok _) (noBody _ rfl)
abbrev args (n : Nat) : List (Option Nat) := [some n,none]

theorem coherentCounter :
    Whole out.items ∧ Filled mix (args 1) ∧ Filled mix (args 0) ∧
    (∀ i j k : Nat, (args 1)[i]? = some (some j) → (args 0)[i]? = some (some k) →
      value out j = value out k) ∧
    ∃ l m, linkAll tab out mix checkedMix (args 1) = some l ∧
      linkAll tab out mix checkedMix (args 0) = some m ∧
      ¬ ∀ i, i < mix.length → l.out.scope.sub (l.ren.to i) = m.out.scope.sub (m.ren.to i) := by
  have filled (n) : Filled mix (args n) := by
    intro i x h e
    match i with
    | 0 => exact ⟨_,rfl⟩
    | 1 => cases h; contradiction
    | j+2 => simp [mix] at h
  refine ⟨closedBase,filled 1,filled 0,?_,?_⟩
  · intro i j k e f
    have ej := List.mem_of_getElem? e
    have ek := List.mem_of_getElem? f
    simp [args] at ej ek
    subst j k
    rfl
  · let z : Linked D₀ [] := ⟨.over out.items.length,out,by rw [out.eq]; exact .empty tab out.built⟩
    let p := z.retain tab.ready (fun _ lt => absurd lt (Nat.not_lt_zero _)) defn okDef savedDef
    have at0 : p.out.scope.sub 0 = other := by
      rw [p.out.eq]
      change (scope out.items).at_ other = other
      simp only [other,Scope.at_,place]
    have at1 : p.out.scope.sub 1 = .univ 0 := by rw [p.out.eq]; rfl
    obtain ⟨l,el⟩ := fillable p 0 (by exact Nat.zero_lt_succ _) (by
      rw [at0]; exact .pi (l := 1) (r := 1) .univ .univ)
    obtain ⟨m,em⟩ := fillable p 1 (by exact Nat.succ_lt_succ (Nat.zero_lt_succ _)) (by
      rw [at1]; exact .univ)
    have first : linkAll tab out [defn] (.cons .nil okDef savedDef) [none] = some p := rfl
    refine ⟨l,m,plug first el,plug first em,?_⟩
    have get {q j} (e : p.fill tab hole (ok _) rfl j = some q) :
        q.out.scope.sub (q.ren.to 0) = p.out.scope.sub j := by
      obtain ⟨rn,y,ys,ey,_⟩ := Linked.fillShape e
      rw [rn,q.out.eq,ys,scope,Scope.add,ey,p.out.eq]
      rfl
    intro eq
    have bad := eq 0 (Nat.zero_lt_succ _)
    rw [get el,get em,at0,at1] at bad
    contradiction

#print axioms simultaneous
#print axioms clientCounter
#print axioms coherentCounter
end Witness
end Yuta.Admission.Instances
