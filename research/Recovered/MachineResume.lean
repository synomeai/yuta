import research.RequirementRefinement

/-! 保存の前後で同じ値を指すことと、実行に沿って対応が続くこと。 -/
namespace Resume
open PolicyRefinement Yuta.Decision.Refinement Yuta.Relational
variable {S T M A O B : Type}

/-- 実行を射影する。終状態の対応と、そこからの任意の続きの包含を同時に残す。 -/
theorem project {p : Policy S A O} {r : Policy M A O} {H : S → M → Prop}
    (sim : Sim p r Eq Eq H) {s m h t} (start : H s m) (run : Run p s h t) :
    ∃ n, Run r m h n ∧ H t n ∧ Incl p t r n := by
  induction h generalizing s m with
  | nil =>
    cases (show s = t from run)
    exact ⟨m, rfl, start, sim.included start⟩
  | cons e h ih =>
    obtain ⟨u, step, rest⟩ := run
    obtain ⟨_, v, step', rfl, atV⟩ := sim s m start e.1 _ rfl e.2 u step
    obtain ⟨n, tail, hn, inc⟩ := ih atV rest
    exact ⟨n, ⟨v, step', tail⟩, hn, inc⟩

/-- Compose two steps of refinement when both sides see the same inputs and outputs. -/
theorem composeEq {p : Policy S A O} {r : Policy M A O} {q : Policy T A O}
    {H : S → M → Prop} {K : M → T → Prop}
    (left : Sim p r Eq Eq H) (right : Sim r q Eq Eq K) :
    Sim p q Eq Eq (seq H K) := by
  rintro x y rel a _ rfl o x' step
  obtain ⟨_, y', response, ⟨_, rfl, rfl⟩, rel'⟩ :=
    left.compose right x y rel a a ⟨a, rfl, rfl⟩ o x' step
  exact ⟨o, y', response, rfl, rel'⟩

/-- 新版から仕様を経て旧版へ。移行直後だけでなく、任意の接頭部の後でも使える。 -/
theorem across {p : Policy S A O} {q : Policy T A O} {r : Policy M A O}
    {H : S → M → Prop} {K : T → M → Prop}
    (left : Sim r p Eq Eq (flip H)) (right : Sim q r Eq Eq K)
    {s t m h u} (hs : H s m) (ht : K t m) (run : Run q t h u) :
    ∃ v, Run p s h v ∧ seq K (flip H) u v ∧ Incl q u p v := by
  exact project (composeEq right left) ⟨m, ht, hs⟩ run

/-- Stock.steps と Stock.saves を全域的な機械に対して読んだもの。
同じ一歩の等式から、どちら向きの Sim も得られる。 -/
theorem stock {f : Machine S A O} {spec : Machine M A O} {H : S → M → Prop}
    {save : S → M}
    (steps : ∀ s m, H s m → ∀ a, ∃ t, f s a = ((spec m a).1, t) ∧ H t (spec m a).2)
    (saves : ∀ s m, H s m → save s = m) :
    Sim (graph f) (graph spec) Eq Eq H ∧ Sim (graph spec) (graph f) Eq Eq (flip H) ∧
    (∀ s m n, H s m → H s n → m = n) := by
  refine ⟨?_, ?_, fun s m n hm hn => (saves s m hm).symm.trans (saves s n hn)⟩
  · rintro s m h a _ rfl o u (step : f s a = (o, u))
    obtain ⟨t, eq, k⟩ := steps s m h a
    cases (eq.symm.trans step)
    exact ⟨_, _, rfl, rfl, k⟩
  · rintro m s h a _ rfl o n (step : spec m a = (o, n))
    obtain ⟨t, eq, k⟩ := steps s m h a
    rw [step] at eq k
    exact ⟨o, t, eq, rfl, k⟩

/-- 版 `p` の状態が表す値(`H`)を保存し、版 `q` がそこから作り直す移行。
`write` は古い版、`read` は新しい版のもの。 -/
def moved (H : S → M → Prop) (write : M → B) (read : B → Option M) (resume : M → T) (s : S) (t : T) : Prop :=
  ∃ m n, H s m ∧ read (write m) = some n ∧ t = resume n

/-- 1. 各版が仕様 `r` とだけ比べてあれば、版の組ごとの証明なしに移行は安全。
back は新しい版の read と古い版の write を組み合わせた条件。 -/
theorem star {p : Policy S A O} {q : Policy T A O} {r : Policy M A O}
    {H : S → M → Prop} {K : T → M → Prop} {write : M → B} {read : B → Option M} {resume : M → T}
    (left : Sim r p Eq Eq fun m s => H s m) (right : Sim q r Eq Eq K)
    (back : ∀ m, read (write m) = some m) (resumes : ∀ m, K (resume m) m) :
    Safe p (moved H write read resume) q := by
  rintro s _ ⟨m, n, hs, decoded, rfl⟩
  cases Option.some.inj ((back m).symm.trans decoded)
  exact (composeEq right left).included ⟨m, resumes m, hs⟩

/-- 版の列。`cons` は値 `m` を表す状態から始めた1つの版の履歴。 -/
inductive Chain (r : Policy M A O) : M → List (List (A × O)) → Prop
  | nil {m} : Chain r m []
  | cons {m n h hs} {S : Type} {p : Policy S A O} {H : S → M → Prop} {s t : S} :
      Sim p r Eq Eq H → (∀ s m n, H s m → H s n → m = n) → H s m → Run p s h t → H t n → Chain r n hs → Chain r m (h::hs)

/-- 2. 何回止めて、どの版で再開しても、全体の応答は、止めなかった仕様の1つの履歴になる。
`H` が状態ごとに値を1つに決めることがないと、保存した `n` が履歴の後の値と違ってよいので、壊れ得る。 -/
theorem chain {r : Policy M A O} {m hs} (c : Chain r m hs) : Hist r m hs.flatten := by
  induction c with
  | nil => trivial
  | cons sim one start run saved _ ih =>
    obtain ⟨n, trace, hn, _⟩ := project sim start run
    cases one _ _ _ hn saved
    exact trace.append ih

/-- 空区間でも二つの値を取り違えられる。後半は仕様そのものを実行する。 -/
theorem ambiguous :
    ∃ (p : Policy Unit Unit Bool) (r : Policy Bool Unit Bool) (H : Unit → Bool → Prop)
      (h k : List (Unit × Bool)),
      Sim p r Eq Eq H ∧ H () false ∧ Run p () h () ∧ H () true ∧
      Chain r true [k] ∧ ¬ Hist r false (h ++ k) := by
  let r : Policy Bool Unit Bool := fun s _ o t => s = true ∧ o = true ∧ t = false
  refine ⟨fun _ _ _ _ => False, r, fun _ _ => True, [], [((),true)],
    ?_, trivial, rfl, trivial, ?_, ?_⟩
  · intro _ _ _ _ _ _ _ _ impossible
    exact impossible.elim
  · refine Chain.cons (p := r) (H := Eq) (s := true) (t := false) (n := false)
      ?_ (fun _ _ _ a b => a.symm.trans b) rfl ⟨false, ⟨rfl,rfl,rfl⟩, rfl⟩ rfl .nil
    rintro _ _ rfl _ _ rfl o t st
    exact ⟨o, t, st, rfl, rfl⟩
  · rintro ⟨_, ⟨bad, _⟩, _⟩
    cases bad

/-- 保存先と、動いている間の値。`none` は止まっていること。 -/
structure World (M B : Type) where
  file : B
  live : Option M
inductive Event (A : Type) where
  | ask (a : A) | save (reaches : Bool) | die | begin

/-- `save true` は付け替えまで済んだこと、`save false` は済む前に落ちたこと。どちらでも止まる。 -/
def event (next : M → A → M) (write : M → B) (read : B → Option M) (w : World M B) : Event A → World M B
  | .ask a => {w with live := w.live.map (next · a)}
  | .save true => match w.live with | some m => ⟨write m,none⟩ | none => w
  | .save false | .die => {w with live := none}
  | .begin => match w.live with | some _ => w | none => {w with live := read w.file}

/-- 最後に済んだ保存の値と、今の値。 -/
def event' (next : M → A → M) (w : M × Option M) : Event A → M × Option M
  | .ask a => (w.1,w.2.map (next · a))
  | .save true => match w.2 with | some m => (m,none) | none => w
  | .save false | .die => (w.1,none)
  | .begin => (w.1,some (w.2.getD w.1))

/-- 保存済みの値と動作中の値が一致する関係を、イベント列の先頭から保つ。 -/
theorem survives (next : M → A → M) (write : M → B) (read : B → Option M)
    (back : ∀ m, read (write m) = some m) (es : List (Event A)) (m : M) :
    let w := es.foldl (event next write read) ⟨write m,none⟩
    let v := es.foldl (event' next) (m,none)
    read w.file = some v.1 ∧ w.live = v.2 := by
  let R := fun (w : World M B) (v : M × Option M) =>
    read w.file = some v.1 ∧ w.live = v.2
  suffices ∀ w v, R w v → R (es.foldl (event next write read) w) (es.foldl (event' next) v) from
    this _ _ ⟨back m, rfl⟩
  induction es with
  | nil => exact fun _ _ h => h
  | cons e es ih =>
    rintro ⟨file,live⟩ ⟨saved,cur⟩ ⟨decoded, same⟩
    change live = cur at same
    change read file = some saved at decoded
    subst cur
    apply ih
    cases e with
    | ask | die => exact ⟨decoded, rfl⟩
    | save reached =>
      cases reached with
      | false => exact ⟨decoded, rfl⟩
      | true =>
        cases live with
        | none => exact ⟨decoded, rfl⟩
        | some x => exact ⟨back x, rfl⟩
    | begin =>
      cases live with
      | none => exact ⟨decoded, decoded⟩
      | some _ => exact ⟨decoded, rfl⟩

#print axioms project
#print axioms composeEq
#print axioms stock
#print axioms star
#print axioms chain
#print axioms ambiguous
#print axioms survives

end Resume
