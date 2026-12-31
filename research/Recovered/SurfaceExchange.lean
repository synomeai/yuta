import research.Recovered.MachineResume

/-! 状態の移行を有限回繰り返したときの履歴。生成器が各仮定を満たすかは別に調べる。 -/
namespace Recovered.Exchange
open PolicyRefinement Yuta.Decision.Refinement
variable {S T U M A O : Type}

private theorem identitySim (p : Policy S A O) : Sim p p Eq Eq Eq := by
  rintro _ s rfl _ a rfl o u step
  exact ⟨o, u, step, rfl, rfl⟩

/-- 2つの版の交換。`H`、`K` は、仕様の関係の穴を各版が埋めたもの(ほかの場所 `m` は「ある」で閉じる)。
関係の穴がない仕様では `H`、`K` は常に真で、今の `--exchange` と同じ条件になる。 -/
structure Exchange (p : Policy S A O) (q : Policy T A O) (H : S → Prop) (K : T → Prop) (R : S → T → Prop) (move : S → T) : Prop where
  forth : Sim p q Eq Eq R
  back : Sim q p Eq Eq fun t s => R s t
  moved : ∀ s, H s → R s (move s)          -- movedState
  keeps : ∀ s t, R s t → H s ∧ K t         -- keeps_Holds

/-- 移した後を含む任意の途中で、対応する終点を選べる。逆向きは版を入れ替える。 -/
theorem midway {p : Policy S A O} {q : Policy T A O} {H K R move}
    (e : Exchange p q H K R move) {s t h v} (rel : R s t) (run : Run q t h v) :
    ∃ u, Run p s h u ∧ R u v ∧ K v ∧ Incl q v p u ∧ Incl p u q v := by
  obtain ⟨u, ru, r, inc⟩ := Resume.project e.back rel run
  exact ⟨u, ru, r, (e.keeps _ _ r).2, inc, e.forth.included r⟩

/-- 次の移行の定義域に、どこまで走っても入っている。 -/
def Ready (p : Policy S A O) (H : S → Prop) (s : S) :=
  ∀ {h u}, Run p s h u → H u

theorem ready {p : Policy S A O} {q : Policy T A O} {H K R move}
    (e : Exchange p q H K R move) {s t} (rel : R s t) : Ready p H s := by
  intro h u run
  obtain ⟨_, _, r, _⟩ := Resume.project e.forth rel run
  exact (e.keeps _ _ r).1

/-- 動かしている途中のどこで移しても、移した先の応答は、古い版が続けた場合の応答。 -/
theorem anywhere {p : Policy S A O} {q : Policy T A O} {H K R move} (e : Exchange p q H K R move)
    {s₀ t₀} (start : R s₀ t₀) {h s} (run : Run p s₀ h s) :
    Incl q (move s) p s ∧ Incl p s q (move s) := by
  have rel := e.moved s (ready e start run)
  exact ⟨e.back.included rel, e.forth.included rel⟩

/-- 各区間の履歴を指定した版の列。状態の型は境界ごとに替えてよい。 -/
inductive Route {A O : Type} :
    {S : Type} → Policy S A O → (S → Prop) → List (List (A × O)) → Type 1 where
  | stop {S : Type} {p : Policy S A O} {H} : Route p H []
  | hop {S T : Type} {p : Policy S A O} {q : Policy T A O} {H K R move hs}
      (h : List (A × O)) (e : Exchange p q H K R move) (tail : Route q K hs) :
      Route p H (h :: hs)

def Route.plays {S : Type} {p : Policy S A O} {H hs} (path : Route p H hs) (s : S)
    (l : List (A × O)) : Prop :=
  match path with
  | .stop => Hist p s l
  | .hop (move := move) h _ tail => ∃ u, Run p s h u ∧ tail.plays (move u) l

private theorem splitHist {p : Policy S A O} {s : S} {h k : List (A × O)}
    (hist : Hist p s (h ++ k)) : ∃ u, Run p s h u ∧ Hist p u k := by
  induction h generalizing s with
  | nil => exact ⟨s, rfl, hist⟩
  | cons e h ih =>
    obtain ⟨v, st, rest⟩ := hist
    obtain ⟨u, run, last⟩ := ih rest
    exact ⟨u, ⟨v, st, run⟩, last⟩

/-- 切れ目ごとの状態は存在量化する。このときに限って逆向きも一般に言える。 -/
theorem route {p : Policy S A O} {H hs} (path : Route p H hs) {s}
    (ok : Ready p H s) (l : List (A × O)) :
    path.plays s l ↔ Hist p s (hs.flatten ++ l) := by
  induction path with
  | stop => exact Iff.rfl
  | @hop S T p q H K R move hs h e tail ih =>
    simp only [Route.plays, List.flatten_cons, List.append_assoc]
    have nextOk {u} (run : Run p s h u) : Ready q K (move u) := by
      intro k v run'
      obtain ⟨_, _, _, kv, _⟩ := midway e (e.moved u (ok run)) run'
      exact kv
    constructor
    · rintro ⟨u, run, rest⟩
      exact run.append (e.back.included (e.moved u (ok run)) _ ((ih (nextOk run)).mp rest))
    · intro hist
      obtain ⟨u, run, rest⟩ := splitHist (h := h) hist
      exact ⟨u, run, (ih (nextOk run)).mpr (e.forth.included (e.moved u (ok run)) _ rest)⟩

/-- 続けて2回移せる。2回目の仮定 `K` は、1回目の移した先とそこから進んだ状態でも成り立つ。
`keeps` の右側を落とすと壊れる(`Fresh.notTwice` と同じ理由)。 -/
theorem twice {p : Policy S A O} {q : Policy T A O} {r : Policy U A O} {H K L R Q move next}
    (e : Exchange p q H K R move) (f : Exchange q r K L Q next)
    {s₀ t₀} (start : R s₀ t₀) {h s k t} (run : Run p s₀ h s) (run' : Run q (move s) k t) :
    ∀ l, Hist r (next t) l → Hist p s₀ (h ++ (k ++ l)) := by
  intro l rest
  have whole := (route (.hop h e (.hop k f .stop)) (ready e start) l).mp
    ⟨s, run, t, run', rest⟩
  simpa using whole

/-- 往復の Sim が既にあるので、仕様の一意性・全域性はいらない。 -/
theorem through {p : Policy S A O} {q : Policy T A O} {r : Policy M A O} {H : S → M → Prop} {K : T → M → Prop}
    {save : S → M} {resume : M → T}
    (left : Sim p r Eq Eq H) (left' : Sim r p Eq Eq fun m s => H s m)
    (right : Sim q r Eq Eq K) (right' : Sim r q Eq Eq fun m t => K t m)
    (saves : ∀ s m, H s m → save s = m) (resumes : ∀ m, K (resume m) m) :
    Exchange p q (fun s => ∃ m, H s m) (fun t => ∃ m, K t m) (fun s t => ∃ m, H s m ∧ K t m) (resume ∘ save) := by
  refine ⟨Resume.composeEq left right', ?_, ?_, ?_⟩
  · rintro t s ⟨m, h, k⟩ a b i o u step
    obtain ⟨w, v, st, eq, n, kn, hn⟩ :=
      Resume.composeEq right left' t s ⟨m, k, h⟩ a b i o u step
    exact ⟨w, v, st, eq, n, hn, kn⟩
  · rintro s ⟨m, h⟩
    exact ⟨m, h, by rw [Function.comp_apply, saves s m h]; exact resumes m⟩
  · rintro s t ⟨m, h, k⟩
    exact ⟨⟨m, h⟩, ⟨m, k⟩⟩

/-- 前向きしかない場合、各対応点で実装が応答し、仕様が一意なら逆も出る。 -/
theorem recoverBack {p : Policy S A O} {r : Policy M A O} {H : S → M → Prop}
    (forward : Sim p r Eq Eq H) (unique : Functional r)
    (live : ∀ s m, H s m → ∀ a, ∃ o t, p s a o t) : Sim r p Eq Eq (flip H) := by
  rintro m s rel a _ rfl o n st
  obtain ⟨v, t, step⟩ := live s m rel a
  obtain ⟨_, u, other, rfl, next⟩ := forward s m rel a _ rfl v t step
  obtain ⟨rfl, rfl⟩ := unique _ _ _ _ _ _ st other
  exact ⟨_, t, step, rfl, next⟩

private def echo : Policy Bool Unit Bool := fun s _ o t => o = s ∧ t = s

private theorem reset : ¬ Incl echo false echo true := by
  intro inc
  obtain ⟨_, ⟨bad, _⟩, _⟩ := inc [((), false)] ⟨false, ⟨rfl, rfl⟩, trivial⟩
  cases bad

private theorem selfExchange (p : Policy S A O) :
    Exchange p p (fun _ => True) (fun _ => True) Eq id := by
  refine ⟨identitySim p, ?_, fun _ _ => rfl, fun _ _ _ => ⟨trivial, trivial⟩⟩
  rintro s t rfl a _ rfl o u step
  exact ⟨o, u, step, rfl, rfl⟩

/-- `keeps` がないと、`moved` は空の仮定で通り、anywhere は成り立たない。 -/
theorem keepsNeeded : ∃ (p q : Policy Bool Unit Bool) (H : Bool → Prop) (R : Bool → Bool → Prop) (move : Bool → Bool) (s₀ t₀ : Bool),
    Sim p q Eq Eq R ∧ Sim q p Eq Eq (fun t s => R s t) ∧ (∀ s, H s → R s (move s)) ∧ R s₀ t₀ ∧
    ∃ h s, Run p s₀ h s ∧ ¬ Incl q (move s) p s := by
  have e := selfExchange echo
  exact ⟨echo, echo, fun _ => False, Eq, fun _ => false, true, true,
    e.forth, e.back, fun _ h => h.elim, rfl, [], true, rfl, reset⟩

/-- keeps の右だけを外す。最初は移行可だが、1 回目の移行先が
次の移行の定義域から外れる。2 回目の Exchange 自体は完全。 -/
theorem rightNeeded :
    ∃ (p q r : Policy Bool Unit Bool) (H K L : Bool → Prop) (R Q : Bool → Bool → Prop)
      (move next : Bool → Bool) (s t : Bool),
      Sim p q Eq Eq R ∧ Sim q p Eq Eq (flip R) ∧ (∀ x, H x → R x (move x)) ∧
      (∀ x y, R x y → H x) ∧ R s t ∧ K t ∧ ¬ K (move s) ∧
      Exchange q r K L Q next ∧ ¬ Incl r (next (move s)) p s := by
  let q : Policy Bool Unit Bool := fun s _ o u => o = true ∧ u = s
  let K := fun t : Bool => t = true
  let Q := fun x y : Bool => x = true ∧ y = true
  have f : Exchange q echo K K Q id := by
    refine ⟨?_, ?_, fun x h => ⟨h, h⟩, fun _ _ h => h⟩
    · rintro _ _ ⟨rfl, rfl⟩ _ _ rfl _ _ ⟨rfl, rfl⟩
      exact ⟨true, true, ⟨rfl, rfl⟩, rfl, rfl, rfl⟩
    · rintro _ _ ⟨rfl, rfl⟩ _ _ rfl _ _ ⟨rfl, rfl⟩
      exact ⟨true, true, ⟨rfl, rfl⟩, rfl, rfl, rfl⟩
  have sim : Sim q q Eq Eq (fun _ _ => True) := by
    rintro s t _ _ _ rfl _ _ ⟨rfl, rfl⟩
    exact ⟨true, t, ⟨rfl, rfl⟩, rfl, trivial⟩
  refine ⟨q, q, echo, fun _ => True, K, K, fun _ _ => True, Q, fun _ => false, id,
    true, true, sim, sim, fun _ _ => trivial, fun _ _ _ => trivial, trivial, rfl,
    Bool.noConfusion, f, ?_⟩
  intro inc
  obtain ⟨_, ⟨bad, _⟩, _⟩ := inc [((), false)] ⟨false, ⟨rfl, rfl⟩, trivial⟩
  cases bad

/-- 同じ応答 false で分岐。true に着くと次は true だけを返す。 -/
private def branch : Policy Bool Unit Bool := fun s _ o t => o = s ∧ (s = true → t = true)

/-- twice の逆を、途中の終点を指定したまま主張すると失敗する。 -/
theorem fixedConverseFails :
    ∃ (p : Policy Bool Unit Bool) (h k l : List (Unit × Bool)) (s t : Bool),
      Exchange p p (fun _ => True) (fun _ => True) Eq id ∧
      Run p false h s ∧ Run p (id s) k t ∧ Hist p false (h ++ (k ++ l)) ∧
      ¬ Hist p (id t) l := by
  refine ⟨branch, [], [((), false)], [((), false)], false, true, selfExchange branch,
    rfl, ⟨true, ⟨rfl, fun _ => rfl⟩, rfl⟩,
    ⟨false, ⟨rfl, id⟩, false, ⟨rfl, id⟩, trivial⟩, ?_⟩
  rintro ⟨_, ⟨bad, _⟩, _⟩
  cases bad

#print axioms anywhere
#print axioms route
#print axioms twice
#print axioms recoverBack
#print axioms through
#print axioms keepsNeeded
#print axioms rightNeeded
#print axioms fixedConverseFails
end Recovered.Exchange

/-! Rekey の最小模型。読み書きで値は保存則に従うが、返す鍵の同一性は別の条件。 -/
namespace Recovered.Rekey
open PolicyRefinement
variable {V : Type}

/-- none なら読出し、some v なら v を書き、その結果を返す。 -/
def cell : Machine V (Option V) V := fun v input =>
  let next := input.getD v
  (next, next)

def rekey : Machine (V × Bool) (Option V) V := fun (v, k) input =>
  let next := input.getD v
  (next, next, !k)

/-- 任意の有限列に対する観測の一致からは、同じ鍵を返すことは従わない。 -/
theorem sameAnswers (v : V) (k : Bool) :
    Same rekey cell (v, k) v ∧
    ∀ input, (rekey (v, k) input).2.2 ≠ k := by
  have sim := (viewSim (graph cell) rekey Prod.fst (v, k)).mp (fun _ _ _ => rfl)
  refine ⟨(machines ..).mp (sim.included ⟨.init, rfl⟩), ?_⟩
  intro input
  change (!k) ≠ k
  cases k <;> decide

#print axioms sameAnswers
end Recovered.Rekey
