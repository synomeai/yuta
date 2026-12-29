import Yuta.Surface.WasmMemory.MixedEval
namespace Surface.Wasm.Memory.Path.LinearIR.Rows.Multi.Mixed
open Borrow
variable {D : Schema} {h t u : Heap} {ns bs : Bank} {ks : List IR.Kind} {vs : List Value}
  {i j n : Nat} {s z : State} {Γ Δ : List Fact} {args : List Operand} {f : IR.Sig}
  {out : Workers.Outcome} {m : Image} {pt : Workers.Point} {l : List Task} {ds : List Nat}
  {L M : List Fact} {a : Marks} {v : Value} {k : IR.Kind} {d : Nat}

-- A tree may be moved across any allocation that preserves the live
-- cells. Shared edges are interpreted in the eventual output ledger.
structure ExtendsLive (h t : Heap) : Prop where
  start : t.start = h.start
  live : ∀ x, Resides h x → Resides t x

def headerAt (h : Heap) (p : Nat) :=
  if p < h.start then p else (h.mem (addr p 0)).val

def SharedRow (D : Schema) (ns : Bank) (h : Heap) (p : Nat) (row : List IR.Kind) :=
  ∀ i k, row[i]? = some k → k.root = none →
    Graph D h.start ns k (h.mem (addr p (i+1))).val

def Peek (D : Schema) (ns : Bank) (h : Heap) (k : IR.Kind) (p : Nat) :=
  ∀ key rows row, k = .data key true → D.shapes.lookup key = some rows →
    rows[branch rows.length (headerAt h p)]? = some row → SharedRow D ns h p row

theorem peek_old {p} (w : World h ns) (g : Graph D h.start ns k p) : Peek D ns h k p := by
  rintro key rows row rfl sh hit
  cases g with
  | @imm _ _ n _ sm shape atTag =>
    rw [sh] at shape; cases shape
    have lt := (List.getElem?_eq_some_iff.mp atTag).choose
    simp only [headerAt,sm,↓reduceIte] at hit
    rw [show branch rows.length p = p by unfold branch; omega,atTag] at hit
    cases hit; simp [SharedRow]
  | @node _ x j ws kinds mem data head len edges =>
    cases head with
    | data shape atTag ne =>
      rw [sh] at shape; cases shape
      have lt := (List.getElem?_eq_some_iff.mp atTag).choose
      have live := w.back.valid x mem
      have tag := live.words 0 j (by rw [data]; rfl)
      simp only [headerAt,Nat.not_lt_of_ge (lower w.good w.back mem),↓reduceIte,tag] at hit
      rw [show branch rows.length j.val = j.val by unfold branch; omega,atTag] at hit
      cases hit
      intro i k atKind _
      have lt : i < ws.length := by rw [len]; exact (List.getElem?_eq_some_iff.mp atKind).choose
      have get := List.getElem?_eq_getElem lt
      rw [live.words (i+1) ws[i] (by rw [data]; exact get)]
      exact edges _ _ _ atKind get

def Painted (D : Schema) (ns : Bank) (h : Heap) (k : IR.Kind) (v : Value) :=
  v.1 < modulus ∧ ∀ t bs, ExtendsLive h t → World t bs → ns ⊆ bs →
    Missing D t.start bs k v ∧ (World t ns → Peek D ns t k v.1)

def Meaning (D : Schema) (ns : Bank) (h : Heap) (p : IR.Kind × Bool) (v : Value) :=
  if p.2 then Borrow.Typed D h.start ns p.1 v else Painted D ns h p.1 v

def Record (D : Schema) (ns : Bank) (s : State) : Fact → Prop
  | .slot d k => Painted D ns s.heap k (eval s (.var d))
  | .tag d r rows => ∀ j row, branch rows.length (s.val d) = j → rows[j]? = some row →
      SharedRow D ns s.heap (s.val r) row
  | .opened r row => SharedRow D ns s.heap (s.val r) row

def Stored (D : Schema) (ns : Bank) (s : State) (L : List Fact) :=
  ∀ f ∈ L, Record D ns s f

theorem Stored.change (sto : Stored D ns s L) (away : Borrow.Fresh L d)
    (eq : z.heap = s.heap) (same : ∀ r, r ≠ d → eval z (.var r) = eval s (.var r)) :
    Stored D ns z L := by
  have val : ∀ r, r ≠ d → z.val r = s.val r := fun r ne => congrArg Prod.fst (same r ne)
  intro f m
  have a := sto _ m
  have ne := away _ m
  cases f with
  | slot => simpa only [Record,eq,same _ ne] using a
  | opened => simpa only [Record,eq,val _ ne] using a
  | tag => simpa only [Record,eq,val _ ne.1,val _ ne.2] using a

theorem Stored.enter {w count} (sto : Stored D ns s L)
    (rule : Refine L w count (branch count (eval s w).1) M) (info : IR.Info) :
    Stored D ns (arm info s w (branch count (eval s w).1)) M := by
  generalize e : branch count (eval s w).1 = j at rule ⊢
  cases rule with
  | skip => cases w <;> exact sto
  | openRow m hit ne =>
    intro f mf
    rcases List.mem_cons.mp mf with rfl|mf
    · exact sto _ m _ _ e hit
    · exact sto _ mf

theorem graph_gaps {p} (w : World h ns) (g : Graph D h.start ns k p) :
    Gaps D h.start ns k p := by
  induction g with
  | num => exact .num
  | byte => exact .byte
  | @imm key own j rows sm sh hit =>
    cases own with
    | false => exact .erased rfl (.imm sm sh hit)
    | true =>
      refine .owned ?_
      intro x m eq
      exact False.elim (Nat.not_lt_of_ge (lower w.good w.back m) (by rwa [eq]))
  | @node k x j ws row mem data head size edges ih =>
    by_cases e : k.root = none
    · exact .erased e (.node mem data head size edges)
    cases head with
    | closure => contradiction
    | @data key own _ rows _ sh hit ne =>
      cases own with
      | false => contradiction
      | true =>
        refine .owned ?_
        intro y m eq tag ys rs r dat shape atRow
        cases bank_unique w.back.unique m mem eq
        rw [data] at dat
        cases dat
        rw [sh] at shape; cases shape
        rw [hit] at atRow; cases atRow
        exact ih

theorem paint (val : Borrow.Typed D h.start ns k v) : Painted D ns h k v := by
  refine ⟨val.2.1,?_⟩
  intro t bs ext w sub
  rw [← ext.start] at val
  have b := val.weaken sub w.good w.back
  exact ⟨⟨graph_gaps w b.1,fun _ => b.2.2⟩,fun ww => peek_old ww val.1⟩

theorem Painted.keep (p : Painted D ns h k v) (e : ExtendsLive h t) : Painted D ns t k v :=
  ⟨p.1,fun u bs a => p.2 u bs ⟨a.start.trans e.start,fun x r => a.live x (e.live x r)⟩⟩

theorem extend_make {p xs g} (good : Good h)
    (made : make h true xs g = .ok t p) (ok : Made h xs (.ok t p)) (st : t.start = h.start) :
    ExtendsLive h t := by
  refine ⟨st,?_⟩
  intro x r
  have b : Backed h [x] := ⟨by simp,by simpa using r⟩
  exact (b.make good made ok).valid _ (by simp)

theorem encoded {p} (ps : Paired (Meaning D ns h) (loose ks) vs)
    (ext : ExtendsLive h t) (w : World t bs) (sub : ns ⊆ bs)
    (hit : ks[i]? = some k) (read : (encode vs)[i]? = some p) :
    Gaps D t.start bs k p.val := by
  induction ks generalizing vs i with
  | nil => simp at hit
  | cons a as ih =>
    cases ps with
    | cons hd tl =>
      cases i with
      | zero =>
        cases hit; cases read
        have val : Painted D ns h k _ := hd
        simp only [word,Nat.mod_eq_of_lt val.1]
        exact (val.2 t bs ext w sub).1.1
      | succ => exact ih tl hit read

theorem constructed {key xs row g p} (b0 : World h ns) (small : n < modulus)
    (limitOk : xs.length+1 < limit) (head : Header D (.data key true) n row)
    (ps : Paired (Meaning D ns h) (loose row) xs)
    (made : make h true (n::xs.map Prod.fst) g = .ok t p) (st : t.start = h.start) :
    ExtendsLive h t ∧ Painted D ns t (.data key true) (p,t.epoch p) := by
  have good := b0.good
  have ok := make_safe (xs := n::xs.map Prod.fst) good (by simp) (by simpa using limitOk) true g
  rw [made] at ok
  have ext := extend_make good made ok st
  have b : Backed h [] := ⟨by simp,by simp⟩
  have cell := (b.make good made ok).valid _ List.mem_cons_self
  have pos : 0 < t.width p := by rw [ok.1.2.1.1.2.1]; simp
  refine ⟨ext,Nat.lt_trans (ok.1.1.range pos).2 (by decide),?_⟩
  intro u bs e world sub
  have live := e.live _ cell
  have val : ∀ i w, (encode xs)[i]? = some w → u.mem (addr p (i+1)) = w := by
    intro i w read
    exact live.words (i+1) w (by
      simp only [freshCell,List.map_cons,List.getElem?_cons_succ,List.map_map]
      exact read)
  have len : xs.length = row.length := by
    have aux : ∀ {ks : Marks} {vs}, Paired (Meaning D ns h) ks vs → vs.length = ks.length := by
      intro ks vs paired; induction paired <;> simp_all only [List.length_cons,List.length_nil]
    simpa [loose] using aux ps
  refine ⟨⟨.owned ?_,by intro bad; contradiction⟩,?_⟩
  case refine_2 =>
    intro _ key' rows r kEq decl hit
    cases kEq
    cases head with
    | data shape atRow ne =>
      rw [shape] at decl; cases decl
      have top : u.start ≤ p := Nat.le_trans world.good.table
        (world.good.fit _ (Nat.lt_of_lt_of_eq live.live.1 live.live.2.1.symm)).1
      have tag : u.mem (addr p 0) = word n := live.words 0 _ rfl
      have lt := (List.getElem?_eq_some_iff.mp atRow).choose
      simp only [headerAt,Nat.not_lt_of_ge top,↓reduceIte,tag,word,Nat.mod_eq_of_lt small] at hit
      rw [show branch rows.length n = n by unfold branch; omega,atRow] at hit
      cases hit
      intro i k atKind root
      have lt : i < (encode xs).length := by
        rw [show (encode xs).length = row.length by simp [encode,len]]
        exact (List.getElem?_eq_some_iff.mp atKind).choose
      have get := List.getElem?_eq_getElem lt
      rw [val _ _ get,e.start,st]
      exact (encoded ps ⟨rfl,fun _ a => a⟩ b0 (List.Subset.refl _) atKind get).word root
  intro x m eq j ws rows r data shape hit i kind w atKind read
  have same := world.back.valid _ m
  change x.ptr = p at eq
  have ht := same.words 0 j (by rw [data]; rfl)
  rw [eq] at ht
  have tag := live.words 0 (word n) rfl
  have jn : j.val = n := by
    rw [ht.symm.trans tag]; exact Nat.mod_eq_of_lt small
  cases head with
  | data sh atRow ne =>
    rw [sh] at shape; cases shape
    rw [jn,atRow] at hit; cases hit
    have lt : i < (encode xs).length := by
      rw [show (encode xs).length = row.length by simp [encode,len]]
      exact (List.getElem?_eq_some_iff.mp atKind).choose
    have get := List.getElem?_eq_getElem lt
    have a := same.words (i+1) w (by rw [data]; exact read)
    rw [eq] at a
    rw [a.symm.trans (val _ _ get)]
    exact encoded ps ⟨e.start.trans ext.start,fun y r => e.live y (ext.live y r)⟩ world sub atKind get

theorem source_values (b : Borrow.Valid D s ns Γ) (sto : Stored D ns s L)
    (src : Paired (Source D Γ L) a args) :
    Paired (Meaning D ns s.heap) a (args.map (eval s)) := by
  induction src with
  | nil => exact .nil
  | cons hd _ ih =>
    refine .cons ?_ ih
    cases hd with
    | @base k bit x arg =>
      cases bit
      · exact paint (arg.typed b)
      · exact arg.typed b
    | @localRef k d bit mem stable =>
      have p : Painted D ns s.heap k (eval s (.var d)) := sto _ mem
      cases bit with
      | false => exact p
      | true =>
        have none := stable.resolve_left (by decide)
        have miss := (p.2 s.heap ns ⟨rfl,fun _ a => a⟩ b.world (List.Subset.refl _)).1
        exact ⟨miss.1.word none,p.1,miss.2 none⟩

theorem deposit (b : Borrow.Valid D s ns Γ) (sto : Stored D ns s L)
    (rule : Deposit Γ L ds a Δ M) (values : Paired (Meaning D ns s.heap) a vs) :
    Borrow.Valid D (assign s ds vs) ns Δ ∧ Stored D ns (assign s ds vs) M := by
  induction rule generalizing s vs with
  | nil => cases values; exact ⟨b,sto⟩
  | @stable Γ L d ds k ks Δ M fresh away _ ih =>
    cases values with
    | @cons _ v _ _ hd tl =>
      apply ih (s := Path.bind s d v.1 v.2) (b.bind fresh hd) _ tl
      exact sto.change away rfl fun _ ne => by simp [eval,Path.bind,put_ne ne]
  | @tree Γ L d ds k ks Δ M fresh away _ ih =>
    cases values with
    | @cons _ v _ _ hd tl =>
      have p : Painted D ns s.heap k v := hd
      have num : Borrow.Typed D s.heap.start ns .num v := ⟨.num,p.1,by intros; contradiction⟩
      apply ih (s := Path.bind s d v.1 v.2) ((b.bind fresh num).restrict (by simp)) _ tl
      intro q mem
      rcases List.mem_cons.mp mem with eq|mem
      · cases eq; simpa [Record,eval,Path.bind] using p
      exact sto.change (z := Path.bind s d v.1 v.2) away rfl
        (fun _ ne => by simp [eval,Path.bind,put_ne ne]) q mem


-- Neither the normal load nor the ticket path returns a different word.
theorem read_word {r idx t y} (ok : read s d r idx = .ok t y) :
    y = (s.heap.mem (addr (s.val r) idx)).val := by
  simp only [read,load] at ok
  split at ok
  · split at ok <;> try contradiction
    split at ok <;> cases ok; rfl
  · split at ok <;> try contradiction
    split at ok <;> try contradiction
    split at ok <;> cases ok; rfl

theorem tag_words {p gen ws j} (g : Good h) (ok : tag h p gen ws = .ok t j) :
    j = headerAt h p ∧ ∀ i, t.mem (addr p (i+1)) = h.mem (addr p (i+1)) := by
  unfold tag at ok
  split at ok
  next _ v read =>
    have same : v = headerAt h p := by
      unfold headerAt
      split at read
      · next lt => cases read; exact (ite_eq_left lt).symm
      next ge =>
        rw [ite_eq_right ge]
        simp only [load] at read
        split at read <;> try contradiction
        split at read <;> try contradiction
        split at read <;> cases read; rfl
    split at ok
    · next _ _ rel =>
      cases ok
      refine ⟨same,fun i => ?_⟩
      unfold reclaim at rel
      split at rel
      · cases rel; rfl
      split at rel
      · exact park_payload g rel (Nat.succ_pos i)
      · cases rel; rfl
    next bad => exact False.elim (bad _ _ ok)
  next bad => exact False.elim (bad _ _ ok)

theorem tag_same {p gen j ws}
    (plain : tag h p gen [] = .ok h j)
    (ok : tag h p gen ws = .ok t n)
    (safe : p < h.entry ∨ ∃ k, Live t p k) : t = h ∧ n = j := by
  unfold tag at plain ok
  split at plain
  next q a read =>
    rw [read] at ok
    simp [reclaim,tagWidth] at plain
    subst a
    simp only at ok
    unfold reclaim at ok
    by_cases lt : p < h.entry
    · rw [ite_eq_left lt] at ok; cases ok; exact ⟨rfl,rfl⟩
    rw [ite_eq_right lt] at ok
    obtain ⟨k,live⟩ := safe.resolve_left lt
    cases eq : tagWidth ws j with
    | none => rw [eq] at ok; cases ok; exact ⟨rfl,rfl⟩
    | some w =>
      rw [eq] at ok
      simp only at ok
      split at ok
      · next _ _ made =>
        cases ok
        obtain ⟨owned,_,rfl,_⟩ := park_inv made
        have e : k = w := live.2.1.symm.trans owned.1.2.1
        subst k
        exact False.elim (live.2.2 (by simp [push]))
      · next bad => exact False.elim (bad _ _ ok)
  next bad => exact False.elim (bad _ _ plain)

theorem simple_step {c : Context} {e} (b : Borrow.Valid D s ns Γ)
    (fresh : Borrow.Fresh Γ d) (rule : Borrow.Set D Γ d e Δ)
    (plain : ∀ xs key, e ≠ .make xs key)
    (step : setExp c s d e = .ok z) (after : Backed z.heap ns) :
    z.heap = s.heap ∧ Borrow.Valid D z ns Δ := by
  cases rule with
  | make => exact False.elim (plain _ _ rfl)
  | @bin op x y k num =>
    simp only [setExp] at step
    split at step <;> try contradiction
    next p run =>
      cases step
      have lt : (eval s x).1 < modulus := by
        cases x with
        | var => exact b.bounds _
        | const n => exact (word n).isLt
      have val : Borrow.Typed D s.heap.start ns k (p,0) := by
        rcases num with rfl|rfl
        · exact ⟨.num,op_bound lt run,by intros; contradiction⟩
        · exact ⟨.byte,op_bound lt run,by intros; contradiction⟩
      exact ⟨rfl,b.bind fresh val⟩
  | @load r row idx k mem field =>
    obtain ⟨x,mx,j,ws,eq,data,edges⟩ := b.regs _ mem
    obtain ⟨p,rd,typ,_⟩ := edges.read b.world.good b.world.back mx data field
    simp only [eval,Cell.ref,Prod.mk.injEq] at eq
    simp [setExp,read,eq.1,eq.2,rd,next] at step
    cases step; exact ⟨rfl,b.bind fresh typ⟩
  | @tag r key own rows arg ne look =>
    have val := arg.typed b
    obtain ⟨j,row,bound,read,branchEq,hit,payload⟩ := Borrow.inspect val b.world.good b.world.back look
    simp only [setExp,openTag,next] at step
    split at step <;> try contradiction
    next u p made =>
      cases step
      have safe : s.val r < s.heap.entry ∨ ∃ k, Live u (s.val r) k := by
        have g := val.1
        change Graph _ _ _ _ (s.val r) at g
        generalize eq : s.val r = q at g ⊢
        cases g with
        | imm small => exact .inl (Nat.lt_of_lt_of_le small (Nat.le_trans b.world.good.table b.world.good.entry))
        | node m => exact .inr ⟨_,(after.valid _ m).live⟩
      obtain ⟨rfl,rfl⟩ := tag_same read made safe
      have typ : Borrow.Typed D s.heap.start ns .num (p,0) := ⟨.num,bound,by intros; contradiction⟩
      have a := b.bind fresh typ
      refine ⟨rfl,a.world,a.small,a.bounds,?_⟩
      intro f m
      rcases List.mem_cons.mp m with rfl|m
      · simp only [Fact.holds,afterTag,Path.bind,put_at,put_ne ne,eval,branchEq]
        intro i row' eq h nonempty
        subst i; rw [hit] at h; cases h
        obtain ⟨x,m,ws,e,data,edges⟩ := payload nonempty
        exact ⟨x,m,_,ws,e,data,edges⟩
      · have regs := a.regs f m
        cases f <;> exact regs

end Surface.Wasm.Memory.Path.LinearIR.Rows.Multi.Mixed
