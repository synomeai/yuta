import Schedule

/-! A disjoint union of instruction chains, indexed by argument occurrence.
No edge table. Each lane uses its own stack and sparse address space. -/
namespace Weave
open UK2 UK3 OneContext Yuta.Memory Yuta.Memory.Model Arena Arena.Pop Arena.Flow Schedule
open Arena.Live (Sound PermittedCut)

abbrev State := Arena.Frame Store

def Healthy (x : State) :=
  ∃ c s share f past, x = Pop.frame s c ∧ Valid c ∧ Live.Sound c s ∧ OwnedStore s ∧
    Balance share f c past ∧ SlotsOK share c.stack

variable {bs : Blocks} {cut : Cut} {x y z : State} {n : Nat}

inductive Span (cut : Cut) (bs : Blocks) : State → State → Nat → Prop where
  | stop {x : State} : Healthy x → x.code = [] → Span cut bs x x 0
  | step {x y z : State} {n : Nat} : Healthy x → x.code.isEmpty = false →
      advanceWith cut bs x = some y → Span cut bs y z n → Span cut bs x z (n+1)

theorem liftPath {share f past c e s}
    (permit : PermittedCut cut bs share f e.history)
    (law : Law share e.history f) (q : Path share bs c e)
    (slots : SlotsOK share c.stack) (b : Balance share f c past)
    (ok : Valid c) (cov : Live.Sound c s) (owned : OwnedStore s) (stop : e.code = []) :
    ∃ n t, Live.Sound e t ∧ Span cut bs (Pop.frame s c) (Pop.frame t e) n := by
  induction q generalizing s past with
  | nil => exact ⟨0,s,cov,.stop ⟨_,_,_,_,_,rfl,ok,cov,owned,b,slots⟩ stop⟩
  | @cons c d e r valid rest ih =>
    obtain ⟨t,g,good,post,kept,ownedCut⟩ := Live.advanceCut permit law r rest.grows slots b ok cov owned
    obtain ⟨safe,own⟩ := Live.reclaimed kept good ownedCut
    obtain ⟨m,u,q,path⟩ := ih permit law valid post good safe own stop
    refine ⟨m+1,u,q,.step ⟨_,_,_,_,_,rfl,ok,cov,owned,b,slots⟩ ?_ ?_ path⟩
    · cases r <;> rfl
    · simp [Pop.advanceWith,g]; rfl

def tick (cut : Cut) (bs : Blocks) (x : State) : Option State :=
  if x.code.isEmpty then none else CommonStep.Machine.advance cut bs x

def after (cut : Cut) (bs : Blocks) (x : State) : Nat → Option State
  | 0 => some x
  | n+1 => (after cut bs x n).bind (tick cut bs)

theorem Span.trace (h : Span cut bs x z n) :
    after cut bs x n = some z ∧ z.code = [] ∧
    ∀ k ≤ n, ∃ t, after cut bs x k = some t ∧ Healthy t ∧ (t.code = [] ↔ k = n) := by
  induction h with
  | stop ok done =>
    refine ⟨rfl,done,?_⟩
    rintro (_|k) le
    · exact ⟨_,rfl,ok,by simp [done]⟩
    · omega
  | @step x y z n ok more go _ ih =>
    have shift : ∀ m, after cut bs x (m+1) = after cut bs y m := by
      intro m
      induction m with
      | zero => simp [after,tick,more,CommonStep.Machine.advance,Pop.advanceWith,
          show Arena.dispatch sparse bs x >>= (fun g => some {g with store := reclaim (cut x.code x.stack g.store) g.stack}) = some y from go]
      | succ m j => rw [after,j,← after]
    refine ⟨(shift n).trans ih.1,ih.2.1,?_⟩
    rintro (_|k) le
    · exact ⟨_,rfl,ok,by simp; intro e; simp [e] at more⟩
    · rw [shift]
      simpa using ih.2.2 k (by omega)

def init (p : Program) : State := ⟨⟨0,[]⟩,[],p.entry⟩

def Correct (sig : Param.Sig) (p : Program) (js : List Job) (n : Nat) (out : State) :=
  Span (Live.retire sig) p.blocks (init p) out n ∧
  ∃ c vs a s, out = ⟨s,temps vs,[]⟩ ∧ SoundBook sig c ∧ Results Expr.var js c vs ∧
    Records (shareAt sig c.ty) p c.objs a ∧ Live.Sound ⟨a,temps vs,[]⟩ s

theorem derive {D : Fams} (tab : Tabled D) {js : List Job}
    (all : ∀ j ∈ js, Good (Param.flat D.sig) [] j)
    (ok : ∀ j ∈ js, Checked D j.term) :
    ∃ n out, Correct D.sig (emit tab (js.map Job.mode) (js.map Job.term) (by intro t m; obtain ⟨j,mem,rfl⟩ := List.mem_map.mp m; exact ok j mem)) js n out := by
  rw [emit_eq tab (assemble all)]
  let b : Book := ⟨[],Expr.var,Expr.var⟩
  have st : Stock D.sig b [] Expr.var [] (bill js) (trees js).reads := by
    refine ⟨rfl,?_⟩
    intro i hit
    simp [closedReads all i] at hit
  obtain ⟨c,vs,_,sound,res,ev⟩ := anyOrder tab (by intro i x h; simp at h) all
    (fun j m => by rw [idRun,id_eq]; exact ok j m) st (by simp [SoundBook,b]) (.refl js)
  let p := program (trees js)
  have win : Window p [] (Frag.args (trees js).lower [] []).2 := fun _ _ _ => rfl
  obtain ⟨a,ys,rel,_,fix,_,path⟩ := ev.2 p [] [] win [] [] []
    ⟨rfl,by simp [Records]⟩ ⟨.nil,by simp⟩ (by simp [SlotsOK])
  have eq := List.length_eq_zero_iff.mp fix.size
  subst ys
  simp only [List.append_nil] at path
  have tr : Path (shareAt D.sig c.ty) p.blocks (start p) ⟨a,temps vs,[]⟩ := path
  let store : Store := ⟨0,[]⟩
  have cov : Live.Sound (start p) store :=
    ⟨fun _ => False,⟨.nil,rfl,by simp⟩,by simp [Live.Holds,start,vals]⟩
  have valid : Valid (start p) := by simp [Arena.Valid,start,Ordered,Arena.Below,vals]
  have own : OwnedStore store := Pop.OwnedStore.empty
  obtain ⟨f,law⟩ := Flow.derive (Arena.invariant tr.trace valid).1 rel.records
  obtain ⟨n,s,h,span⟩ := liftPath (cut := Live.retire D.sig)
    (fun r pre post => Live.permitted sound.typed rel.records law r pre post)
    law tr (by simp [SlotsOK,start]) (past := [])
    (by simp [Balance,issued,held,vals,start]) valid cov own rfl
  exact ⟨n,_,span,c,vs,a,s,rfl,sound,res,rel.records,h⟩

-- A linear extension of a disjoint union of chains is exactly a shuffle
-- whose projection on each occurrence is 0,...,length-1.
variable {I : Type}
abbrev Event (len : I → Nat) := (i : I) × Fin (len i)
def Before {len : I → Nat} (a b : Event len) := a.1 = b.1 ∧ a.2.val ≤ b.2.val

theorem partialOrder (len : I → Nat) :
    (∀ a : Event len, Before a a) ∧
    (∀ a b c : Event len, Before a b → Before b c → Before a c) ∧
    (∀ a b : Event len, Before a b → Before b a → a = b) := by
  refine ⟨fun _ => ⟨rfl,Nat.le_refl _⟩,
    fun _ _ _ h k => ⟨h.1.trans k.1,Nat.le_trans h.2 k.2⟩,?_⟩
  rintro ⟨i,j⟩ ⟨l,m⟩ ⟨e,p⟩ ⟨_,q⟩
  change i = l at e
  subst l
  have h : j = m := Fin.ext (Nat.le_antisymm p q)
  rw [h]

variable [DecidableEq I] {len : I → Nat}

def project (i : I) (w : List (Event len)) :=
  w.filterMap fun a => if a.1 = i then some a.2.val else none

def Linear (w : List (Event len)) := ∀ i, project i w = List.range (len i)

-- Execute actual Machine.advance calls. Ordinals are proof information,
-- the runtime only needs to select a lane by its index.
def run (cut : Cut) (p : I → Program) : List I → I → Option State
  | [], i => some (init (p i))
  | j::rest, i =>
    let prev := run cut p rest i
    if j = i then prev.bind (tick cut (p i).blocks) else prev

@[noinline] def setLane (pool : I → Option State) (i : I) (next : Option State) :=
  fun j => if i = j then next else pool j

def turn (cut : Cut) (p : I → Program) (pool : I → Option State) (i : I) :=
  setLane pool i ((pool i).bind (tick cut (p i).blocks))

def drive (cut : Cut) (p : I → Program) (ids : List I) :=
  ids.foldl (turn cut p) (fun i => some (init (p i)))

theorem drive_eq (cut : Cut) (p : I → Program) (ids : List I) :
    drive cut p ids = run cut p ids.reverse := by
  suffices ∀ l : List I, drive cut p l.reverse = run cut p l by simpa using this ids.reverse
  intro l
  induction l with
  | nil => rfl
  | cons j l ih =>
    funext i
    unfold drive at *
    by_cases e : j = i <;> simp [List.foldl_append,turn,setLane,ih,run,e]

def play (cut : Cut) (p : I → Program) (w : List (Event len)) :=
  drive cut p (w.map Sigma.fst)

theorem localTime (cut : Cut) (p : I → Program) (w : List (Event len)) (i : I) :
    play cut p w i = after cut (p i).blocks (init (p i)) (project i w).length := by
  unfold play
  rw [drive_eq]
  suffices ∀ v : List (Event len), run cut p (v.map Sigma.fst) i =
      after cut (p i).blocks (init (p i)) (project i v).length by
    simpa [project,List.filterMap_reverse] using this w.reverse
  intro v
  induction v with
  | nil => rfl
  | cons a l ih =>
    unfold project at *
    by_cases h : a.1 = i <;> simp [run,h,ih,after]

def Guarantee (cut : Cut) (p : I → Program) (len : I → Nat) (out : I → State) :=
  ∀ w : List (Event len), Linear w →
    play cut p w = (fun i => some (out i)) ∧
    ∀ u v, w = u ++ v → ∀ i, ∃ s, play cut p u i = some s ∧ Healthy s ∧
      (s.code = [] ↔ project i v = [])

theorem interleave {p : I → Program} {out : I → State}
    (tr : ∀ i, Span cut (p i).blocks (init (p i)) (out i) (len i)) :
    Guarantee cut p len out := by
  intro w order
  constructor
  · funext i
    rw [localTime,order i,List.length_range]
    exact (tr i).trace.1
  · rintro u v rfl i
    have eq := congrArg List.length (order i)
    rw [show project i (u ++ v) = project i u ++ project i v from List.filterMap_append,
      List.length_append,List.length_range] at eq
    obtain ⟨s,go,safe,stop⟩ := (tr i).trace.2.2 (project i u).length (by omega)
    rw [localTime]
    exact ⟨s,go,safe,stop.trans (by rw [← List.length_eq_zero_iff]; omega)⟩

def serial (len : I → Nat) (is : List I) : List (Event len) :=
  is.flatMap fun i => (List.finRange (len i)).map (Sigma.mk i)

theorem serialProject (i : I) (is : List I) (nd : is.Nodup) :
    project i (serial len is) = if i ∈ is then List.range (len i) else [] := by
  induction is with
  | nil => simp [project,serial]
  | cons a l ih =>
    obtain ⟨miss,dist⟩ := List.nodup_cons.mp nd
    have eq : ∀ n, (List.finRange n).map Fin.val = List.range n := by
      intro n
      apply List.ext_getElem <;> simp
    rw [show serial len (a::l) =
        (List.finRange (len a)).map (Sigma.mk a) ++ serial len l by simp [serial],
      show ∀ q r : List (Event len), project i (q ++ r) = project i q ++ project i r from
        fun _ _ => List.filterMap_append,ih dist]
    by_cases e : a = i
    · subst a
      simp [project,List.filterMap_map,Function.comp_def,miss,eq]
    · simp [project,List.filterMap_map,Function.comp_def,e,Ne.symm e]

theorem existsLinear {m} (len : Fin m → Nat) :
    Linear (serial len (List.finRange m)) := by
  intro i
  rw [serialProject i _ (List.nodup_finRange m),ite_eq_left (List.mem_finRange i)]

def Ready (D : Fams) (j : Job) :=
  Good (Param.flat D.sig) [] j ∧ Checked D j.term

def Represents (sig : Param.Sig) (j : Job) (s : State) (y : Expr) :=
  ∃ b a vs p, Records (shareAt sig b.ty) p b.objs a ∧ SoundBook sig b ∧ s.stack = temps vs ∧ Live.Sound ⟨a,s.stack,[]⟩ s.store ∧
    FieldsAt b [j.mode] (paintValues [j.mode] vs) [y] ∧
    vs.length = ([j.mode].filter YutaUsage.Grant.live).length ∧
    Star j.term y ∧ Star y (normalOf j.term)

theorem result {sig p j out} (ok : Correct sig p [j] n out) :
    ∃ y, Represents sig j out y := by
  obtain ⟨_,b,vs,a,s,rfl,sound,⟨ys,h,k,size,fields⟩,rec,cov⟩ := ok
  simp only [terms,List.map_cons,List.map_nil,idRun,id_eq] at h k
  cases h with
  | cons l tail =>
    cases tail
    cases k with
    | cons r _ => exact ⟨_,b,a,vs,_,rec,sound,rfl,cov,fields,size,l,r⟩

def lane {D : Fams} (tab : Tabled D) (j : Job) (ok : Ready D j) :=
  emit tab [j.mode] [j.term] (by simpa using ok.2)

theorem lanes {D : Fams} (tab : Tabled D) (jobs : I → Job)
    (ok : ∀ i, Ready D (jobs i)) :
    let p := fun i => lane tab (jobs i) (ok i)
    ∃ len out, ∃ ys : I → Expr, Guarantee (Live.retire D.sig) p len out ∧
      ∀ i, Represents D.sig (jobs i) (out i) (ys i) := by
  have each (i : I) : ∃ n out, Correct D.sig (lane tab (jobs i) (ok i)) [jobs i] n out :=
    derive tab (js := [jobs i]) (by simpa using (ok i).1) (by simpa using (ok i).2)
  obtain ⟨len,h⟩ := Classical.axiomOfChoice each
  obtain ⟨out,cert⟩ := Classical.axiomOfChoice h
  obtain ⟨ys,rep⟩ := Classical.axiomOfChoice (fun i => result (cert i))
  exact ⟨len,out,ys,interleave (fun i => (cert i).1),rep⟩

-- Compositional rules on the original constructors. Only propositions
-- and ordinary functions are needed to describe a nested decomposition.
variable {D : Fams} {js ks : List Job} {xs zs : List Expr}
  {f g : List Expr → List Expr}

def Plan (D : Fams) (xs : List Expr) (js : List Job) (f : List Expr → List Expr) :=
  (∀ j ∈ js, Ready D j) ∧ ∀ ys, Compute.Stars (js.map Job.term) ys → Compute.Stars xs (f ys)

theorem leaves (ok : ∀ j ∈ js, Ready D j) : Plan D (js.map Job.term) js id :=
  ⟨ok,fun _ h => h⟩

theorem separate {ys : List Expr} (h : Compute.Stars (xs ++ zs) ys) :
    Compute.Stars xs (ys.take xs.length) ∧ Compute.Stars zs (ys.drop xs.length) := by
  induction xs generalizing ys with
  | nil => exact ⟨.nil,h⟩
  | cons a l ih =>
    cases h with
    | cons r tail =>
      obtain ⟨p,q⟩ := ih tail
      exact ⟨.cons r p,q⟩

theorem Plan.beside (p : Plan D xs js f) (q : Plan D zs ks g) :
    Plan D (xs ++ zs) (js ++ ks) (fun ys => f (ys.take js.length) ++ g (ys.drop js.length)) := by
  constructor
  · intro j mem
    exact (List.mem_append.mp mem).elim (p.1 j) (q.1 j)
  · intro ys h
    rw [List.map_append] at h
    have sep := separate h
    rw [List.length_map] at sep
    have a := p.2 _ sep.1
    have b := q.2 _ sep.2
    exact (show ∀ {l r}, Compute.Stars l r →
      Compute.Stars (l ++ zs) (r ++ g (ys.drop js.length)) from by
        intro l r h
        induction h with
        | nil => exact b
        | cons r _ ih => exact .cons r ih) a

def makePair (s : Expr) : List Expr → List Expr
  | [a,b] => [.pack s a b]
  | _ => []

theorem Plan.pair {s a b} (p : Plan D [a,b] js f) :
    Plan D [.pack s a b] js (makePair s ∘ f) := by
  refine ⟨p.1,fun ys h => ?_⟩
  simp only [Function.comp_apply]
  generalize eq : f ys = us
  have k : Compute.Stars [a,b] us := eq ▸ p.2 ys h
  cases k with
  | cons l rest =>
    cases rest with
    | cons r tail =>
      cases tail
      exact .cons (Compute.starPack .refl l r) .nil

theorem Plan.node (key : String) (tag : Nat) (p : Plan D xs js f) :
    Plan D [.intro key tag xs] js (fun ys => [.intro key tag (f ys)]) :=
  ⟨p.1,fun ys h => .cons ((p.2 ys h).under (.intro key tag ·) (fun r => .intro r)) .nil⟩

theorem children {j : Job} (ok : Ready D j) (live : j.mode.live = true) :
    (∀ s a b, j.term = .pack s a b → Schedulable D [a,b] j.cost) ∧
    (∀ k i args, j.term = .intro k i args → Schedulable D args j.cost) := by
  rcases j with ⟨m,t,_|tree,u⟩
  · exact False.elim (Bool.false_ne_true ((show m.live = false from ok.1).symm.trans live))
  · obtain ⟨⟨_,paid⟩,ck⟩ := ok
    constructor
    · rintro s a b eq
      change t = _ at eq
      subst t
      exact Schedule.pack ck paid
    · rintro k i args eq
      change t = _ at eq
      subst t
      exact Schedule.node ck paid

theorem direct {u} (h : Schedulable D xs u) :
    ∃ js, bill js = u ∧ Plan D xs js id := by
  obtain ⟨jobs,rfl,h,ok⟩ := h
  exact ⟨jobs,h,leaves ok⟩

theorem family {m : Nat} {a b : Fin m → Expr} (r : ∀ i, Star (a i) (b i)) :
    Compute.Stars (List.ofFn a) (List.ofFn b) := by
  induction m with
  | zero => simp; exact .nil
  | succ m ih =>
    rw [List.ofFn_succ,List.ofFn_succ]
    exact .cons (r 0) (ih (fun i => r i.succ))

def programs (tab : Tabled D) (q : Plan D xs js f) (i : Fin js.length) :=
  lane tab js[i] (q.1 _ (List.getElem_mem _))

variable {kernel : Surface.Kernel} {t ty e : Expr} {o : Fused.Output}

theorem root (hit : Fused.compile kernel t ty = some o)
    (path : Star (Generate.Entry kernel t) e) :
    ∃ u tree, Param.Spends (Param.flat kernel.fams.sig) [] e u ∧
      Ready kernel.fams ⟨linear,e,some tree,u⟩ := by
  obtain ⟨whole,ok,_⟩ := Fused.certified hit
  obtain ⟨u,sp,pay⟩ := (Generate.deriveAt ok whole e path).property
  exact ⟨u,_,sp,⟨rfl,pay⟩,(Generate.atCut ok whole path).1⟩

theorem checked (hit : Fused.compile kernel t ty = some o)
    (path : Star (Generate.Entry kernel t) e) (q : Plan kernel.fams [e] js f) :
    ∃ len out, ∃ ys : Fin js.length → Expr,
      Guarantee (Live.retire kernel.fams.sig) (programs kernel.log.tabled q) len out ∧
      (∀ i : Fin js.length, Represents kernel.fams.sig js[i] (out i) (ys i)) ∧
      ∃ y, f (List.ofFn ys) = [y] ∧ Star (Generate.Entry kernel t) y ∧ Star y (o.normalize ()) := by
  obtain ⟨len,out,ys,g,rep⟩ := lanes kernel.log.tabled (fun i : Fin js.length => js[i])
    (fun i => q.1 _ (List.getElem_mem _))
  refine ⟨len,out,ys,g,rep,?_⟩
  have r : Compute.Stars (js.map Job.term) (List.ofFn ys) := by
    have h := family (a := fun i : Fin js.length => js[i].term) (b := ys) (by
      intro i
      obtain ⟨_,_,_,_,_,_,_,_,_,_,red,_⟩ := rep i
      exact red)
    rw [← congrArg (List.map Job.term) (List.ofFn_getElem (xs := js)),List.map_ofFn]
    exact h
  obtain ⟨_,_,cert⟩ := Fused.certified hit
  have sn := kernel.log.tabled.table.2.ready.strong
    (kernel.module.eq ▸ kernel.module.known : Known kernel.fams (scope kernel.module.items)).formed
    cert.inferred
  have normal := M1.Total.reaches sn
  have back := q.2 _ r
  generalize eq : f (List.ofFn ys) = zs at back ⊢
  cases back with
  | cons h tail =>
    cases tail
    refine ⟨_,rfl,path.trans h,?_⟩
    rw [cert.normal sn]
    exact Surface.Machine.meets (path.trans h) normal.1 normal.2

#print axioms partialOrder
#print axioms existsLinear
#print axioms interleave
#print axioms root
#print axioms children
#print axioms checked
end Weave

namespace Weave
variable {I : Type} [DecidableEq I] {len : I → Nat} {w : List (Event len)}

theorem Linear.occurs (h : Linear w) (a : Event len) : a ∈ w := by
  rcases a with ⟨i,k⟩
  have m : k.val ∈ project i w := by rw [h i]; exact List.mem_range.mpr k.isLt
  obtain ⟨⟨j,l⟩,mem,hit⟩ := List.mem_filterMap.mp m
  by_cases e : j = i
  · subst j
    simp at hit
    exact (Fin.ext hit : l = k) ▸ mem
  · simp [e] at hit

-- The usual definition: every event occurs and no later event precedes
-- an earlier one (reflexivity excludes duplicates).
theorem linear_iff :
    Linear w ↔ (∀ a, a ∈ w) ∧ w.Pairwise (fun a b => ¬ Before b a) := by
  constructor
  · intro h
    refine ⟨h.occurs,List.pairwise_iff_forall_sublist.mpr ?_⟩
    intro a b sub inv
    have sorted : (project a.1 w).Pairwise (· < ·) := by rw [h a.1]; exact List.pairwise_lt_range
    have pair := List.pairwise_iff_forall_sublist.mp (List.pairwise_filterMap.mp sorted) sub
    have lt := pair a.2.val (by simp) b.2.val (by simp [inv.1])
    exact Nat.not_lt_of_ge inv.2 lt
  · rintro ⟨all,sorted⟩ i
    have p : (project i w).Pairwise (· < ·) := by
      apply sorted.filterMap
      intro a b rel x hx y hy
      split at hx <;> simp_all only [Option.some.injEq,reduceCtorEq]
      split at hy <;> simp_all only [Option.some.injEq,reduceCtorEq]
      exact Nat.lt_of_not_ge (fun ge => rel ⟨by grind,by grind⟩)
    apply List.Perm.eq_of_pairwise (fun _ _ _ _ l r => by omega) p List.pairwise_lt_range
    apply (List.perm_ext_iff_of_nodup (p.imp (fun l => Nat.ne_of_lt l)) List.nodup_range).mpr
    intro a
    rw [List.mem_range]
    constructor
    · intro m
      obtain ⟨⟨j,k⟩,_,h⟩ := List.mem_filterMap.mp m
      by_cases e : j = i
      · subst j; simp at h; exact h ▸ k.isLt
      · simp [e] at h
    · intro lt
      exact List.mem_filterMap.mpr ⟨⟨i,⟨a,lt⟩⟩,all _,by simp⟩
#print axioms linear_iff
end Weave

namespace Weave
open UK2 UK3 OneContext Yuta.Memory Schedule

-- Split every live pair and non-nullary constructor, stopping at all
-- other computations. No extra runtime syntax or dependency graph.
def Terminal (j : Job) := j.mode.live = true →
  (∀ s a b, j.term ≠ .pack s a b) ∧
  (∀ k i a args, j.term ≠ .intro k i (a::args))

def Decomposes (D : Fams) (xs : List Expr) :=
  ∃ js f, Plan D xs js f ∧ ∀ j ∈ js, Terminal j

theorem many {D : Fams} {xs u} (h : Schedulable D xs u)
    (ih : ∀ j, Ready D j → j.term ∈ xs → Decomposes D [j.term]) :
    Decomposes D xs := by
  obtain ⟨js,rfl,rfl,ok⟩ := h
  induction js with
  | nil => exact ⟨[],id,leaves (by simp),by simp⟩
  | cons j js rec =>
    obtain ⟨a,f,p,m⟩ := ih j (ok _ (.head _)) (.head _)
    obtain ⟨b,g,q,n⟩ := rec (fun i h => ih i h ∘ List.Mem.tail _)
      (fun i h => ok i (.tail _ h))
    exact ⟨_,_,p.beside q,fun k h => (List.mem_append.mp h).elim (m k) (n k)⟩


theorem decompose {D : Fams} (j : Job) (ok : Ready D j) : Decomposes D [j.term] := by
  classical
  generalize eq : sizeOf j.term = n
  induction n using Nat.strongRecOn generalizing j with
  | ind n ih =>
    by_cases done : Terminal j
    · exact ⟨[j],id,leaves (by simpa using ok),by simpa using done⟩
    simp only [Terminal,Ne,Classical.not_imp,Decidable.not_and_iff_or_not,Classical.not_forall,
      Classical.not_not] at done
    obtain ⟨live,split⟩ := done
    obtain ⟨p,q⟩ := children ok live
    rcases split with ⟨s,a,b,e⟩ | ⟨key,i,a,args,e⟩
    · rw [e] at eq ⊢
      obtain ⟨js,f,h,t⟩ := many (p _ _ _ e) (by
        intro k ready mem
        refine ih _ ?_ k ready rfl
        simp at mem
        rcases mem with l|l <;> rw [l] <;> simp only [Expr.pack.sizeOf_spec] at eq <;> omega)
      exact ⟨_,_,h.pair,t⟩
    · rw [e] at eq ⊢
      obtain ⟨js,f,h,t⟩ := many (q _ _ _ e) (by
        intro k ready mem
        refine ih _ ?_ k ready rfl
        have := List.sizeOf_lt_of_mem mem
        simp only [Expr.intro.sizeOf_spec] at eq
        omega)
      exact ⟨_,_,h.node key i,t⟩

theorem fromTyping {kernel : Surface.Kernel} {t ty e : Expr} {o : Fused.Output}
    (hit : Fused.compile kernel t ty = some o) (path : Star (Generate.Entry kernel t) e) :
    ∃ js f, ∃ q : Plan kernel.fams [e] js f,
      (∀ j ∈ js, Terminal j) ∧
      ∃ len out, ∃ ys : Fin js.length → Expr,
        (∃ w : List (Event len), Linear w) ∧
        Guarantee (Arena.Live.retire kernel.fams.sig) (programs kernel.log.tabled q) len out ∧
        (∀ i : Fin js.length, Represents kernel.fams.sig js[i] (out i) (ys i)) ∧
        ∃ y, f (List.ofFn ys) = [y] ∧ Star (Generate.Entry kernel t) y ∧ Star y (o.normalize ()) := by
  obtain ⟨u,tree,_,ok⟩ := root hit path
  obtain ⟨js,f,q,term⟩ := decompose _ ok
  obtain ⟨len,out,ys,g,r,h⟩ := checked hit path q
  exact ⟨js,f,q,term,len,out,ys,⟨_,existsLinear len⟩,g,r,h⟩

#print axioms fromTyping
end Weave
