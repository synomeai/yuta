import WalkReturn

namespace ReadSub
open UK2 Yuta.Memory Yuta.Memory.Model Arena Arena.Pop Arena.Live
abbrev Mask := Nat → Bool
-- full demand includes the shell, interior demand only follows fields.
structure Need where
  use : Mask
  ask : Bool → Mask

def zero : Mask := fun _ => false
def both (a b : Mask) : Mask := fun j => a j || b j
def bind (a : Mask) (n : Nat) : Mask := fun j => a (j+n)
def fixed (u v : Mask) : Need := ⟨u, fun _ => v⟩
def make (xs : Need) := fixed xs.use (xs.ask true)
def join (x xs : Need) := fixed (both x.use xs.use) (both (x.ask true) (xs.ask true))
def openWith (x : Need) (u v : Mask) := fixed (both x.use u) (both (x.ask false) v)
def alg : Fused.Algebra where
  Term := Need
  Args := Need
  Arms := Mask
  Result := Need
  var j := ⟨fun i => i == j,fun full i => full && i == j⟩
  imm := fixed zero zero
  fn _ _ _ t := fixed (bind t.use 1) (bind t.use 1)
  call f xs := openWith f xs.use (xs.ask true)
  pair _ _ xs := make xs
  node _ _ _ xs := make xs
  split _ _ x t := openWith x (bind t.use 2) (bind (t.ask true) 2)
  dispatch _ x arms := openWith x arms arms
  nil := fixed zero zero
  cons := join
  empty := zero
  branch _ _ x xs := both x.use xs
  finish := id

noncomputable abbrev need (t : Tree) : Need := alg.eval t
noncomputable abbrev args (t : Trees) : Need := alg.args t
noncomputable abbrev arms (t : Methods) : Mask := alg.arms t
theorem combine {x y u v : Mask} (e : x = y) (f : u = v) : both x u = both y v := e ▸ f ▸ rfl
mutual
theorem usage (t : Tree) : (need t).use = t.reads := by
  cases t with
  | var | imm => rfl
  | fn _ _ _ _ t => exact congrArg (fun u => bind u 1) (usage t)
  | call f xs => exact combine (usage f) (usesArgs xs)
  | pair _ _ xs | node _ _ _ xs => exact usesArgs xs
  | split _ _ x t => exact combine (usage x) (congrArg (fun u => bind u 2) (usage t))
  | dispatch _ x bs => exact combine (usage x) (usesArms bs)
theorem usesArgs (t : Trees) : (args t).use = t.reads := by
  cases t with
  | nil => rfl
  | cons x xs => exact combine (usage x) (usesArgs xs)
theorem usesArms (t : Methods) : arms t = t.reads := by
  cases t with
  | nil => rfl
  | cons _ _ x xs => exact combine (usage x) (usesArms xs)
end

structure Cut where
  z : History
  i : Nat
variable {r c o : Rho} {m n : Mask} {h w : World} {s s' : Slot} {v : Value} {d : Cut}
def clean (d : Cut) (v : Value) := ¬Flow.ReadsAt d.z [⟨linear,v⟩] d.i
def safe (d : Cut) (b : Bool) (v : Value) :=
  clean d v ∨ (b = false ∧ v = .ptr d.i)
def Env (d : Cut) (r : Rho) (m : Mask) :=
  ∀ j s, r[j]? = some (some s) → safe d (m j) s.val
def all : Mask := fun _ => true
def Good (d : Cut) (r : Rho) := ∀ s, some s ∈ r → clean d s.val
theorem good : Good d r ↔ Env d r all := by
  constructor
  · exact fun f j s e => .inl (f s (List.mem_iff_getElem?.mpr ⟨j,e⟩))
  · intro f s mem
    obtain ⟨j,e⟩ := List.mem_iff_getElem?.mp mem
    simpa [safe,all] using f j s e

theorem Env.weaken (e : Env d r m) (p : ∀ j, n j = true → m j = true) : Env d r n := by
  intro j s g
  rcases e j s g with a|⟨a,b⟩
  · exact .inl a
  · exact .inr ⟨Bool.eq_false_iff.mpr (fun h => by have := p j h; simp [a] at this),b⟩
theorem Env.left (e : Env d r (both m n)) : Env d r m :=
  e.weaken fun j h => by simp [both,h]
theorem Env.right (e : Env d r (both m n)) : Env d r n :=
  e.weaken fun j h => by simp [both,h]
theorem Good.env (e : Good d r) (m) : Env d r m :=
  (good.mp e).weaken fun _ _ => rfl
theorem Env.cons {x} (e : Env d r (bind m 1))
    (a : ∀ s, x = some s → safe d (m 0) s.val) : Env d (x::r) m := by
  intro j s h
  cases j with
  | zero => exact a s (Option.some.inj h)
  | succ j => exact e j s h
theorem Env.tail {x} (e : Env d (x::r) m) : Env d r (bind m 1) :=
  fun j s h => e (j+1) s h
theorem noPtr (p : ∀ j, v ≠ .ptr j) : clean d v := by
  suffices ∀ j, ¬Flow.ReadsAt d.z [⟨linear,v⟩] j from this _
  intro j a
  generalize eq : [Slot.mk linear v] = xs at a
  induction a with
  | root h => subst_vars; simp [vals] at h; exact p _ h.symm
  | field _ _ _ ih => exact ih eq
theorem fetch (f : Fetch s v s') {b} (e : safe d b s.val) :
    safe d b v ∧ safe d b s'.val := by
  cases f
  · exact ⟨e,.inl (noPtr (by intro j; simp [tomb]; split <;> simp))⟩
  · exact ⟨e,e⟩
theorem gather (g : Gather m r c o) : (Env d r m → Good d c) ∧
    ∀ n, Env d r n → Env d o n := by
  induction g with
  | nil => exact ⟨by simp [Good],fun _ e => e⟩
  | skip _ _ ih =>
    constructor
    · intro e s mem; exact ih.1 e.tail s (by simpa using mem)
    · intro n e; exact (ih.2 _ e.tail).cons fun s a => e 0 s (congrArg some a)
  | take h f _ ih =>
    constructor
    · intro e s mem
      rcases List.mem_cons.mp mem with a|a
      · cases a; simpa [safe,h] using e 0 _ rfl
      · exact ih.1 e.tail s a
    · intro n e
      refine (ih.2 _ e.tail).cons ?_
      rintro s a; cases a; exact (fetch f (e 0 _ rfl)).2


def Slots (d : Cut) (fs : Stack) := ∀ s ∈ fs, clean d s.val
def Values (d : Cut) (vs : List Value) := ∀ v ∈ vs, clean d v
def Fits (d : Cut) (w : World) :=
  Ordered d.z ∧ ∀ (j : Nat) (o : Object), w[j]? = some o → ∃ k, d.z[j]? = some (k,o.slots)
theorem Fits.pre (e : Fits d w) (p : h <+: w) : Fits d h := by
  obtain ⟨ys,rfl⟩ := p
  exact ⟨e.1,fun j x g => e.2 j x (by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp g).choose]; exact g)⟩
theorem redirect {xs ys : Stack} (inc : ∀ j, Value.ptr j ∈ vals xs → Flow.ReadsAt d.z ys j)
    {j} (a : Flow.ReadsAt d.z xs j) : Flow.ReadsAt d.z ys j := by
  induction a with
  | root m => exact inc _ m
  | field _ g m ih => exact .field (ih inc) g m
theorem older {xs : Stack} {j l : Nat} (ord : Ordered d.z) (b : Below xs j)
    (a : Flow.ReadsAt d.z xs l) : l < j := by
  induction a with
  | root m => exact b _ m
  | field _ g m ih => exact Nat.lt_trans (ord _ _ _ g _ m) (ih b)
theorem fields {j obj} (fit : Fits d h) (g : h[j]? = some obj) (e : safe d false (.ptr j)) :
    Slots d obj.slots := by
  obtain ⟨k,get⟩ := fit.2 _ _ g
  intro s mem seen
  have child : Flow.ReadsAt d.z obj.slots d.i :=
    redirect (d := d) (fun l m => .root (List.mem_map.mpr ⟨s,mem,by simpa [vals,eq_comm] using m⟩)) seen
  rcases e with a|⟨_,a⟩
  · exact a (redirect (d := d) (fun l m => .field (.root (by simp [vals])) get m) child)
  · have lt := older (d := d) fit.1 (fit.1 _ _ _ get) child
    cases a; exact Nat.lt_irrefl _ lt
theorem fresh {obj} (fit : Fits d (h ++ [obj])) (lt : d.i < h.length)
    (e : Slots d obj.slots) : clean d (.ptr h.length) := by
  intro seen
  have loanRead : Flow.ReadsAt d.z [OriginDrop.loan h.length] d.i :=
    redirect (d := d) (fun _ m => .root (by simpa [vals,OriginDrop.loan] using m)) seen
  obtain ⟨k,get⟩ := fit.2 h.length obj (by simp)
  rcases WalkEmit.Return.outerOrField loanRead with a|⟨_,_,hit,path⟩
  · exact Nat.ne_of_lt lt a
  · rw [get] at hit; cases hit
    obtain ⟨s,m,a⟩ := Lifetime.root path
    exact e s m (redirect (d := d) (fun _ p => .root (by simpa [vals] using p)) a)
theorem expand {ms fs} (ex : Expand ms fs r) (ok : Slots d fs) : Good d r := by
  intro s m
  exact ok s (by rw [← ex.sizes.2.2]; exact List.mem_filterMap.mpr ⟨_,m,rfl⟩)
theorem painted {vs} (ms) (e : Values d vs) : Slots d (paintValues ms vs) := by
  unfold paintValues
  generalize ms.filter _ = ls
  induction ls generalizing vs with
  | nil => simp [Slots]
  | cons x xs ih =>
    cases vs with
    | nil => simp [Slots]
    | cons y ys =>
      intro s m
      rcases List.mem_cons.mp m with rfl|m
      · exact e y (.head _)
      · exact ih (fun v a => e v (.tail _ a)) s m
theorem Good.filter (e : Good d r) : Slots d (r.filterMap id) := by
  intro s m; obtain ⟨x,a,b⟩ := List.mem_filterMap.mp m; exact e s (by rwa [← show x = some s from b])
theorem Good.append (a : Good d r) (b : Good d o) : Good d (r ++ o) :=
  fun s m => (List.mem_append.mp m).elim (a s) (b s)
theorem Env.push {xs} (e : Env d r (bind m xs.length)) (a : Good d xs) : Env d (xs ++ r) m := by
  intro j s g
  by_cases l : j < xs.length
  · rw [List.getElem?_append_left l] at g
    exact .inl (a s (List.mem_iff_getElem?.mpr ⟨_,g⟩))
  · rw [List.getElem?_append_right (by omega)] at g
    simpa [bind,Nat.sub_add_cancel (Nat.le_of_not_lt l)] using e _ _ g
theorem Env.pop {xs} (e : Env d (xs ++ r) m) : Env d r (bind m xs.length) := by
  intro j s g
  exact e (j+xs.length) s (by rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel]; exact g)



def Frame (r o : Rho) := ∀ (j : Nat) (s : Slot), o[j]? = some (some s) →
  ∀ i, s.val = .ptr i → ∃ t : Slot, r[j]? = some (some t) ∧ t.val = .ptr i
theorem Frame.env (f : Frame r o) (e : Env d r m) : Env d o m := by
  intro j s g
  by_cases a : ∃ i, s.val = .ptr i
  · obtain ⟨i,b⟩ := a
    obtain ⟨t,k,l⟩ := f j s g i b
    rw [b,← l]; exact e _ _ k
  · exact .inl (noPtr (not_exists.mp a))
theorem Frame.trans (f : Frame r c) (g : Frame c o) : Frame r o := by
  intro j s a i b; obtain ⟨_,k,l⟩ := g _ _ a _ b; exact f _ _ k _ l
theorem same : Frame r r := fun _ s h _ e => ⟨s,h,e⟩
theorem Frame.drop {xs ys : Rho} (f : Frame (xs ++ r) (ys ++ o)) (len : xs.length = ys.length) :
    Frame r o := by
  intro j s a i b
  have h := f (j+ys.length) s (by rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel]; exact a) i b
  rwa [List.getElem?_append_right (by omega),len,Nat.add_sub_cancel] at h
theorem intact (f : Fetch s v s') (a : s'.val = .ptr i) : s.val = .ptr i := by
  cases f
  · simp [tomb] at a; split at a <;> contradiction
  · exact a
theorem retained (g : Gather m r c o) : Frame r o := by
  induction g with
  | nil => exact same
  | skip _ _ ih =>
    intro j s a i b; cases j
    · exact ⟨_,a,b⟩
    · exact ih _ _ a _ b
  | take _ f _ ih =>
    intro j s a i b; cases j
    · simp at a; subst_vars; exact ⟨_,rfl,intact f b⟩
    · exact ih _ _ a _ b
theorem fetched {j : Nat} (a : r[j]? = some (some s)) (f : Fetch s v s') :
    Frame r (r.set j (some s')) := by
  intro k y g i b
  by_cases e : j = k
  · subst k
    have lt := (List.getElem?_eq_some_iff.mp a).choose
    simp [lt] at g
    subst_vars; exact ⟨_,a,intact f b⟩
  · exact ⟨_,by simpa [List.getElem?_set,e,Ne.symm e] using g,b⟩
def Runs (h : World) (r : Rho) (t : Tree) (w : World) (o : Rho) (v : Value) :=
  h <+: w ∧ Frame r o ∧ ∀ d, Fits d w → d.i < h.length →
    ∀ b, Env d r ((need t).ask b) → safe d b v
def Many (h : World) (r : Rho) (t : Trees) (w : World) (o : Rho) (vs : List Value) :=
  h <+: w ∧ Frame r o ∧ ∀ d, Fits d w → d.i < h.length →
    Env d r ((args t).ask true) → Values d vs
def Call (h : World) (v : Value) (vs : List Value) (w : World) (y : Value) :=
  h <+: w ∧ ∀ d, Fits d w → d.i < h.length → safe d false v → Values d vs → clean d y
def CaseOf (h : World) (r : Rho) (v : Value) (w : World) (y : Value) :=
  h <+: w ∧ ∀ d, Fits d w → d.i < h.length → Good d r → safe d false v → clean d y
def Feeding (h : World) (r : Rho) (v : Value) (parts : Rho) (w : World) (y : Value) :=
  h <+: w ∧ ∀ d, Fits d w → d.i < h.length → Good d r → clean d v → Good d parts → clean d y
theorem full (a : safe d true v) : clean d v := by simpa [safe] using a
theorem later (e : h <+: w) (a : d.i < h.length) : d.i < w.length :=
  Nat.lt_of_lt_of_le a e.length_le
theorem Runs.good {t} (q : Runs h r t w o v) (fit : Fits d w) (lt : d.i < h.length)
    (e : Good d r) : clean d v := full (q.2.2 d fit lt true (e.env _))
theorem pairEnv {parts : Rho} (l : parts.length = 2) (p : Good d parts)
    (e : Env d r (bind m 2)) : Env d (parts.reverse ++ r) m :=
  Env.push (by simpa [l] using e) (fun s h => p s (by simpa using h))


theorem tailGood {x} (e : Good d (x::r)) : Good d r := fun s m => e s (.tail _ m)
theorem nothing : Values d [] := by simp [Values]
theorem single (p : clean d v) : Values d [v] := by simpa [Values]
theorem semantics {sh t} (ev : Eval sh h r t w o v) : Runs h r t w o v := by
  induction ev using Eval.rec
    (motive_2 := fun h r ts w out vs _ => Many h r ts w out vs)
    (motive_3 := fun h f xs w y _ => Call h f xs w y)
    (motive_4 := fun _ _ h caps x w y _ => CaseOf h caps x w y)
    (motive_5 := fun _ _ h r x ps _ w _ y _ => Feeding h r x ps w y) with
  | imm => exact ⟨List.prefix_refl _,same,fun _ _ _ _ _ => .inl (noPtr (by simp))⟩
  | @var _ j _ _ _ _ a f =>
    refine ⟨List.prefix_refl _,fetched a f,?_⟩
    intro d fit lt b e
    have E : Env d _ (fun i => b && i == j) := e
    simpa using (fetch f (E j _ a)).1
  | @fn _ _ _ _ _ _ _ body _ g _ =>
    refine ⟨List.prefix_append _ _,retained g,?_⟩
    intro d fit lt b e
    have E : Env d _ (bind (need body).use 1) := e
    rw [usage] at E
    exact .inl (fresh fit lt ((gather g).1 E).filter)
  | pair _ _ _ x | node _ _ _ x =>
    refine ⟨x.1.trans (List.prefix_append _ _),x.2.1,?_⟩
    intro d fit lt b e
    exact .inl (fresh fit (later x.1 lt)
      (painted _ (x.2.2 d (fit.pre (List.prefix_append _ _)) lt e)))
  | call _ _ _ xs f invoke =>
    refine ⟨xs.1.trans (f.1.trans invoke.1),xs.2.1.trans f.2.1,?_⟩
    intro d fit lt b e
    change Env d _ (both _ _) at e
    exact .inl (invoke.2 d fit (later f.1 (later xs.1 lt))
      (f.2.2 d (fit.pre invoke.1) (later xs.1 lt) false (xs.2.1.env e.left))
      (xs.2.2 d (fit.pre (f.1.trans invoke.1)) lt e.right))
  | split _ get _ ex _ len _ x t =>
    refine ⟨x.1.trans t.1,x.2.1.trans (t.2.1.drop (by simp [ex.sizes.1,len])),?_⟩
    intro d fit lt b e
    change Env d _ (both _ _) at e
    have p := expand ex (fields (fit.pre t.1) get (x.2.2 d (fit.pre t.1) lt false e.left))
    exact .inl (full (t.2.2 d fit (later x.1 lt) true
      (pairEnv ex.sizes.1 p (x.2.1.env e.right))))
  | dispatch g _ _ x pick =>
    refine ⟨x.1.trans pick.1,(retained g).trans x.2.1,?_⟩
    intro d fit lt b e
    change Env d _ (both _ _) at e
    exact .inl (pick.2 d fit (later x.1 lt)
      ((gather g).1 (by rw [← usesArms]; exact e.right))
      (x.2.2 d (fit.pre pick.1) lt false ((retained g).env e.left)))
  | nil => exact ⟨List.prefix_refl _,same,fun _ _ _ _ => nothing⟩
  | cons _ _ xs x =>
    refine ⟨xs.1.trans x.1,xs.2.1.trans x.2.1,?_⟩
    intro d fit lt e v m
    change Env d _ (both _ _) at e
    rcases List.mem_cons.mp m with rfl|m
    · exact full (x.2.2 d fit (later xs.1 lt) true (xs.2.1.env e.left))
    · exact xs.2.2 d (fit.pre x.1) lt e.right v m
  | select get _ _ ex _ _ _ method feed =>
    refine ⟨method.1.trans feed.1,?_⟩
    intro d fit lt e a
    exact feed.2 d fit (later method.1 lt) (good.mpr (method.2.1.env (good.mp e)))
      (method.good (fit.pre feed.1) lt e)
      (expand ex (fields (fit.pre (method.1.trans feed.1)) get a))
  | done => exact ⟨List.prefix_refl _,fun _ _ _ _ e _ => e⟩
  | direct _ _ apply next =>
    refine ⟨apply.1.trans next.1,?_⟩
    intro d fit lt e a p
    refine next.2 d fit (later apply.1 lt) e
      (apply.2 d (fit.pre next.1) lt (.inl a) ?_) (tailGood p)
    intro v m
    obtain ⟨s,u,rfl⟩ := List.mem_map.mp m
    exact p s (List.mem_cons.mpr (.inl (Option.mem_toList.mp u).symm))
  | erased _ _ _ a b next =>
    refine ⟨a.1.trans (b.1.trans next.1),?_⟩
    intro d fit lt e f p
    have g := a.2 d (fit.pre (b.1.trans next.1)) lt (.inl f) nothing
    exact next.2 d fit (later b.1 (later a.1 lt)) e
      (b.2 d (fit.pre next.1) (later a.1 lt) (.inl g) nothing) (tailGood p)
  | recurse _ _ g _ _ _ a pick b next =>
    refine ⟨a.1.trans (pick.1.trans (b.1.trans next.1)),?_⟩
    intro d fit lt e f p
    have val := p _ (.head _)
    have l := later a.1 lt
    have j := fit.pre (b.1.trans next.1)
    have v := a.2 d (j.pre pick.1) lt (.inl f) (by split; exact single val; exact nothing)
    have ih := pick.2 d j l ((gather g).1 (e.env _)) (.inl val)
    have q := b.2 d (fit.pre next.1) (later pick.1 l) (.inl v) (single ih)
    exact next.2 d fit (later b.1 (later pick.1 l))
      (good.mpr ((retained g).env (good.mp e))) q (tailGood p)
  | _ =>
    intros
    rename_i get len ok ex allow _ clear body
    refine ⟨body.1,?_⟩
    intro d fit lt f xs
    have caps := fields (fit.pre body.1) get f
    refine body.good fit lt ((expand ex (painted _ xs)).append ?_)
    intro s a; exact caps s (List.mem_filterMap.mpr ⟨_,a,rfl⟩)


-- A caller substitutes zero or more argument positions for a right.
-- false denotes a direct pointer, true a possible path through fields.
abbrev Route := List (Nat × Bool)
abbrev Sub := Nat → Route
def subst (σ : Sub) (xs : Route) : Route :=
  xs.flatMap fun (j,b) => (σ j).map fun (k,c) => (k,b || c)
def compose (σ τ : Sub) : Sub := fun j => subst σ (τ j)
def identity : Sub := fun j => [(j,false)]
theorem unit (xs : Route) : subst identity xs = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [subst,identity] at ih ⊢
theorem chain (σ τ : Sub) (xs : Route) :
    subst σ (subst τ xs) = subst (compose σ τ) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [subst,List.flatMap_cons,List.flatMap_append] at ih ⊢
    rw [ih]; congr 1
    simp [compose,subst,List.map_flatMap,List.flatMap_map,Function.comp_def,Bool.or_assoc]
theorem together (s t : UK3.Sub) (σ τ : Sub) (x : Expr) (xs : Route) :
    (UK3.run s (UK3.run t x),subst σ (subst τ xs)) =
      (UK3.run (UK3.run s ∘ t) x,subst (compose σ τ) xs) :=
  congr (congrArg Prod.mk (UK3.runRun s t x)) (chain σ τ xs)

def query (b : Bool) (n : Need) (xs : Route) : Bool :=
  xs.any fun (j,c) => if c then n.use j else n.ask b j
abbrev keeps := query true
def Covers (a : History) (r : Rho) (i : Nat) (xs : Route) :=
  ∀ (j : Nat) (s : Slot), r[j]? = some (some s) →
    Flow.ReadsAt a [⟨linear,s.val⟩] i →
      (j,true) ∈ xs ∨ ((j,false) ∈ xs ∧ s.val = .ptr i)

theorem shrink {a z : History} {xs : Stack} {i} (p : a <+: z)
    (ord : Ordered a) (b : Below xs a.length) (e : Flow.ReadsAt z xs i) :
    Flow.ReadsAt a xs i := by
  induction e with
  | root m => exact .root m
  | field _ g m ih =>
    have seen := ih b
    have lt := below ord b seen
    obtain ⟨ys,rfl⟩ := p
    rw [List.getElem?_append_left lt] at g
    exact .field seen g m

theorem pull {b : Bool} {a z : History} {i t xs} (p : a <+: z) (ord : Ordered a)
    (low : Below (Lifetime.inputs (Tree.reads t) r) a.length)
    (cov : Covers a r i xs) (free : query b (need t) xs = false) :
    Env ⟨z,i⟩ (selectEnv t.reads r) ((need t).ask b) := by
  intro j s get
  obtain ⟨used,hit⟩ := selected get
  by_cases no : clean ⟨z,i⟩ s.val
  · exact .inl no
  have mem : s ∈ Lifetime.inputs t.reads r :=
    List.mem_filterMap.mpr ⟨_,List.mem_iff_getElem?.mpr ⟨_,get⟩,rfl⟩
  have b : Below [⟨linear,s.val⟩] a.length := fun k h =>
    low k (List.mem_map.mpr ⟨s,mem,by simpa [vals,eq_comm] using h⟩)
  unfold query at free
  have f := List.any_eq_false.mp free
  rcases cov j s hit (shrink p ord b (Classical.byContradiction no)) with m|⟨m,e⟩
  · have h := f _ m
    simp [usage,used] at h
  · exact .inr ⟨Bool.eq_false_iff.mpr (f _ m),e⟩

abbrev backend := Fused.Algebra.machine.product alg
abbrev target := Fused.runtime backend
abbrev Code := Fused.Code backend
structure Output where
  frag : Frag
  rights : Need
def emit {sig g t} (c : Code sig g t) : Output :=
  let q : Frag × Need := c.gen id
  ⟨q.1,q.2⟩
theorem emitted {sig g t u tr} (c : Code sig g t) (p : Paid (Param.flat sig) g t tr u) :
    emit c = ⟨tr.lower,need tr⟩ := by
  rw [emit,← c.atId p.tree,Fused.Algebra.product_eval,Fused.Algebra.lower]

-- Static slot numbers and dynamic addresses are different namespaces.
def drops (n : Need) (σ : Sub) (owners : List Nat) :=
  owners.filter fun j => !(keeps n (σ j))
def execute (ids : List Nat) (loc : Nat → Nat) (store : Store) :=
  (ids.map loc).foldl Live.release store


open OneContext OriginDrop
variable {store : Store} {H : Owner.Memory} {L : Owner.Tickets}
theorem runAll {x y : Config} {bs} (tr : Trace bs x y) (ok : Sound x store)
    (own : Owner.Tracks store H L) (done : y.code = []) :
    ∃ t h l N, Sound y t ∧ Owner.Tracks t h l ∧
      (∀ i, Has store i → l i = L i) ∧
      ∀ n ≥ N, OriginDrop.run bs (Pop.frame store x) n = some (Pop.frame t y) := by
  induction tr generalizing store H L with
  | nil =>
    refine ⟨_,_,_,0,ok,own,fun _ _ => rfl,?_⟩
    intro n _; cases n <;> simp [OriginDrop.run,Pop.frame,done]
  | @cons x y z step tail ih =>
    obtain ⟨t,change,exec,post⟩ := Live.advance step ok
    have stable : ∃ h l, Owner.Tracks t h l ∧ ∀ i, Has store i → l i = L i := by
      rcases change with rfl|⟨row,rfl⟩
      · exact ⟨_,_,own,fun _ _ => rfl⟩
      have empty : Pop.get store.rows store.next = none := by
        cases e : Pop.get store.rows store.next with
        | none => rfl
        | some => exact (Nat.lt_irrefl _ ((exactGuard ok).sorted.bound e)).elim
      obtain ⟨h,l,_,auth,_,keep⟩ := Owner.allocateAt own empty row
      exact ⟨h,l,auth,fun i ⟨_,g⟩ => (keep i (Nat.ne_of_lt ((exactGuard ok).sorted.bound g))).2⟩
    obtain ⟨h,l,auth,keep⟩ := stable
    obtain ⟨t',h',l',N,sound,track,preserve,loop⟩ := ih post auth done
    refine ⟨_,_,_,N+1,sound,track,?_,?_⟩
    · intro i old
      have has := (own.2 i).mp old
      rw [← keep i old] at has
      exact (preserve i ((auth.2 i).mpr has)).trans (keep i old)
    · have non : (Pop.frame store x).code.isEmpty = false := by cases step <;> rfl
      rintro (_|n) le
      · omega
      simp [OriginDrop.run,non,exec,loop n (by omega)]

def startAt (q : Output) (a : History) (r : Rho) (bs : Blocks) (rest : Stack) : Config :=
  let env := selectEnv q.rights.use r
  let xs := env.filterMap id
  ⟨a,xs ++ rest,(q.frag.code (Yuta.Memory.dense env) bs).1 ++ Frag.cleanup xs.length⟩
def finishRun (blocks : Blocks) (ids : List Nat) (loc : Nat → Nat)
    (x : Arena.Frame Store) (fuel : Nat) := do
  let y ← OriginDrop.run blocks x fuel
  return {y with store := execute ids loc y.store}

-- Substitute the result as variable zero. Old positions are lifted by one.
def pass (n : Need) (xs : Route) : Route :=
  let tail := xs.map fun (j,b) => (j+1,b)
  if keeps n xs then (0,query false n xs)::tail else tail

theorem passSound {sh t a z xs i}
    (ev : Eval sh h (selectEnv (Tree.reads t) r) t w o v)
    (p : a <+: z) (ord : Ordered a) (fit : Fits ⟨z,i⟩ w) (lt : i < h.length)
    (low : Below (r.filterMap id) a.length)
    (cov : Covers a r i xs) (m : YutaUsage.Grant) :
    Covers z (some ⟨m,v⟩::r) i (pass (need t) xs) := by
  have sub : Below (Lifetime.inputs t.reads r) a.length := by
    intro j mem
    obtain ⟨y,k,e⟩ := List.mem_map.mp mem
    obtain ⟨q,b,g⟩ := List.mem_filterMap.mp k
    change q = some y at g
    subst q
    obtain ⟨l,get⟩ := List.mem_iff_getElem?.mp b
    exact low _ (List.mem_map.mpr ⟨y,List.mem_filterMap.mpr
      ⟨_,List.mem_iff_getElem?.mpr ⟨_,(selected get).2⟩,rfl⟩,e⟩)
  intro j s get seen
  cases j with
  | zero =>
    simp at get; subst_vars
    have rule := (semantics ev).2.2 _ fit lt
    unfold pass
    split
    · cases e : query false (need t) xs with
      | true => exact .inl (.head _)
      | false =>
        rcases rule false (pull p ord sub cov e) with no|⟨_,eq⟩
        · exact (no seen).elim
        · exact .inr ⟨.head _,eq⟩
    · rename_i no
      exact (full (rule true (pull p ord sub cov (Bool.eq_false_iff.mpr no))) seen).elim
  | succ j =>
    have hit : r[j]? = some (some s) := get
    have b : Below [⟨linear,s.val⟩] a.length := fun k g => low k
      (List.mem_map.mpr ⟨s,List.mem_filterMap.mpr
        ⟨_,List.mem_iff_getElem?.mpr ⟨_,hit⟩,rfl⟩,by simpa [vals,eq_comm] using g⟩)
    have lift : ∀ b, (j,b) ∈ xs → (j+1,b) ∈ pass (need t) xs := by
      intro b hb
      unfold pass; split
      · exact .tail _ (List.mem_map.mpr ⟨_,hb,rfl⟩)
      · exact List.mem_map.mpr ⟨_,hb,rfl⟩
    exact (cov j s hit (shrink p ord b seen)).imp (lift _) (fun e => ⟨lift _ e.1,e.2⟩)

structure Plan where
  program : Program
  ids : List Nat
  stack : Stack

def plan (q : Output) (r : Rho) (bs : Blocks) (rest : Stack) (routes : Sub) (owners : List Nat) : Plan :=
  let env := selectEnv q.rights.use r
  let xs := env.filterMap id
  let (ops,blocks) := q.frag.code (Yuta.Memory.dense env) bs
  ⟨⟨ops ++ Frag.cleanup xs.length,blocks⟩,drops q.rights routes owners,xs ++ rest⟩

def Plan.run (p : Plan) (loc : Nat → Nat) (store : Store) (fuel : Nat) :=
  finishRun p.program.blocks p.ids loc ⟨store,p.stack,p.program.entry⟩ fuel

theorem planEq (q : Output) (r : Rho) (bs : Blocks) (rest : Stack) (routes : Sub)
    (owners : List Nat) (loc : Nat → Nat) (a : History) (store : Store) (fuel : Nat) :
    (plan q r bs rest routes owners).run loc store fuel =
      finishRun (q.frag.code (Yuta.Memory.dense (selectEnv q.rights.use r)) bs).2
        (drops q.rights routes owners) loc (Pop.frame store (startAt q a r bs rest)) fuel := rfl

theorem checked {D : Fams} {p : Program} {rest : Stack} {a : History} {bs : Blocks}
    {g : Ctx} {t : Expr} {b : Book} {σ : UK3.Sub} {u : Uses} {tree : Tree}
    (c : Code D.sig g t) (routes : Sub) (owners : List Nat) (loc : Nat → Nat)
    (tab : Tabled D) (paid : Paid (Param.flat D.sig) g t tree u)
    (st : Stock D.sig b g σ r u tree.reads) (maps : Param.Maps D.sig σ g [])
    (book : SoundBook D.sig b) (ck : Checked D (UK3.run σ t))
    (win : Window p bs (OriginDrop.code tree r bs).2)
    (ok : Sound (startAt (emit c) a r bs rest) store)
    (link : Corresponds (shareAt D.sig b.ty) p b.objs a) (ord : Ordered a)
    (caller : SlotsOK (shareAt D.sig b.ty) rest)
    (auth : Owner.Tracks store H L)
    (nd : (owners.map loc).Nodup)
    (bound : ∀ j ∈ owners, Has store (loc j) ∧ Covers a r (loc j) (routes j) ∧
      ¬Flow.ReadsAt a rest (loc j)) :
    let ids := drops (emit c).rights routes owners
    ∃ b' v w z pre h l N,
      UK3.Star (UK3.run σ t) w ∧ Points b' v w ∧
      Corresponds (shareAt D.sig b'.ty) p b'.objs z ∧
      (∀ i xs mode, i < a.length → Below (r.filterMap id) a.length → Covers a r i xs →
        Covers z (some ⟨mode,v⟩::r) i (pass (emit c).rights xs)) ∧
      Sound (resumed z v rest []) (execute ids loc pre) ∧
      Owner.Tracks (execute ids loc pre) (Uniqueness.returnCells (ids.map loc) h)
        (Uniqueness.returnRights (ids.map loc) l) ∧
      (∀ i ∈ ids.map loc, ∀ e, Trace p.blocks (resumed z v rest []) e → ¬Visible e i) ∧
      ∀ n ≥ N, finishRun p.blocks ids loc (Pop.frame store (startAt (emit c) a r bs rest)) n =
        some (Pop.frame (execute ids loc pre) (resumed z v rest [])) := by
  rw [emitted c paid] at ok ⊢
  simp only [startAt,usage] at ok ⊢
  change Sound (entry a tree r bs rest) store at ok
  obtain ⟨b',v,w,z,ext,sb,red,pt,corr,path,ev,_⟩ :=
    bodyWitness tab paid st maps book ck win ok link ord caller
  have valid := validOf ok ord
  have low : Below (Lifetime.inputs tree.reads r ++ rest) a.length := valid.2
  have order : Ordered z := (invariant path.trace valid).1
  obtain ⟨pre,h,l,N,last,tickets,keep,run⟩ := runAll path.trace ok auth rfl
  let ids := drops (need tree) routes owners
  have sub : (ids.map loc).Sublist (owners.map loc) := (List.filter_sublist).map _
  have held : ∀ i ∈ ids.map loc, Has pre i := by
    intro i m
    obtain ⟨j,mj,rfl⟩ := List.mem_map.mp (sub.subset m)
    have old := (bound j mj).1
    rw [tickets.2,keep _ old]; exact (auth.2 _).mp old
  have invisible : ∀ i ∈ ids.map loc, ¬Flow.ReadsAt z [ret v] i ∧ ¬Flow.ReadsAt z rest i := by
    intro i m
    obtain ⟨j,mj,rfl⟩ := List.mem_map.mp m
    obtain ⟨mem,free⟩ := List.mem_filter.mp mj
    obtain ⟨⟨row,get⟩,cov,no⟩ := bound j mem
    have lt := (exactGuard ok).sorted.bound get
    rw [(exactGuard ok).size] at lt
    have lt' : loc j < b.objs.length := link.size ▸ (show loc j < a.length from lt)
    have fit : Fits ⟨z,loc j⟩ b'.objs := by
      refine ⟨order,?_⟩
      intro k obj hit
      obtain ⟨kind,g,_⟩ := corr.find hit
      exact ⟨kind,g⟩
    have env := pull (b := true) (t := tree) (z := z) path.grows ord (belowAppend.mp low).1 cov (by simpa using free)
    exact ⟨full ((semantics ev).2.2 _ fit lt' true env),
      fun read => no (shrink path.grows ord (belowAppend.mp low).2 read)⟩
  obtain ⟨safe,rights,future⟩ :=
    (Lifetime.relinquish (xs := [ret v]) (rest := rest) p.blocks rfl last tickets
      (nd.sublist sub) held).mpr invisible
  refine ⟨b',v,w,z,pre,h,l,N,red,pt,corr,?_,safe,rights,future,?_⟩
  · intro i xs m lt low cov
    apply passSound ev path.grows ord _ (link.size ▸ lt) low cov m
    refine ⟨order,?_⟩
    intro k obj hit
    obtain ⟨kind,g,_⟩ := corr.find hit
    exact ⟨kind,g⟩
  intro n le
  change finishRun p.blocks ids loc (Pop.frame store (entry a tree r bs rest)) n = _
  rw [finishRun,run n le]
  rfl


-- For an independent batch the owner and input indices coincide.
-- Every shell may reference older shared storage.
theorem independent {a : History} {loc : Nat → Nat} {base : Nat}
    (ord : Ordered a) (distinct : ∀ j k, loc j = loc k → j = k)
    (layout : ∀ (j : Nat) (s : Slot), r[j]? = some (some s) →
      s.val = .ptr (loc j) ∧ ∀ k fs, a[loc j]? = some (k,fs) → Below fs base)
    (j : Nat) (old : base ≤ loc j) : Covers a r (loc j) (identity j) := by
  intro k s get seen
  obtain ⟨val,fields⟩ := layout k s get
  rw [val] at seen
  have reach : Flow.ReadsAt a [loan (loc k)] (loc j) :=
    redirect (d := ⟨a,loc j⟩) (fun _ m => .root (by simpa [vals,loan] using m)) seen
  rcases WalkEmit.Return.outerOrField reach with eq|⟨_,_,hit,path⟩
  · exact .inr ⟨by simp [identity,distinct _ _ eq],val.trans (congrArg Value.ptr eq.symm)⟩
  · exact (Nat.not_lt_of_ge old (older (d := ⟨a,loc j⟩) ord (fields _ _ hit) path)).elim

def compile {D : Fams} {S : Scope} (tab : Tabled D) (n : Known D S)
    (env : WalkWith.Bindings (Fused.Code backend) D.sig S) (t a : Expr) : Option Output :=
  match Fused.check (src := target) tab n env t a with
  | .no _ => none
  | .yes o => some (emit o.term)
#print axioms semantics
#print axioms passSound
#print axioms checked
end ReadSub


namespace ReadSub
open UK2 UK3 OneContext Param Yuta.Memory Yuta.Memory.Model
variable {D : Fams} {S : Scope}
def Funded (D : Fams) (S : Scope) :=
  ∃ F, OneContext.Pays D S F ∧ ∀ u, Budget S.frame u → Budget (Param.frame D.sig S.ctx) (F u)
theorem Funded.bind (p : Funded D S) (tab : Tabled D) (b : Binder) : Funded D (S.bind b) := by
  obtain ⟨F,pay,budget⟩ := p
  refine ⟨_,pay.bind tab.table.2.ready b,?_⟩
  intro u h j y e
  cases j with
  | zero => cases e; exact h 0 ⟨b.mode,.univ 0⟩ rfl
  | succ j => exact budget (tail u) (fun j a e => h (j+1) a e) j y e

def visit {S : Scope} (tab : Tabled D) (ctx : Fused.Context target D S)
    (body result : Expr) : List Binder → Option Output
  | [] => compile tab ctx.known ctx.env body result
  | b::bs =>
    let ok := tab.table.2.ready
    match (OneContext.walk ok ctx.known b.ty).sorted ok ctx.known.formed with
    | .no _ => none
    | .yes ty _ l j =>
      let x := Binder.mk b.mode ty.out
      match asksR ok ctx.known.formed x ⟨l,j⟩, Via.existsR (ty.use false) with
      | .isTrue _,.isTrue _ =>
        visit tab ⟨ctx.known.bind ok x ⟨l,j⟩,WalkWith.Bindings.bind target ctx.env x⟩ body result bs
      | _,_ => none

def build (d : Surface.Kernel) (params : List Binder) (body result : Expr) : Option Output :=
  if w : d.module.items.all (·.body.isSome) then
    let tab := d.log.tabled
    let ctx := Fused.prepare (src := target) tab d.module.items d.module.built (List.all_eq_true.mp w)
    visit tab ctx (d.writeAt params.length body) (d.writeAt params.length result)
      (params.zipIdx.map fun (b,j) => ⟨b.mode,d.writeAt j b.ty⟩)
  else none

def Certified (D : Fams) (S : Scope) (body result : Expr) (q : Output) :=
  Types D.sig S.ctx (S.at_ body) (S.at_ result) ∧
  ∃ u tr, ∃ c : Code D.sig S.ctx (S.at_ body),
    Spends (flat D.sig) S.ctx (S.at_ body) u ∧
    Paid (flat D.sig) S.ctx (S.at_ body) tr u ∧ emit c = q

theorem certified {tab : Tabled D} {ctx : Fused.Context target D S} {t a q}
    (f : Funded D S) (hit : compile tab ctx.known ctx.env t a = some q) :
    Certified D S t a q := by
  unfold compile at hit
  split at hit
  · contradiction
  · rename_i o _
    cases hit
    obtain ⟨F,pay,budget⟩ := f
    have T := tab.table.2
    obtain ⟨u,sp,le⟩ := o.checked.admit.pays T.ready rfl ⟨_,o.checked.typed⟩ pay
      (Usage.upperBudget (budget_iff.mpr o.checked.budget))
      (Usage.upperBudget (budget_iff.mpr (budget _ o.checked.budget)))
    obtain ⟨tr,paid⟩ := erasePaid (by simp [flat,T.closed]) sp
    exact ⟨o.checked.typed,u,tr,o.term,sp,paid,rfl⟩
end ReadSub


namespace ReadSub
open UK2 UK3 OneContext Param Yuta.Memory
def under (S : Scope) : List Binder → Scope
  | [] => S
  | b::bs => under (S.bind ⟨b.mode,S.at_ b.ty⟩) bs
theorem visitOK {D S} {tab : Tabled D} {ctx : Fused.Context target D S} {t a q bs}
    (f : Funded D S) (hit : visit tab ctx t a bs = some q) :
    Certified D (under S bs) t a q := by
  induction bs generalizing S with
  | nil => exact certified (ctx := ctx) (tab := tab) f hit
  | cons b bs ih =>
    rw [visit] at hit
    dsimp only at hit
    split at hit
    · contradiction
    · rename_i ty _ _ _ _
      split at hit
      · rw [under,← ty.eq]
        exact ih (f.bind tab _) hit
      · contradiction

theorem buildOK {d bs t a q} (hit : build d bs t a = some q) :
    Certified d.fams (under (scope d.module.items)
      (bs.zipIdx.map fun (b,j) => ⟨b.mode,d.writeAt j b.ty⟩))
      (d.writeAt bs.length t) (d.writeAt bs.length a) q := by
  unfold build at hit
  split at hit
  · obtain ⟨F,bd⟩ := d.module.built.bounds d.log.tabled.table.2
    exact visitOK ⟨F,bd.toPays,bd.budget⟩ hit
  · contradiction
#print axioms buildOK
end ReadSub


namespace ReadSub
open UK2 Yuta.Memory Yuta.Memory.Model Arena
-- Each old read in a substituted environment must have a witness.
-- Direct edges preserve the pointer, indirect ones may add a field path.
def Image (a : History) (r : Rho) (z : History) (r' : Rho) (σ : Sub) :=
  ∀ (k : Nat) (y : Slot), r'[k]? = some (some y) →
    ∀ i, i < a.length → Flow.ReadsAt z [⟨linear,y.val⟩] i →
    ∃ (j : Nat) (x : Slot) (b : Bool), r[j]? = some (some x) ∧
      Flow.ReadsAt a [⟨linear,x.val⟩] i ∧ (k,b) ∈ σ j ∧ (b = false → y.val = x.val)

theorem substitute {a r z r' σ i xs} (im : Image a r z r' σ)
    (lt : i < a.length) (cov : Covers a r i xs) : Covers z r' i (subst σ xs) := by
  intro k y get seen
  obtain ⟨j,x,b,hit,path,mem,eq⟩ := im k y get i lt seen
  have edge : ∀ c, (j,c) ∈ xs → (k,c || b) ∈ subst σ xs := by
    intro c m
    exact List.mem_flatMap.mpr ⟨_,m,List.mem_map.mpr ⟨_,mem,rfl⟩⟩
  rcases cov j x hit path with m|⟨m,val⟩
  · exact .inl (edge true m)
  · cases b
    · exact .inr ⟨edge false m,(eq rfl).trans val⟩
    · exact .inl (edge false m)

-- The same beta step extends the logical substitution and memory scope.
theorem beta {sh t a z xs i h w r o v}
    (ev : Eval sh h (selectEnv (Tree.reads t) r) t w o v)
    (p : a <+: z) (ord : Ordered a) (fit : Fits ⟨z,i⟩ w) (lt : i < h.length)
    (low : Below (r.filterMap id) a.length)
    (cov : Covers a r i xs) (m : YutaUsage.Grant)
    {sig g dom σ x} (maps : Param.Maps sig σ g [])
    (typed : Param.Types sig [] x (UK3.run σ dom)) {body : Expr} {tr u book}
    (paid : Paid (Param.flat sig) (⟨m,dom⟩::g) body tr u)
    (use : YutaUsage.Fits m (u 0)) (arg : Bound sig book m x (some ⟨m,v⟩))
    (caps : Stock sig book g σ r (UK3.tail u) (fun j => tr.reads (j+1))) :
    Stock sig book (⟨m,dom⟩::g) (UK3.Compute.push σ x) (some ⟨m,v⟩::r) u tr.reads ∧
    Param.Maps sig (UK3.Compute.push σ x) (⟨m,dom⟩::g) [] ∧
    UK2.subst [x] (UK3.run (UK3.up σ) body) = UK3.run (UK3.Compute.push σ x) body ∧
    Covers z (some ⟨m,v⟩::r) i (pass (need t) xs) :=
  ⟨arg.push paid.tracks use caps,mapsPush maps typed,UK3.Compute.beta σ x body,passSound ev p ord fit lt low cov m⟩
#print axioms substitute
#print axioms beta
end ReadSub

