import Yuta.Kernel.OneContext.Copies

/-! The evidence for copying that a term must show. Counting does not look at it
and typing does not either, so it is kept apart from both: a term is accepted if
it has a type, shows its evidence and stays within its budget. Substitution and
reduction keep the evidence. -/
namespace OneContext
open UK2 UK3 Expr Param
open YutaUsage (Mode)
open UK3.Compute (settled)

/-- The declared families, and which of their parameters must be marked. -/
structure Fams where
  sig : Sig
  need : String → List Nat := fun _ => []

/-- A child is a value, never a type, so its mode is never the mark. -/
def Plain (d : Sig) := ∀ k f, d.find k = some f → ∀ r ∈ f.shape.rows, ∀ m ix, Field.child m ix ∈ r.fields → m ≠ .copied

def marks (g : Ctx) : Nat → Bool := fun i => match g[i]? with
  | some b => b.mode == .copied
  | none => false

theorem marksCons (b : Binder) (g : Ctx) : marks (b::g) = under b.mode (marks g) := by
  funext i; cases i <;> simp [marks,under]

/-- A binder that lets a value be used many times. -/
def Asks (d : Sig) (g : Ctx) (b : Binder) : Prop :=
  (b.mode == .pass .reuse || b.mode == .pass .ghostReuse) = true → Copyable d (marks g) b.ty

/-- A marked binder may only be given a type whose values can be copied. -/
def Gives (d : Sig) (g : Ctx) (m : Mode) (x : Expr) : Prop := m = .copied → Copyable d (marks g) x

inductive Given (d : Sig) (g : Ctx) : List Mode → List Expr → Prop where
  | nil : Given d g [] []
  | cons : Gives d g m x → Given d g ms xs → Given d g (m::ms) (x::xs)

def Filled (d : Sig) (g : Ctx) (need : List Nat) (xs : List Expr) : Prop :=
  ∀ i ∈ need, ∀ x, xs[i]? = some x → Copyable d (marks g) x

inductive Shown (D : Fams) : Ctx → Expr → Prop where
  | univ : Shown D g (.univ l)
  | var : Shown D g (.var i)
  | global : Shown D g (.global k)
  | pi : Asks D.sig g ⟨b,a⟩ → Shown D g a → Shown D (⟨b,a⟩::g) t → Shown D g (.pi k b a t)
  | lam : Asks D.sig g ⟨b,a⟩ → Shown D g a → Shown D (⟨b,a⟩::g) t → Shown D g (.lam k b a t)
  | sigma : Asks D.sig g ⟨b,a⟩ → Asks D.sig (⟨b,a⟩::g) ⟨c,t⟩ → Shown D g a → Shown D (⟨b,a⟩::g) t → Shown D g (.sigma b c a t)
  | app : Types D.sig g f ty → Join ty (.pi k b a e) → Shown D g f → Shown D g x → Gives D.sig g b x → Shown D g (.app f x)
  | pack : Join s (.sigma b c a e) → Shown D g s → Shown D g x → Shown D g y →
      Gives D.sig g b x → Gives D.sig g c y → Shown D g (.pack s x y)
  | split : Types D.sig g x (.sigma b c a e) → TypeOf D.sig g (.sigma b c a e) → Shown D g x → Shown D (.index (.sigma b c a e)::g) m →
      Shown D (⟨c,e⟩::⟨b,a⟩::g) t → Shown D g (.split x m t)
  | fam : (∀ x ∈ xs, Shown D g x) → Filled D.sig g (D.need k) xs → Shown D g (.fam k xs)
  | intro : D.sig.find k = some f → f.shape.rows[j]? = some row → (∀ x ∈ xs, Shown D g x) → Filled D.sig g (D.need k) xs →
      Given D.sig g ((row.fields.map (Field.binding k)).map Binder.mode) xs → Shown D g (.intro k j xs)
  | elim : Shown D g m → (∀ x ∈ bs, Shown D g x) → Shown D g x → Shown D g (.elim k p m bs x)

section
variable {D : Fams} {g h : Ctx}

/-! ## Moving evidence -/

theorem snAt (ok : Ready D.sig) (w : Formed D.sig h) {t s} (j : Has D.sig g t) (m : Maps D.sig s g h) : SN (run s t) := by
  obtain ⟨_,j⟩ := j
  exact rawSN ok w (substitution ok.tidy j m)

/-- What carries evidence from one context to another. -/
structure Moved (D : Fams) (s : Sub) (g h : Ctx) : Prop where
  typed : Maps D.sig s g h
  formed : Formed D.sig h
  images : Images D.sig s (marks g) (marks h)
  shown : ∀ i, i < g.length → Shown D h (s i)

theorem Asks.sub {s} (ok : Ready D.sig) (w : Moved D s g h) {b : Binder} (j : Has D.sig g b.ty) (a : Asks D.sig g b) :
    Asks D.sig h (onBinder s b) := fun on => (a on).sub w.images (snAt ok w.formed j w.typed)

theorem Gives.sub {s} (ok : Ready D.sig) (w : Moved D s g h) {m x} (j : Has D.sig g x) (a : Gives D.sig g m x) :
    Gives D.sig h m (run s x) := fun on => (a on).sub w.images (snAt ok w.formed j w.typed)

theorem Given.sub {s} (ok : Ready D.sig) (w : Moved D s g h) {ms xs} (a : Given D.sig g ms xs) (j : ∀ x ∈ xs, Has D.sig g x) :
    Given D.sig h ms (xs.map (run s)) := by
  induction a with
  | nil => exact .nil
  | cons x _ ih => exact .cons (x.sub ok w (j _ (List.mem_cons_self ..))) (ih fun y m => j y (List.mem_cons_of_mem _ m))

theorem Filled.sub {s} (ok : Ready D.sig) (w : Moved D s g h) {ns xs} (a : Filled D.sig g ns xs) (j : ∀ x ∈ xs, Has D.sig g x) :
    Filled D.sig h ns (xs.map (run s)) := by
  intro i mem x e
  rw [List.getElem?_map,Option.map_eq_some_iff] at e
  obtain ⟨y,e,rfl⟩ := e
  exact (a i mem y e).sub w.images (snAt ok w.formed (j y (List.mem_of_getElem? e)) w.typed)

theorem armsAll {n Ps k ps m} {rs : List Row} {p : Routes} {bs : List Expr} (lp : p.length = rs.length) (lb : bs.length = rs.length)
    (r : Arms D.sig g n Ps k ps m (rs.zipIdx.zip (p.zip bs))) : ∀ x ∈ bs, Has D.sig g x := by
  intro x mem
  obtain ⟨i,lt,rfl⟩ := List.getElem_of_mem mem
  exact armsHave r _ (List.mem_of_getElem? (zipAt (i := i) (List.getElem?_eq_getElem (by simp; omega))
      (zipAt (List.getElem?_eq_getElem (by omega)) (List.getElem?_eq_getElem lt))))

theorem moveShown (ok : Ready D.sig) (P : Sub → Ctx → Ctx → Prop) (unpack : ∀ {s g h}, P s g h → Moved D s g h)
    (next : ∀ {s g h}, P s g h → ∀ b : Binder, TypeOf D.sig h (run s b.ty) → P (up s) (b::g) (onBinder s b::h))
    {t} (a : Shown D g t) : ∀ {s h}, Has D.sig g t → P s g h → Shown D h (run s t) := by
  have sub : ∀ {s g h} (_ : P s g h) {a}, TypeOf D.sig g a → TypeOf D.sig h (run s a) := by
    intro s g h p a u
    obtain ⟨l,u⟩ := u
    exact ⟨l,by simpa using substitution ok.tidy u (unpack p).typed⟩
  induction a with
  | univ => intro s h _ _; rw [runUniv]; exact .univ
  | var =>
    intro s h j p
    obtain ⟨_,j⟩ := j
    obtain ⟨_,e⟩ := needs j
    rw [runVar]; exact (unpack p).shown _ (List.getElem?_eq_some_iff.mp e).choose
  | global => intro s h _ _; rw [runGlobal]; exact .global
  | pi q _ _ x y =>
    intro s h ⟨_,j⟩ p
    obtain ⟨u,v⟩ := needs j
    rw [runPi]
    exact .pi (q.sub ok (unpack p) ⟨_,u.choose_spec⟩) (x ⟨_,u.choose_spec⟩ p) (y ⟨_,v.choose_spec⟩ (next p _ (sub p u)))
  | lam q _ _ x y =>
    intro s h ⟨_,j⟩ p
    obtain ⟨u,v⟩ := needs j
    rw [runLam]
    exact .lam (q.sub ok (unpack p) ⟨_,u.choose_spec⟩) (x ⟨_,u.choose_spec⟩ p) (y v (next p _ (sub p u)))
  | @sigma g b a c t q r _ _ x y =>
    intro s h ⟨_,j⟩ p
    obtain ⟨u,v⟩ := needs j
    rw [runSigma]
    have p' := next p ⟨b,a⟩ (sub p u)
    exact .sigma (q.sub ok (unpack p) ⟨_,u.choose_spec⟩) (r.sub ok (unpack p') ⟨_,v.choose_spec⟩) (x ⟨_,u.choose_spec⟩ p)
      (y ⟨_,v.choose_spec⟩ p')
  | app f v _ _ q x y =>
    intro s h ⟨_,j⟩ p
    obtain ⟨_,_,_,_,u,z⟩ := needs j
    have v := v.runBoth s
    rw [runPi] at v
    rw [runApp]
    exact .app (substitution ok.tidy f (unpack p).typed) v (x ⟨_,u⟩ p) (y ⟨_,z⟩ p) (q.sub ok (unpack p) ⟨_,z⟩)
  | pack v _ _ _ q r a b c =>
    intro s h j p
    obtain ⟨⟨_,i⟩,_,_,_,_,_,x,y⟩ := packNeeds j
    have v := v.runBoth s
    rw [runSigma] at v
    rw [runPack]
    exact .pack v (a ⟨_,i⟩ p) (b ⟨_,x⟩ p) (c ⟨_,y⟩ p) (q.sub ok (unpack p) ⟨_,x⟩) (r.sub ok (unpack p) ⟨_,y⟩)
  | @split g x b c A B m t f ty _ _ _ x y z =>
    intro s h j p
    obtain ⟨m,z'⟩ := splitNeeds ok f j
    obtain ⟨⟨_,l⟩,⟨_,r⟩⟩ := needs ty.choose_spec
    have f' := substitution ok.tidy f (unpack p).typed
    have ty' := sub p ty
    rw [runSigma] at f' ty'
    rw [runSplit]
    have p1 := next p ⟨b,A⟩ (sub p ⟨_,l⟩)
    have m' := y ⟨_,m.choose_spec⟩ (next p (.index _) (sub p ty))
    rw [onBinder,Binder.index,runSigma] at m'
    exact .split f' ty' (x ⟨_,f⟩ p) m' (z ⟨_,z'⟩ (next p1 ⟨c,B⟩ (sub p1 ⟨_,r⟩)))
  | fam _ q ih =>
    intro s h j p
    obtain ⟨_,_,i⟩ := declNeeds j
    have all := instHas i
    rw [runFam]
    refine .fam (fun x m => ?_) (q.sub ok (unpack p) all)
    obtain ⟨y,my,rfl⟩ := List.mem_map.mp m
    exact ih y my (all y my) p
  | intro f r _ q w ih =>
    intro s h j p
    obtain ⟨_,_,_,_,i⟩ := declNeeds j
    have all := instHas i
    rw [runIntro]
    refine .intro f r (fun x m => ?_) (q.sub ok (unpack p) all) (w.sub ok (unpack p) all)
    obtain ⟨y,my,rfl⟩ := List.mem_map.mp m
    exact ih y my (all y my) p
  | elim _ _ _ a b c =>
    intro s h j p
    obtain ⟨_,_,_,_,lp,lb,x,_,_,m,r⟩ := declNeeds j
    rw [runElim]
    refine .elim (a ⟨_,m⟩ p) (fun x m => ?_) (c ⟨_,x⟩ p)
    obtain ⟨y,my,rfl⟩ := List.mem_map.mp m
    exact b y my (armsAll lp lb r y my) p

/-! ## Weakening, substitution and change of context -/

theorem Moved.map {s s' g h} (e : s = s') (m : Moved D s g h) : Moved D s' g h := e ▸ m

/-- Renamings: a marked variable stands for a marked variable. -/
structure Renamed (D : Fams) (s : Sub) (g h : Ctx) : Prop where
  typed : Maps D.sig s g h
  formed : Formed D.sig h
  to : Renaming s
  fixes : Fixes s (marks g) (marks h)

theorem Renamed.moved {s} (r : Renamed D s g h) : Moved D s g h := by
  refine ⟨r.typed,r.formed,fun i m => ?_,fun i _ => ?_⟩
  · obtain ⟨j,e,k⟩ := r.fixes i m
    rw [e]; exact ⟨_,.refl,by simp only [settled],by rw [copies]; exact k⟩
  · obtain ⟨j,e⟩ := r.to i
    rw [e]; exact .var

theorem Renamed.next {s} (ok : Ready D.sig) (r : Renamed D s g h) (b : Binder) (ty : TypeOf D.sig h (run s b.ty)) :
    Renamed D (up s) (b::g) (onBinder s b::h) := by
  obtain ⟨_,ty⟩ := ty
  refine ⟨mapsNext ok.tidy r.typed b,.cons r.formed ty,r.to.up,?_⟩
  rw [marksCons,marksCons]; exact r.fixes.up _

theorem Shown.rename {s t} (ok : Ready D.sig) (a : Shown D g t) (j : Has D.sig g t) (r : Renamed D s g h) : Shown D h (run s t) :=
  moveShown ok (Renamed D) (fun r => r.moved) (fun r b u => r.next ok b u) a j r

theorem shifted (w : Formed D.sig g) (b : Binder) (ty : TypeOf D.sig g b.ty) : Renamed D (fun i => .var (i+1)) g (b::g) := by
  obtain ⟨_,ty⟩ := ty
  refine ⟨fun i c e => ?_,.cons w ty,shiftRenaming 1,fun i m => ⟨i+1,rfl,?_⟩⟩
  · rw [runShift,lift_add]; exact .var (i := i+1) (by simpa using e)
  · rw [marksCons]; exact m

theorem Shown.weaken {t} (ok : Ready D.sig) (w : Formed D.sig g) (a : Shown D g t) (j : Has D.sig g t) (b : Binder) (ty : TypeOf D.sig g b.ty) :
    Shown D (b::g) (lift 1 t) := by
  have := a.rename ok j (shifted w b ty)
  rwa [runShift] at this

theorem Moved.next {s} (ok : Ready D.sig) (m : Moved D s g h) (b : Binder) (ty : TypeOf D.sig h (run s b.ty)) (typed : ∀ i, i < g.length → Has D.sig h (s i)) :
    Moved D (up s) (b::g) (onBinder s b::h) := by
  refine ⟨mapsNext ok.tidy m.typed b,.cons m.formed ty.choose_spec,?_,fun i l => ?_⟩
  · rw [marksCons,marksCons]; exact m.images.up _
  · cases i with
    | zero => exact .var
    | succ i => exact (m.shown i (by simpa using l)).weaken ok m.formed (typed i (by simpa using l)) _ ty

theorem mapsHas {s} (m : Maps D.sig s g h) : ∀ i, i < g.length → Has D.sig h (s i) :=
  fun i l => ⟨_,m i _ (List.getElem?_eq_getElem l)⟩

/-- Substitution keeps the evidence. -/
theorem Shown.sub {s t} (ok : Ready D.sig) (a : Shown D g t) (j : Has D.sig g t) (m : Moved D s g h) : Shown D h (run s t) :=
  moveShown ok (Moved D) (fun m => m) (fun m b u => m.next ok b u (mapsHas m.typed)) a j m

theorem Renamed.same (w : Formed D.sig h)
    (same : ∀ (i : Nat) (b : Binder), g[i]? = some b → ∃ b' : Binder, h[i]? = some b' ∧ b'.mode = b.mode ∧ Join (lift (i+1) b'.ty) (lift (i+1) b.ty)) :
    Renamed D Expr.var g h := by
  refine ⟨fun i b e => ?_,w,fun i => ⟨i,rfl⟩,fun i m => ⟨i,rfl,?_⟩⟩
  · obtain ⟨b',e',_,q⟩ := same i b e
    rw [idRun,id_eq]; exact .conv (.var e') q
  · unfold marks at m ⊢
    cases e : g[i]? with
    | none => rw [e] at m; cases m
    | some b => obtain ⟨b',e',q,_⟩ := same i b e; rw [e] at m; rw [e']; simpa [q] using m

/-- The types of a context may be replaced by equal ones. -/
theorem Shown.change {t} (ok : Ready D.sig) (a : Shown D g t) (j : Has D.sig g t) (w : Formed D.sig h)
    (same : ∀ (i : Nat) (b : Binder), g[i]? = some b → ∃ b' : Binder, h[i]? = some b' ∧ b'.mode = b.mode ∧ Join (lift (i+1) b'.ty) (lift (i+1) b.ty)) :
    Shown D h t := by
  have := a.rename ok j (Renamed.same w same)
  rwa [idRun,id_eq] at this

/-! ## Reduction -/

theorem Given.append {ms ns xs ys} (a : Given D.sig g ms xs) (b : Given D.sig g ns ys) : Given D.sig g (ms++ns) (xs++ys) := by
  induction a with
  | nil => exact b
  | cons x _ ih => exact .cons x ih

theorem Given.drop {ms xs} (a : Given D.sig g ms xs) : ∀ n, Given D.sig g (ms.drop n) (xs.drop n) := by
  induction a with
  | nil => intro n; simp; exact .nil
  | cons x r ih => intro n; cases n with
    | zero => exact .cons x r
    | succ n => simpa using ih n

theorem Given.free {ms xs} (a : ∀ m ∈ ms, m ≠ .copied) (len : xs.length = ms.length) : Given D.sig g ms xs := by
  induction ms generalizing xs with
  | nil => cases xs <;> first | exact .nil | simp at len
  | cons m ms ih =>
    cases xs with
    | nil => simp at len
    | cons x xs =>
      exact .cons (fun e => absurd e (a m (List.mem_cons_self ..))) (ih (fun m h => a m (List.mem_cons_of_mem _ h)) (by simpa using len))

theorem Gives.step {m x y} (a : Gives D.sig g m x) (p : Par x y) : Gives D.sig g m y := fun e => (a e).step (.cons p .refl)

theorem Given.step {ms xs ys} (a : Given D.sig g ms xs) (p : Pars xs ys) : Given D.sig g ms ys := by
  induction a generalizing ys with
  | nil => cases p; exact .nil
  | cons x _ ih => cases p with | cons q r => exact .cons (x.step q) (ih r)

theorem Filled.step {ns xs ys} (a : Filled D.sig g ns xs) (p : Pars xs ys) : Filled D.sig g ns ys := by
  intro i m y e
  have l : i < xs.length := by rw [p.size]; exact (List.getElem?_eq_some_iff.mp e).choose
  obtain ⟨z,e',q⟩ := p.get (List.getElem?_eq_getElem l)
  rw [e] at e'; cases e'
  exact (a i m _ (List.getElem?_eq_getElem l)).step (.cons q .refl)

/-- Substituting one term for the newest variable. -/
theorem plugMoved (w : Formed D.sig g) {b : Binder} {x} (ty : Types D.sig g x b.ty) (gives : Gives D.sig g b.mode x) (sh : Shown D g x) :
    Moved D (plug [x]) (b::g) g := by
  refine ⟨?_,w,?_,?_⟩
  · intro i z e
    cases i with
    | zero => simp at e; subst z; erw [skipLift [x] 0,lift_zero]; exact ty
    | succ i => erw [skipLift [x] (i+1)]; exact .var (i := i) e
  · intro i m
    rw [marksCons] at m
    cases i with
    | zero => exact gives (eq_of_beq m)
    | succ i => exact ⟨_,.refl,by simp [plug,settled],by simpa [plug,copies,under] using m⟩
  · intro i _
    cases i with
    | zero => exact sh
    | succ i => exact .var

theorem Shown.plug {b : Binder} {x t} (ok : Ready D.sig) (w : Formed D.sig g) (a : Shown D (b::g) t) (j : Has D.sig (b::g) t)
    (ty : Types D.sig g x b.ty) (gives : Gives D.sig g b.mode x) (sh : Shown D g x) : Shown D g (UK2.subst [x] t) := by
  rw [← runPlug]; exact a.sub ok j (plugMoved w ty gives sh)

theorem shownGiven {k} : ∀ {Ps ps : List Expr} {seen past ys f a}, Types D.sig g f (given k seen Ps ps a) →
    Insts D.sig g past (Ps.map Binder.index) ys → Meet seen past → Meet ps ys → Shown D g f → (∀ y ∈ ys, Shown D g y) →
    Shown D g (apps f ys)
  | [],_,_,_,_,_,_,_,i,_,_,s,_ => by cases i; exact s
  | P::Ps,_,_,_,_,_,_,h,.cons (x := y) x r,m,.cons z zs,s,all => by
    rw [given] at h
    have call : Shown D g (.app _ y) := .app h (.refl _) s (all _ (List.mem_cons_self ..)) (fun e => by cases e)
    have one := Types.app h (.refl _) (.cons (by simpa using x.cast (m.inst P).symm) .nil)
    rw [dropOne] at one
    show Shown D g (apps (.app _ y) _)
    exact shownGiven one r (.cons z m) zs call fun y h => all y (List.mem_cons_of_mem _ h)

theorem shownList {seen bs xs f} (args : Insts D.sig g seen bs xs) (gives : Given D.sig g (bs.map Binder.mode) xs)
    (a : Expr) (fn : Types D.sig g f (UK2.subst seen (arrows bs a))) (s : Shown D g f) (all : ∀ y ∈ xs, Shown D g y) :
    Shown D g (apps f xs) := by
  induction bs generalizing seen xs f with
  | nil => cases args; exact s
  | cons b ms ih =>
    cases args with
    | @cons _ x _ _ _ _ head tail =>
      cases gives with
      | cons one rest =>
        rw [← runPlug,show arrows (b::ms) a = .pi .once b.mode b.ty (arrows ms a) from rfl,runPi,runPlug] at fn
        have next := Types.app fn (.refl _) (x := x) (.cons (by simpa using head) .nil)
        rw [openOne] at next
        show Shown D g (apps (.app f x) _)
        exact ih tail rest next (.app fn (.refl _) s (all _ (List.mem_cons_self ..)) one) fun y h => all y (List.mem_cons_of_mem _ h)

theorem growGiven {key : String} {p : Routes} {m : Expr} {bs : List Expr} {fs : List Field} {bits xs s out vs}
    (plain : ∀ m ix, Field.child m ix ∈ fs → m ≠ .copied)
    (scope : UK2.grow key m s fs bits = .ok out)
    (src : Given D.sig g ((fs.map (Field.binding key)).map Binder.mode) xs)
    (pre : Given D.sig g (s.ctx.reverse.map Binder.mode) vs) :
    Given D.sig g (out.ctx.reverse.map Binder.mode) (vs ++ inputs key p m bs xs bits) := by
  induction fs generalizing s bits xs vs with
  | nil =>
    cases src
    cases bits with
    | cons => simp [UK2.grow,throw] at scope
    | nil => rw [UK2.grow] at scope; cases scope; simpa [inputs] using pre
  | cons field fs ih =>
    have plain' := fun m ix h => plain m ix (List.mem_cons_of_mem _ h)
    cases src with
    | @cons _ x _ rest px tail =>
      cases bits with
      | nil => simp [UK2.grow,throw] at scope
      | cons r rs =>
        cases r with
        | false =>
          rw [UK2.grow] at scope
          have next := ih plain' (vs := vs ++ [x]) scope tail (by simpa [Branch.push,Branch.arg] using pre.append (.cons px .nil))
          simpa [inputs] using next
        | true =>
          cases field with
          | stored => rw [UK2.grow] at scope; contradiction
          | child mode ix =>
            rw [UK2.grow] at scope
            have ne := plain mode ix (List.mem_cons_self ..)
            have kept : keep mode ≠ .copied := by unfold keep; split <;> first | exact ne | simp
            have two : Given D.sig g [keep mode,mode] [x,.elim key p m bs x] :=
              .cons (fun e => absurd e kept) (.cons (fun e => absurd e ne) .nil)
            have next := ih plain' (vs := vs ++ [x,.elim key p m bs x]) scope tail
              (by simpa [Branch.push,Branch.arg,Binder.descend,Binder.index] using pre.append two)
            simpa [inputs] using next

theorem inputsShown {key : String} {p : Routes} {m : Expr} {bs : List Expr} (sm : Shown D g m) (sb : ∀ b ∈ bs, Shown D g b) :
    ∀ {xs : List Expr} {bits}, (∀ x ∈ xs, Shown D g x) → ∀ y ∈ inputs key p m bs xs bits, Shown D g y := by
  intro xs bits all y mem
  simp only [inputs,List.mem_flatMap,Prod.exists] at mem
  obtain ⟨x,r,zip,mem⟩ := mem
  have sx := all x (List.of_mem_zip zip).1
  split at mem
  · rcases List.mem_cons.mp mem with rfl|mem
    · exact sx
    · rw [List.mem_singleton.mp mem]; exact .elim sm sb sx
  · rw [List.mem_singleton.mp mem]; exact sx

theorem shownBranch (ok : Ready D.sig) (plain : Plain D.sig) {key p m bs f ps j xs ty ix fn bits} (E : Elimination D.sig g key p m bs f ps)
    (subj : Types D.sig g (.intro key j xs) ty) (view : Join ty (.fam key ix)) (same : ix.take f.params = ps)
    (sx : Shown D g (.intro key j xs)) (sm : Shown D g m) (sb : ∀ b ∈ bs, Shown D g b)
    (arm : bs[j]? = some fn) (route : p[j]? = some bits) : Shown D g (apps fn (inputs key p m bs xs bits)) := by
  obtain ⟨row,s,tag,scope,body,le,size,_,near,front,reach⟩ := armParts ok.tidy E subj view same arm route
  obtain ⟨b1,_,grow⟩ := scopeOK scope
  cases sx with
  | intro found tag' all _ gives =>
    rw [E.found] at found; cases found
    rw [tag] at tag'; cases tag'
    have use := growGiven (p := p) (bs := bs) (vs := []) (fun m ix h => plain _ _ E.found _ (List.mem_of_getElem? tag) m ix (List.mem_of_mem_drop h)) grow
      (by simpa [List.map_drop] using gives.drop f.params) .nil
    have typed := reach.typed
    rw [List.reverse_reverse] at typed
    have fn' := applyGiven body front .nil near.symm
    have s' := shownGiven body front .nil near.symm (sb _ (List.mem_of_getElem? arm)) fun y h => all y (List.mem_of_mem_take h)
    rw [← inputsSkip key p m fn bs le b1]
    refine shownList typed (by simpa using use) (s.goal key j row m) ?_ s' (inputsShown sm sb fun x h => all x (List.mem_of_mem_drop h))
    rw [runEmpty,id_eq]
    simpa [arrows,Branch.expected,List.foldr_reverse] using fn'

/-- The type of the newest variables may be replaced by an equal one. -/
theorem Shown.domain {m A B t} (ok : Ready D.sig) (a : Shown D (⟨m,A⟩::g) t) (j : Has D.sig (⟨m,A⟩::g) t) (w : Formed D.sig (⟨m,B⟩::g))
    (e : Join A B) : Shown D (⟨m,B⟩::g) t := by
  refine a.change ok j w fun i b h => ?_
  match i with
  | 0 => cases h; exact ⟨_,rfl,rfl,e.symm.map (lift 1) (fun h => h.shifted 1)⟩
  | i+1 => exact ⟨b,h,rfl,.refl _⟩

theorem Shown.pair {m n A B C E t} (ok : Ready D.sig) (a : Shown D (⟨n,C⟩::⟨m,A⟩::g) t) (j : Has D.sig (⟨n,C⟩::⟨m,A⟩::g) t)
    (w : Formed D.sig (⟨n,E⟩::⟨m,B⟩::g)) (e : Join A B) (e' : Join C E) : Shown D (⟨n,E⟩::⟨m,B⟩::g) t := by
  refine a.change ok j w fun i b h => ?_
  match i with
  | 0 => cases h; exact ⟨_,rfl,rfl,e'.symm.map (lift 1) (fun h => h.shifted 1)⟩
  | 1 => cases h; exact ⟨_,rfl,rfl,e.symm.map (lift 2) (fun h => h.shifted 2)⟩
  | i+2 => exact ⟨b,h,rfl,.refl _⟩

theorem formedOn (w : Formed D.sig g) {b : Binder} (ty : TypeOf D.sig g b.ty) : Formed D.sig (b::g) := .cons w ty.choose_spec

theorem parsAll {xs ys : List Expr} {Q : Expr → Prop} (p : Pars xs ys) (h : ∀ x ∈ xs, ∀ y, Par x y → Q y) : ∀ y ∈ ys, Q y := by
  intro y mem
  obtain ⟨i,l,rfl⟩ := List.getElem_of_mem mem
  have l' : i < xs.length := by rw [p.size]; exact l
  obtain ⟨z,e,q⟩ := p.get (List.getElem?_eq_getElem l')
  rw [List.getElem?_eq_getElem l] at e; cases e
  exact h _ (List.getElem_mem l') _ q

/-- One parallel step keeps the evidence. -/
theorem parallelShown (ok : Ready D.sig) (plain : Plain D.sig) {t} (a : Shown D g t) :
    ∀ {t'}, Formed D.sig g → Has D.sig g t → Par t t' → Shown D g t' := by
  have sig := ok.tidy
  induction a with
  | univ => intro _ _ _ p; cases p; exact .univ
  | var => intro _ _ _ p; cases p; exact .var
  | global => intro _ _ _ p; cases p; exact .global
  | pi q _ _ x y =>
    intro _ w ⟨_,j⟩ p
    obtain ⟨⟨_,u⟩,⟨_,v⟩⟩ := needs j
    cases p with
    | pi a b =>
      exact .pi (fun on => (q on).step (.cons a .refl)) (x w ⟨_,u⟩ a)
        ((y (.cons w u) ⟨_,v⟩ b).domain ok ⟨_,parallelType sig v b⟩ (.cons w (parallelType sig u a)) a.join)
  | lam q _ _ x y =>
    intro _ w ⟨_,j⟩ p
    obtain ⟨⟨_,u⟩,⟨_,v⟩⟩ := needs j
    cases p with
    | lam a b =>
      exact .lam (fun on => (q on).step (.cons a .refl)) (x w ⟨_,u⟩ a)
        ((y (.cons w u) ⟨_,v⟩ b).domain ok ⟨_,parallelType sig v b⟩ (.cons w (parallelType sig u a)) a.join)
  | sigma q r _ _ x y =>
    intro _ w ⟨_,j⟩ p
    obtain ⟨⟨_,u⟩,⟨_,v⟩⟩ := needs j
    cases p with
    | sigma a b =>
      refine .sigma (fun on => (q on).step (.cons a .refl)) (fun on => ?_) (x w ⟨_,u⟩ a)
        ((y (.cons w u) ⟨_,v⟩ b).domain ok ⟨_,parallelType sig v b⟩ (.cons w (parallelType sig u a)) a.join)
      have := (r on).step (.cons b .refl)
      rw [marksCons] at this ⊢; exact this
  | app f v _ _ q x y =>
    intro _ w ⟨_,j⟩ p
    obtain ⟨_,_,_,_,u,z⟩ := needs j
    cases p with
    | app a b => exact .app (parallelType sig f a) v (x w ⟨_,f⟩ a) (y w ⟨_,z⟩ b) (q.step b)
    | beta b c =>
      have s := x w ⟨_,f⟩ (.lam (.same _) b)
      have ty := parallelType sig f (.lam (.same _) b)
      obtain ⟨_,body,e⟩ := ty.form
      obtain ⟨_,rfl,e1,_⟩ := (e.trans v).pi
      obtain ⟨_,_,e2,_⟩ := (e.trans (Param.typeUnique f u)).pi
      cases s with
      | lam _ _ s => exact s.plug ok w ⟨_,body⟩ ((parallelType sig z c).cast e2.symm) (q.step c) (y w ⟨_,z⟩ c)
  | pack v _ _ _ q r a b c =>
    intro _ w j p
    obtain ⟨⟨_,i⟩,_,_,_,_,_,x,y⟩ := packNeeds j
    cases p with
    | pack s l m => exact .pack (s.join.symm.trans v) (a w ⟨_,i⟩ s) (b w ⟨_,x⟩ l) (c w ⟨_,y⟩ m) (q.step l) (r.step m)
  | @split g x b c A B m t f ty _ _ _ x y z =>
    intro _ w j p
    obtain ⟨m,z'⟩ := splitNeeds ok f j
    obtain ⟨⟨_,l⟩,⟨_,r⟩⟩ := needs ty.choose_spec
    have w2 : Formed D.sig (⟨c,B⟩::⟨b,A⟩::g) := .cons (.cons w l) r
    cases p with
    | split a b c =>
      exact .split (parallelType sig f a) ty (x w ⟨_,f⟩ a) (y (formedOn w ty) ⟨_,m.choose_spec⟩ b) (z w2 ⟨_,z'⟩ c)
    | pair p q r' =>
      have s := x w ⟨_,f⟩ (.pack (.same _) q r')
      have pk := parallelType sig f (.pack (.same _) q r')
      have body := z w2 ⟨_,z'⟩ p
      have typed := parallelType sig z' p
      obtain ⟨_,_,_,_,j',args,e⟩ := pk.form
      obtain ⟨rfl,rfl,e1,e2⟩ := (e.symm.trans j').sigma
      cases s with
      | pack v _ sx sy gx gy =>
        obtain ⟨rfl,rfl,_,_⟩ := (e.symm.trans v).sigma
        cases args with
        | cons tx rest =>
          cases rest with
          | cons tyy _ =>
            rw [runEmpty,id_eq] at tx
            have tx := tx.cast e1.symm
            have ty2 := tyy.cast (e2.symm.plugBoth _)
            have m1 := plugMoved (b := ⟨b,A⟩) w tx gx sx
            have ts : TypeOf D.sig _ _ := ⟨_,by simpa using substitution sig r m1.typed⟩
            have m2 := m1.next ok ⟨c,B⟩ ts (mapsHas m1.typed)
            have s1 := body.sub ok ⟨_,typed⟩ m2
            have t1 := substitution sig typed m2.typed
            rw [onBinder,runPlug] at s1 t1
            have s2 := s1.plug ok w ⟨_,t1⟩ ty2 gy sy
            rwa [openOne] at s2
  | fam _ q ih =>
    intro _ w j p
    obtain ⟨_,_,i⟩ := declNeeds j
    cases p with
    | fam p => exact .fam (parsAll p fun x m y r => ih x m w (instHas i x m) r) (q.step p)
  | intro f r _ q v ih =>
    intro _ w j p
    obtain ⟨_,_,_,_,i⟩ := declNeeds j
    cases p with
    | intro p => exact .intro f r (parsAll p fun x m y r => ih x m w (instHas i x m) r) (q.step p) (v.step p)
  | elim _ _ _ a b c =>
    intro _ w j p
    obtain ⟨T,typed⟩ := j
    obtain ⟨_,_,_,_,lp,lb,x,_,_,m,r⟩ := declNeeds ⟨_,typed⟩
    have arms := armsAll lp lb r
    cases p with
    | elim p q s => exact .elim (a w ⟨_,m⟩ p) (parsAll q fun x m y r => b x m w (arms x m) r) (c w ⟨_,x⟩ s)
    | iota p q s arm path _ =>
      obtain ⟨_,_,_,E,t,v⟩ := (parallelType sig typed (.elim p q (.intro s))).elimination
      exact shownBranch ok plain E t v rfl (c w ⟨_,x⟩ (.intro s)) (a w ⟨_,m⟩ p) (parsAll q fun x m y r => b x m w (arms x m) r) arm path

/-- Computing keeps the evidence. -/
theorem multiShown {t u} (ok : Ready D.sig) (plain : Plain D.sig) (w : Formed D.sig g) (a : Shown D g t) (j : Has D.sig g t) (p : Star t u) :
    Shown D g u := by
  induction p with
  | refl => exact a
  | cons l _ ih => exact ih (parallelShown ok plain a w j l) ⟨_,parallelType ok.tidy j.choose_spec l⟩

#print axioms multiShown
end
end OneContext
