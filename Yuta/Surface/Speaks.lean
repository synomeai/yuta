import Yuta.Surface.Keeps
import Yuta.Surface.Values

/-! **What is read is what the source says.** Where the reading of a source
term ends without a function that waits, every value that the source gives is
what the term that was read says. -/
namespace Surface.Reread
open UK2 UK2.Expr UK3
open _root_.Param (Sig Declared Decl)
open OneContext.Many (erase)
open OneContext.Moves (Even El Ty Vals Shut Ev Tells)
open Meaning (evalAt applyAt)

variable {s : Sig} {M : Marks} {all : List Module} {home : String} {L : String → Prop} {θ θ' : SigMap} {v : View} {c d : Case}

/-- One value for the unknown constants. -/
abbrev One (θ : SigMap) (η : SigMap) : Prop := η = θ

/-! ### Names and their values -/

inductive Env (s : Sig) (M : Marks) (all : List Module) (K : Nat) (θ : SigMap) : List (String × Meaning.Val) → List (String × Expr × Expr) → Prop
  | nil : Env s M all K θ [] []
  | cons : At s M all K w (θ.act t) (θ.act a) → Env s M all K θ ρ vars → Env s M all K θ ((x,w)::ρ) ((x,t,a)::vars)
theorem Env.down {J K ρ vars} (le : J ≤ K) (h : Env s M all K θ ρ vars) : Env s M all J θ ρ vars := by
  induction h with | nil => exact .nil | cons a _ ih => exact .cons (a.down le) ih
theorem Env.append {K ρ ρ' vars vars'} (h : Env s M all K θ ρ vars) (k : Env s M all K θ ρ' vars') : Env s M all K θ (ρ++ρ') (vars++vars') := by
  induction h with | nil => exact k | cons a _ ih => exact .cons a ih
theorem Env.on {K ρ vars} (e : Ext L θ θ') (h : Env s M all K θ ρ vars) : (∀ x ∈ vars, In L 0 x.2.1 ∧ In L 0 x.2.2) → Env s M all K θ' ρ vars := by
  induction h with
  | nil => exact fun _ => .nil
  | cons a _ ih => exact fun k => .cons (by rw [e.act (k _ (.head _)).1,e.act (k _ (.head _)).2]; exact a) (ih fun x i => k x (.tail _ i))
theorem Env.found {K ρ vars x} (h : Env s M all K θ ρ vars) : (ρ.lookup x = none ∧ vars.lookup x = none) ∨
    ∃ w t a, ρ.lookup x = some w ∧ vars.lookup x = some (t,a) ∧ At s M all K w (θ.act t) (θ.act a) := by
  induction h with
  | nil => exact .inl ⟨rfl,rfl⟩
  | @cons _ _ _ _ _ y a _ ih =>
    rw [List.lookup_cons,List.lookup_cons]
    cases x == y with
    | true => exact .inr ⟨_,_,_,rfl,rfl,a⟩
    | false => exact ih

/-- The functions of the kernel that a name can mean. -/
def Names (v : View) (x : String) (f : FnInfo) : Prop := ∃ m d key e, ownerOf v x = some (m,d) ∧ (key,e) ∈ v.w.fns ∧ e.state = .done f ∧
  if d.tparams.isEmpty then key = baseOf v x m d else key.startsWith (baseOf v x m d ++ "[") = true
/-- What is known of the functions: for less than `K`, each is what the source says. -/
def Knows (s : Sig) (M : Marks) (all : List Module) (home : String) (K : Nat) (θ : SigMap) (v : View) : Prop :=
  ∀ x f, Names v x f → (x == "refl") = false ∧ ∀ p ts N J w, J+cost N ≤ K → evalAt all N home [] (.name p x ts) = some w → At s M all J w (θ.act (.global f.key)) (θ.act f.ty)

/-- The marks tell apart what the types of the source tell apart. -/
structure Marked (M : Marks) (θ : SigMap) (v : View) (fs : Fams) : Prop where
  names : ∀ i ∈ v.w.insts, ∀ x j, (x,j) ∈ i.ctors → M.ctor (θ.fam i.family).name j x
  same : ∀ i ∈ v.w.insts, ∀ x y j, (x,j) ∈ i.ctors → M.ctor (θ.fam i.family).name j y → y = x
  once : ∀ i ∈ v.w.insts, ∀ x j k, (x,j) ∈ i.ctors → (x,k) ∈ i.ctors → j = k
  eq : ∀ k p, isEq k = true → fs.lookup k = some p → M.eq (θ.fam k).name
  data : ∀ i ∈ v.w.insts, ¬ M.eq (θ.fam i.family).name
  known : ∀ i ∈ v.w.insts, ∃ p, fs.lookup i.family = some p

theorem Marked.on {M θ θ' v fs} (h : Marked M θ v fs) (e : θ'.fam = θ.fam) : Marked M θ' v fs := by
  obtain ⟨a,b,c,d,f,g⟩ := h
  exact ⟨by rw [e]; exact a,by rw [e]; exact b,c,by rw [e]; exact d,by rw [e]; exact f,g⟩

/-- All that holds where a reading starts. -/
structure Here (s : Sig) (M : Marks) (L : String → Prop) (θ : SigMap) (v : View) (c : Case) : Prop where
  made : Made L v c
  good : Good L θ s v c
  marked : Marked M θ v c.env.families

/-- What the names of the source mean, for less than `K`. -/
structure Sees (s : Sig) (M : Marks) (all : List Module) (home : String) (K : Nat) (θ : SigMap) (v : View) (ρ : List (String × Meaning.Val)) : Prop where
  env : Env s M all K θ ρ v.vars
  knows : Knows s M all home K θ v

theorem Knows.down {J K} (le : J ≤ K) (h : Knows s M all home K θ v) : Knows s M all home J θ v := fun x f n => ⟨(h x f n).1,fun p ts N I w l => (h x f n).2 p ts N I w (by omega)⟩
theorem Sees.down {J K ρ} (le : J ≤ K) (h : Sees s M all home K θ v ρ) : Sees s M all home J θ v ρ := ⟨h.env.down le,h.knows.down le⟩
theorem Sees.within {K ρ ρ' vars} (h : Sees s M all home K θ v ρ) (k : Env s M all K θ ρ' vars) : Sees s M all home K θ {v with vars := vars ++ v.vars} (ρ'++ρ) :=
  ⟨k.append h.env,h.knows⟩

theorem Here.on (H : Here s M L θ v c) (l : Later c d) : Here s M L θ v d := ⟨H.made.back l,H.good.back H.made l,l.fams ▸ H.marked⟩
theorem Here.closed (H : Here s M L θ v c) : Closes (One θ) := fun _ e => e ▸ H.good.right.names.closed
theorem toNow : Stays L (One θ) L (Now s (One θ) L v c) := .of (fun _ h => h) fun _ q => q.1
theorem Here.toOne (H : Here s M L θ v c) : Stays L (Now s (One θ) L v c) L (One θ) := .of (fun _ h => h) fun _ e => ⟨e,e ▸ H.good⟩
theorem Here.within {vars} (H : Here s M L θ v c) (k : Vars s (One θ) L vars) : Here s M L θ {v with vars := vars ++ v.vars} c :=
  have on := fun x (i : x ∈ vars ++ v.vars) => List.mem_append.mp i
  ⟨H.made.view rfl rfl fun x i => (on x i).elim (fun i => ⟨(k x i).live,(k x i).type⟩) (H.made.vars x),
    H.good.view rfl rfl fun x i => (on x i).elim (fun i => (k x i).mean θ rfl) (H.good.vars x),⟨H.marked.names,H.marked.same,H.marked.once,H.marked.eq,H.marked.data,H.marked.known⟩⟩
/-- One more constant. -/
theorem Here.more {a u : Expr} (H : Here s M L θ v c) (k : In L 0 a) (sh : Shut u) (j : El s.fams u (θ.act a)) :
    Here s M (More L c) (SigMap.set θ (freshName c.next) u) v (c.more a) :=
  ⟨H.made.more k,H.good.more H.made k j sh,⟨H.marked.names,H.marked.same,H.marked.once,H.marked.eq,H.marked.data,H.marked.known⟩⟩
theorem Knows.on {K} (H : Here s M L θ v c) (e : Ext L θ θ') (h : Knows s M all home K θ v) : Knows s M all home K θ' v := fun x f n => ⟨(h x f n).1,fun p ts N J w l q => by
  obtain ⟨_,_,key,en,_,mi,st,_⟩ := id n
  obtain ⟨a,b⟩ := H.made.known.fns key en f mi st
  rw [e.act (show In L 0 (.global f.key) from H.made.plain _ a),e.act (b.mono H.made.plain)]
  exact (h x f n).2 p ts N J w l q⟩
theorem Sees.on {K ρ} (H : Here s M L θ v c) (e : Ext L θ θ') (h : Sees s M all home K θ v ρ) : Sees s M all home K θ' v ρ := ⟨h.env.on e H.made.vars,h.knows.on H e⟩

/-! ### What a run that ended says -/

theorem noneWait (l : Later c d) (z : d.waiting = []) : c.waiting = [] := by
  cases h : c.waiting with
  | nil => rfl
  | cons w _ => have := l.kept w (by rw [h]; exact .head _); rw [z] at this; cases this
/-- Where none waits, nothing but `L` has a value. -/
theorem Says.at {α} {x : R α} {A B r} (h : Says s (One θ) L v c x A B) (H : Here s M L θ v c) (q : x v c = .ok (r,d)) (z : d.waiting = []) :
    A L r ∧ ∃ η, Ext L θ η ∧ B η r := by
  obtain ⟨L',g,_,a,w⟩ := h.ok _ _ q
  obtain ⟨η,e,_,b⟩ := w θ H.good rfl (by rw [z]; exact fun _ i => by cases i)
  have : L' = L := funext fun k => propext ⟨fun l => (g.new k l).resolve_right (by simp [Waits,z]),g.sub k⟩
  exact ⟨this ▸ a,η,e,b⟩
theorem TermIs.at {x : R (Expr × Expr)} {t a} (h : TermIs s (One θ) L v c x) (H : Here s M L θ v c) (q : x v c = .ok ((t,a),d)) (z : d.waiting = []) : Is s (One θ) L t a := by
  obtain ⟨k,η,e,b⟩ := Says.at h H q z
  exact ⟨k.1,k.2,fun _ e' => by cases e'; rw [← e.act k.1,← e.act k.2]; exact b⟩
theorem TypeIs.at {x : R Expr} {a} (h : TypeIs s (One θ) L v c x) (H : Here s M L θ v c) (q : x v c = .ok (a,d)) (z : d.waiting = []) : IsTy s (One θ) L a := by
  obtain ⟨k,η,e,b⟩ := Says.at h H q z
  exact ⟨k,fun _ e' => by cases e'; rw [← e.act k]; exact b⟩
theorem ValueIs.at {x : R Expr} {t a} (h : ValueIs s (One θ) L v c a x) (H : Here s M L θ v c) (ka : In L 0 a) (q : x v c = .ok (t,d)) (z : d.waiting = []) : Is s (One θ) L t a := by
  obtain ⟨k,η,e,b⟩ := Says.at h H q z
  exact ⟨k,ka,fun _ e' => by cases e'; rw [← e.act k,← e.act ka]; exact b⟩
theorem VarsIs.at {x : R (Option (List (String × Expr × Expr)))} {vars} (h : VarsIs s (One θ) L v c x) (H : Here s M L θ v c) (q : x v c = .ok (some vars,d)) (z : d.waiting = []) :
    Vars s (One θ) L vars := by
  obtain ⟨k,η,e,b⟩ := Says.at h H q z
  exact fun x i => ⟨(k _ rfl x i).1,(k _ rfl x i).2,fun _ e' => by cases e'; rw [← e.act (k _ rfl x i).1,← e.act (k _ rfl x i).2]; exact b _ rfl x i⟩
/-- A term that settled. -/
theorem Here.settles {t u} (H : Here s M L θ v c) (q : settle t v c = .ok (u,d)) (k : In L 0 t) : c = d ∧ In L 0 u ∧ Agree θ t u :=
  ⟨(H.made.settles q k).1.symm,(H.made.settles q k).2,H.good.settles q⟩
theorem IsTy.one {a b} (h : IsTy s (One θ) L a) (k : In L 0 b) (e : Agree θ a b) : IsTy s (One θ) L b := h.conv k fun _ q => q ▸ e
theorem Is.one {t a b} (h : Is s (One θ) L t a) (k : In L 0 b) (e : Agree θ a b) : Is s (One θ) L t b := h.conv k fun _ q => q ▸ e

/-- What every reader says of the values that the source gives, with the bound `n`. -/
structure Speaks (s : Sig) (M : Marks) (all : List Module) (home : String) (n : Nat) : Prop where
  term : ∀ {L θ v c d e want t a}, Here s M L θ v c → Wants s (One θ) L want → term n e want v c = .ok ((t,a),d) → d.waiting = [] →
    ∀ {N K ρ w}, Sees s M all home (K+cost N) θ v ρ → evalAt all N home ρ e = some w → At s M all K w (θ.act t) (θ.act a)
  check : ∀ {L θ v c d e a t}, Here s M L θ v c → IsTy s (One θ) L a → check n e a v c = .ok (t,d) → d.waiting = [] →
    ∀ {N K ρ w}, Sees s M all home (K+cost N) θ v ρ → evalAt all N home ρ e = some w → At s M all K w (θ.act t) (θ.act a)
  lambda : ∀ {L θ v c d p ps body g t a}, Here s M L θ v c → IsTy s (One θ) L g → lambda n p ps body g v c = .ok ((t,a),d) → d.waiting = [] →
    (ps = [] → ∀ {N K ρ w}, Sees s M all home (K+cost N) θ v ρ → evalAt all N home ρ body = some w → At s M all K w (θ.act t) (θ.act g)) ∧
    (ps ≠ [] → ∀ {K ρ}, Sees s M all home K θ v ρ → At s M all K (.fn home ρ (ps.map Meaning.paramName) body) (θ.act t) (θ.act g))
  apply : ∀ {L θ v c d p f a xs t b}, Here s M L θ v c → Is s (One θ) L f a → apply n p f a xs v c = .ok ((t,b),d) → d.waiting = [] →
    ∀ {N m K ρ g ws w}, Sees s M all home (K+m*(cost m+1)+cost N) θ v ρ → At s M all (K+m*(cost m+1)) g (θ.act f) (θ.act a) →
      xs.mapM (evalAt all N home ρ) = some ws → applyAt all m g ws = some w → At s M all K w (θ.act t) (θ.act b)
  build : ∀ {L θ v c d p k xs want t a}, Here s M L θ v c → Wants s (One θ) L want → build n p k xs want v c = .ok ((t,a),d) → d.waiting = [] →
    ∀ {N K ρ ws}, Sees s M all home (K+cost N) θ v ρ → xs.mapM (evalAt all N home ρ) = some ws → At s M all K (.con k ws) (θ.act t) (θ.act a)
  buildIn : ∀ {L θ v c d p k xs inst t a}, Here s M L θ v c → inst ∈ v.w.insts → buildIn n p k xs inst v c = .ok ((t,a),d) → d.waiting = [] →
    ∀ {N K ρ ws}, Sees s M all home (K+cost N) θ v ρ → xs.mapM (evalAt all N home ρ) = some ws → At s M all K (.con k ws) (θ.act t) (θ.act a)
  fields : ∀ {L θ v c d k fs xs seen r}, Here s M L θ v c → fs.length = xs.length → IsTele s (One θ) L seen (fs.map (Field.binding k)) →
    fields n k fs xs seen v c = .ok (r,d) → d.waiting = [] →
    ∀ {N K ρ ws}, Sees s M all home (K+cost N) θ v ρ → xs.mapM (evalAt all N home ρ) = some ws →
      ∃ more : List Expr, r = more.reverse ++ seen ∧ Ats s M all K ws (seen.map θ.act) ((fs.map (Field.binding k)).map θ.binder) (more.map θ.act)
  function : ∀ {L θ v c d p x ts xs want t a}, Here s M L θ v c → Wants s (One θ) L want → function n p x ts xs want v c = .ok ((t,a),d) → d.waiting = [] →
    ∀ {N m K ρ p' g ws w}, Sees s M all home (K+m*(cost m+1)+cost N) θ v ρ → ((x == "refl") = false → evalAt all N home [] (.name p' x ts) = some g) →
      xs.mapM (evalAt all N home ρ) = some ws → applyAt all m g ws = some w → At s M all K w (θ.act t) (θ.act a)
  arms : ∀ {L θ v c d p same x a split want arms t b}, Here s M L θ v c → Vars s (One θ) L same → Is s (One θ) L x a → Wants s (One θ) L want →
    armsOf n p same x a split want arms v c = .ok ((t,b),d) → d.waiting = [] →
    ∀ {N K ρ ρ' y more e w}, Sees s M all home (K+cost N) θ v ρ → Env s M all (K+cost N) θ ρ' same → At s M all (K+cost N) y (θ.act x) (θ.act a) →
      Meaning.choose arms y = some (more,e) → evalAt all N home (more ++ ρ' ++ ρ) e = some w → At s M all K w (θ.act t) (θ.act b)
  bindPat : ∀ {L θ v c d q x a r}, Here s M L θ v c → Is s (One θ) L x a → bindPat n q x a v c = .ok (r,d) → d.waiting = [] →
    ∀ {K y}, At s M all K y (θ.act x) (θ.act a) →
      (r = none → Meaning.fits q y = none) ∧ ∀ vars, r = some vars → ∃ more, Meaning.fits q y = some more ∧ Env s M all K θ more vars
  bindAll : ∀ {L θ v c d k qs xs fs seen r}, Here s M L θ v c → IsTele s (One θ) L seen (fs.map (Field.binding k)) →
    AreVals s (One θ) L seen (fs.map (Field.binding k)) xs → qs.length = xs.length → bindAll n k qs xs fs seen v c = .ok (r,d) → d.waiting = [] →
    ∀ {K ys}, Ats s M all K ys (seen.map θ.act) ((fs.map (Field.binding k)).map θ.binder) (xs.map θ.act) →
      (r = none → Meaning.fits.go qs ys = none) ∧ ∀ vars, r = some vars → ∃ more, Meaning.fits.go qs ys = some more ∧ Env s M all K θ more vars

theorem Speaks.zero : Speaks s M all home 0 := by
  exact {
    term _ _ q := by cases q
    check _ _ q := by cases q
    lambda _ _ q := by cases q
    apply _ _ q := by cases q
    build _ _ q := by cases q
    buildIn _ _ q := by cases q
    fields _ _ _ q := by cases q
    function _ _ q := by cases q
    arms _ _ _ _ q := by unfold armsOf at q; cases q
    bindPat _ _ q := by cases q
    bindAll _ _ _ _ q := by cases q }

variable (D : Declared s) (full : s.holes = []) {n : Nat} (h : Speaks s M all home n)

macro "follows" n:term : tactic => `(tactic| (obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩ := keep $n; (try dsimp only); keeps))
/-- One step and what follows it. -/
theorem steps {α β} {x : R α} {f : α → R β} {r} (q : (x >>= f) v c = .ok (r,d)) (z : d.waiting = []) (k : ∀ a, Keeps (f a)) :
    ∃ a e, x v c = .ok (a,e) ∧ f a v e = .ok (r,d) ∧ e.waiting = [] := by
  obtain ⟨a,e,p,q⟩ := runBind.mp q
  exact ⟨a,e,p,q,noneWait (k _ _ _ _ _ q) z⟩
/-- A step that looks. -/
theorem looksAt {α β} {x : R α} {f : α → R β} {r A} (l : Quiet x A) (q : (x >>= f) v c = .ok (r,d)) : ∃ a, x v c = .ok (a,c) ∧ A v c a ∧ f a v c = .ok (r,d) := by
  obtain ⟨a,e,p,q'⟩ := runBind.mp q
  obtain ⟨rfl,w⟩ := (l v c).1 _ _ p
  exact ⟨a,p,w,q'⟩
theorem readAt {β} {f : View → R β} {r} (q : (read >>= f) v c = .ok r) : f v v c = .ok r := q
theorem getAt {β} {f : Case → R β} {r} (q : (get >>= f) v c = .ok r) : f c v c = .ok r := q
theorem settleAt_ {β} {f : Expr → R β} {t r} (H : Here s M L θ v c) (k : In L 0 t) (q : (settle t >>= f) v c = .ok (r,d)) :
    ∃ u, In L 0 u ∧ Agree θ t u ∧ f u v c = .ok (r,d) := by
  obtain ⟨u,p,_,q⟩ := looksAt (Quiet.settle t) q
  exact ⟨u,(H.settles p k).2.1,(H.settles p k).2.2,q⟩

theorem agreeEv {a b} : Agree θ a b = Ev (θ.act a) (θ.act b) := rfl

include D full h in
theorem speakApply {p f a xs t b} (H : Here s M L θ v c) (i : Is s (One θ) L f a) (q : apply (n+1) p f a xs v c = .ok ((t,b),d)) (z : d.waiting = []) {N m K ρ g ws w}
    (S : Sees s M all home (K+m*(cost m+1)+cost N) θ v ρ) (j : At s M all (K+m*(cost m+1)) g (θ.act f) (θ.act a))
    (es : xs.mapM (evalAt all N home ρ) = some ws) (ap : applyAt all m g ws = some w) : At s M all K w (θ.act t) (θ.act b) := by
  unfold Reread.apply at q
  split at q
  · cases q; cases es
    rw [List.reverse_nil,applyNil] at ap; cases ap
    exact j.down (Nat.le_add_right _ _)
  · rename_i x xs
    obtain ⟨a',ka,ea,q⟩ := settleAt_ H i.type q
    split at q
    · rename_i k u y B
      have i' := i.one ka ea
      obtain ⟨kd,_⟩ := i'.ty.dom H.closed
      obtain ⟨⟨r,b'⟩,e₁,p₁,q,z₁⟩ := steps q z fun _ => by follows n
      have H₁ := H.on ((keep n).term _ _ _ _ _ _ p₁)
      have ir := TermIs.at ((reads D full n).term _ _ H.made (kd.want.on toNow)) H p₁ z₁
      dsimp only at q
      obtain ⟨_,_,e₂,q⟩ := settleAt_ H₁ ir.type q
      obtain ⟨_,_,e₃,q⟩ := settleAt_ H₁ kd.live q
      split at q
      · rename_i e'; cases eq_of_beq e'
        rw [List.mapM_cons] at es
        obtain ⟨wx,ex,es₁⟩ := Option.bind_eq_some_iff.mp es
        obtain ⟨ws',es',e⟩ := Option.bind_eq_some_iff.mp es₁
        cases e
        have ir' := ir.one kd.live (e₂.trans e₃.symm)
        have jx := (h.term H kd.want p₁ z₁ S ex).conv (.refl _) (e₃.trans e₂.symm)
        have next := ir'.sub H.closed i'
        have ty : θ.act (UK2.subst [r] B) = UK2.subst [θ.act r] (θ.act B) := SigMap.actSub (H.closed θ rfl) ..
        have j' : At s M all (K+m*(cost m+1)) g (θ.act f) (.pi k u (θ.act y) (θ.act B)) := j.conv (.refl _) (by have := ea.symm; unfold Agree at this; rwa [SigMap.act] at this)
        rcases j'.ofPi with ⟨rfl,pr⟩ | ⟨h',ρ',ps,bd,rfl⟩
        · refine h.apply H₁ next q z S ?_ es' (g := .proof) (by rw [applyProof] at ap ⊢; exact ap)
          rw [ty]; exact .proof (pr.ofPi (H.good.shut ir.live) (ir'.mean θ rfl))
        · obtain ⟨m,g,rfl,a₁,a₂⟩ := applySplit ap
          have le : cost m ≤ cost (m+1) := costMono (Nat.le_succ m)
          have big : K+m*(cost m+1)+cost (m+1) < K+(m+1)*(cost (m+1)+1) := by
            have : m*(cost m+1) ≤ m*(cost (m+1)+1) := Nat.mul_le_mul_left _ (by omega)
            rw [Nat.add_mul]; omega
          have := j'.app big (H.good.shut ir.live) (ir'.mean θ rfl) (jx.down (by omega)) a₁
          refine h.apply H₁ next q z (N := N) (S.down (by omega)) ?_ es' a₂
          rw [ty,SigMap.act]; exact this
      · obtain ⟨_,_,p,_⟩ := runBind.mp q; cases p
    · cases q

include D full h in
theorem speakCheck {e a t} (H : Here s M L θ v c) (k : IsTy s (One θ) L a) (q : check (n+1) e a v c = .ok (t,d)) (z : d.waiting = []) {N K ρ w}
    (S : Sees s M all home (K+cost N) θ v ρ) (ev : evalAt all N home ρ e = some w) : At s M all K w (θ.act t) (θ.act a) := by
  unfold Reread.check at q
  obtain ⟨⟨u,b⟩,e₁,p,q,z₁⟩ := steps q z fun _ => by follows n
  have H₁ := H.on ((keep n).term _ _ _ _ _ _ p)
  have j := h.term H k.want p z₁ S ev
  have i := TermIs.at ((reads D full n).term _ _ H.made (k.want.on toNow)) H p z₁
  dsimp only at q
  split at q
  · rename_i e'; cases eq_of_beq e'; cases q; exact j
  · obtain ⟨b',_,e₂,q⟩ := settleAt_ H₁ i.type q
    obtain ⟨a',_,e₃,q⟩ := settleAt_ H₁ k.live q
    split at q
    · rename_i e'; cases eq_of_beq e'; cases q
      exact j.conv (.refl _) (e₃.trans e₂.symm)
    · obtain ⟨_,_,p,_⟩ := runBind.mp q; cases p

theorem nameParam (a : Param) : nameOf a = Meaning.paramName a := by
  obtain ⟨p,u,n,t⟩ := a
  rfl

include D full h in
theorem speakLambda {p ps body g t a} (H : Here s M L θ v c) (k : IsTy s (One θ) L g) (q : lambda (n+1) p ps body g v c = .ok ((t,a),d)) (z : d.waiting = []) :
    (ps = [] → ∀ {N K ρ w}, Sees s M all home (K+cost N) θ v ρ → evalAt all N home ρ body = some w → At s M all K w (θ.act t) (θ.act g)) ∧
    (ps ≠ [] → ∀ {K ρ}, Sees s M all home K θ v ρ → At s M all K (.fn home ρ (ps.map Meaning.paramName) body) (θ.act t) (θ.act g)) := by
  unfold Reread.lambda at q
  split at q
  · obtain ⟨r,e₁,p₁,q,z₁⟩ := steps q z fun _ => .pure _
    cases q
    exact ⟨fun _ => h.check H k p₁ z₁,fun e => (e rfl).elim⟩
  · rename_i a₁ rest
    refine ⟨fun e => (by cases e),fun _ => ?_⟩
    obtain ⟨g',kg,eg,q⟩ := settleAt_ H k.live q
    split at q
    · rename_i k₁ m₁ x B
      have kg' := k.one kg eg
      obtain ⟨kx,_⟩ := kg'.dom H.closed
      obtain ⟨gk,_,p₁,q₁⟩ := runBind.mp q
      rw [runFresh] at p₁; cases p₁
      obtain ⟨r,e₂,p₂,q₂,z₂⟩ := steps q₁ z fun r => by cases r <;> follows n
      split at q₂
      · rename_i b
        obtain ⟨b',p₃,⟨mw,e⟩,q₃⟩ := looksAt (Quiet.bindIn _ b) q₂
        subst e
        cases q₃
        rcases outsideOk p₂ with ⟨b₁,T,p₃,e | e⟩ | ⟨e,_⟩
        · obtain ⟨e,_⟩ := e
          cases e
          have lt : Later c d := (laterMore c x).trans (((keep n).lambda _ _ _ _).within _ _ _ _ p₃)
          intro K ρ S
          -- What the body says for an argument.
          have run : ∀ {u}, Shut u → El s.fams u (θ.act x) → ∀ {J w}, J ≤ K → At s M all J w u (θ.act x) →
              ∃ H' : Here s M (More L c) (SigMap.set θ (freshName c.next) u) {v with vars := [(nameOf a₁,.global (freshName c.next),x)] ++ v.vars} (c.more x),
                IsTy s (One (SigMap.set θ (freshName c.next) u)) (More L c) (UK2.subst [.global (freshName c.next)] B) ∧
                (SigMap.set θ (freshName c.next) u).act (UK2.subst [.global (freshName c.next)] B) = UK2.subst [u] (θ.act B) ∧
                Ev (.app (θ.act (.lam k₁ m₁ x (under c b))) u) ((SigMap.set θ (freshName c.next) u).act b) ∧
                Sees s M all home J (SigMap.set θ (freshName c.next) u) {v with vars := [(nameOf a₁,.global (freshName c.next),x)] ++ v.vars} ((Meaning.paramName a₁,w)::ρ) := by
            intro u sh j J w le wj
            have ext := extSet H.made θ u
            have H₁ := H.more kx.live sh j
            have at_ : (SigMap.set θ (freshName c.next) u).act (.global (freshName c.next)) = u := by rw [SigMap.act,setHere]
            have sub : ∀ k, L k → More L c k := fun _ => .inl
            have eB : (SigMap.set θ (freshName c.next) u).act (UK2.subst [.global (freshName c.next)] B) = UK2.subst [u] (θ.act B) := by
              rw [SigMap.actSub (H₁.closed _ rfl),List.map_cons,List.map_nil,at_,ext.act kg'.live.2]
            have ty := kg'.mean θ rfl
            rw [SigMap.act] at ty
            have vs : Vars s (One (SigMap.set θ (freshName c.next) u)) (More L c) [(nameOf a₁,.global (freshName c.next),x)] :=
              oneVar ⟨.inr rfl,kx.live.mono sub,fun _ e => by cases e; rw [at_,ext.act kx.live]; exact j⟩
            have H₂ := H₁.within vs
            have kB : IsTy s (One (SigMap.set θ (freshName c.next) u)) (More L c) (UK2.subst [.global (freshName c.next)] B) :=
              ⟨liveSub (seen := [.global (freshName c.next)]) (kg'.live.2.mono sub) ⟨.inr rfl,trivial⟩,fun _ e => by cases e; rw [eB]; exact ty.ofPi.2 _ j⟩
            have kb := (Says.at ((reads D full n).lambda _ _ _ _ H₂.made (kB.on toNow)) H₂ p₃ z).1.1
            refine ⟨H₂,kB,eB,?_,?_⟩
            · rw [SigMap.act]
              refine Ev.beta.trans ?_
              rw [(boundTerm (d := d) (fun _ l => .inl l) kb mw).2.2 θ _ u (H.closed θ rfl) sh (.refl _ _)]
              exact .refl _
            · refine Sees.within (ρ' := [(Meaning.paramName a₁,w)]) ((S.down le).on H ext) ?_
              rw [nameParam]
              exact .cons (by rw [at_,ext.act kx.live]; exact wj) .nil
          refine At.conv ?_ (.refl _) eg
          rw [At.eq,show θ.act (.pi k₁ m₁ x B) = .pi k₁ m₁ (θ.act x) (θ.act B) by rw [SigMap.act]]
          refine .fn (.refl _) fun {k' m' X B'} e J N lt w u r sh j wj ap => ?_
          obtain ⟨eX,eB⟩ := e.ofPi
          have j' := j.conv eX.symm
          have wj' := wj.conv (.refl _) eX
          obtain ⟨H',ty,tB,beta,S'⟩ := run sh j' (Nat.le_of_lt lt) wj'
          have ih := h.lambda H' ty p₃ z
          have done : At s M all J r ((SigMap.set θ (freshName c.next) u).act b) ((SigMap.set θ (freshName c.next) u).act (UK2.subst [.global (freshName c.next)] B)) := by
            cases N with
            | zero => simp [applyAt] at ap
            | succ N =>
              have le : cost N ≤ cost (N+1) := costMono (Nat.le_succ N)
              rw [applyAt.eq_def] at ap
              dsimp only at ap
              split at ap
              · rename_i e; cases e
              · rename_i e
                obtain ⟨g₂,p,q⟩ := Option.bind_eq_some_iff.mp ap
                rw [applyNil] at q; cases q
                rw [List.map_cons,List.cons.injEq,List.map_eq_nil_iff] at e
                obtain ⟨e',e₀⟩ := e
                rw [← e'] at p
                exact ih.1 e₀ (N := N) (S'.down (by omega)) p
              · rename_i e
                rename_i no
                rw [List.map_cons,List.cons.injEq] at e
                obtain ⟨e',e₀⟩ := e
                rw [applyNil] at ap; cases ap
                rw [← e',← e₀]
                exact ih.2 (fun e₁ => no (by rw [← e₀,e₁]; rfl)) (S'.down (by omega : J ≤ _))
          refine done.conv beta ?_
          rw [tB]; exact (eB.inst (.refl _)).symm
        · cases e
        · cases e
      · obtain ⟨_,_,_,q₂⟩ := runBind.mp q₂; cases q₂; cases z
    · cases q
end Surface.Reread
