import Yuta.Surface.Meets

/-! Interpretations before and after a source reading. -/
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
  if d.tparams.isEmpty then key = baseOf v m d else key.startsWith (baseOf v m d ++ "[") = true
/-- What is known of the functions: for less than `K`, each is what the source says. -/
def Knows (s : Sig) (M : Marks) (all : List Module) (home : String) (K : Nat) (θ : SigMap) (v : View) : Prop :=
  ∀ x f, Names v x f → (x == "refl") = false ∧ ∀ p ts N J w, J+cost N ≤ K → evalAt all N home [] (.name p x ts) = some w → At s M all J w (θ.act (.global f.key)) (θ.act f.ty)

/-- The marks tell apart what the types of the source tell apart. -/
structure Marked (M : Marks) (θ : SigMap) (v : View) (fs : Fams) : Prop where
  names : ∀ i ∈ v.w.insts, ∀ x j, (x,j) ∈ i.ctors → M.ctor (θ.fam i.family).name j x
  same : ∀ i ∈ v.w.insts, ∀ x y j, (x,j) ∈ i.ctors → M.ctor (θ.fam i.family).name j y → y = x
  once : ∀ i ∈ v.w.insts, ∀ x j k, (x,j) ∈ i.ctors → (x,k) ∈ i.ctors → j = k
  eq : ∀ k p, isEq k = true → fs.lookup k = some p → M.eq (θ.fam k).name ∧
    ∀ j x, ¬ M.ctor (θ.fam k).name j x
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

structure IsTy (s : Sig) (Q : SigMap → Prop) (L : String → Prop) (a : Expr) : Prop where
  live : In L 0 a
  mean : ∀ θ, Q θ → Ty s.fams (θ.act a)

/-- A completed comparison below the parameters. The source computation
and the result of the original kernel term are the only endpoints. -/
def BodyRule (s : Sig) (M : Marks) (all : List Module)
    (fragment : View → Syn → Expr → Prop) : Prop :=
  ∀ {H v c L θ p name e a t y home K N ρ w}, Here s M L θ v c →
    IsTy s (One θ) L a → In L 0 t →
    everywhere 256 (sameBody H p name e a t) v c = .ok y → fragment v e a →
    Sees s M all home (K+cost N) θ v ρ → evalAt all N home ρ e = some w →
    At s M all K w (θ.act t) (θ.act a)

theorem Made.view {v' : View} (m : Made L v c) (w : v'.w = v.w) (b : v'.bodies = v.bodies) (h : ∀ x ∈ v'.vars, In L 0 x.2.1 ∧ In L 0 x.2.2) : Made L v' c := by
  obtain ⟨⟨a,b',c,d,e,f,g,h',i⟩,k,l,m,n,o,p,_⟩ := m
  refine ⟨⟨b ▸ a,w ▸ b',c,?_,w ▸ e,f,w ▸ g,w ▸ h',w ▸ i⟩,k,l,m,n,o,p,h⟩
  unfold Sorted at *; rw [w]; exact d
theorem Good.view {v' : View} {θ : SigMap} (g : Good L θ s v c) (w : v'.w = v.w) (b : v'.bodies = v.bodies) (h : ∀ x ∈ v'.vars, El s.fams (θ.act x.2.1) (θ.act x.2.2)) : Good L θ s v' c := by
  obtain ⟨⟨a,b',c,d,e⟩,f,h',_⟩ := g
  refine ⟨⟨b ▸ a,w ▸ b',fun k y f l => ?_,w ▸ d,w ▸ e⟩,f,h',h⟩
  obtain ⟨g,S⟩ := c k y f l
  exact ⟨g,S.found,S.front,fun o => S.size (by unfold Hidden at *; rwa [w] at o),fun o => S.rows (by unfold Hidden at *; rwa [w] at o),S.indices⟩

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

theorem Here.bind {u a : Expr} (H : Here s M L θ v c) (x : String)
    (ku : In L 0 u) (ka : In L 0 a) (j : El s.fams (θ.act u) (θ.act a)) :
    Here s M L θ {v with vars := (x,u,a)::v.vars} c := by
  refine ⟨H.made.view rfl rfl ?_,H.good.view rfl rfl ?_,
    ⟨H.marked.names,H.marked.same,H.marked.once,H.marked.eq,H.marked.data,H.marked.known⟩⟩
  · intro y i
    cases i with
    | head => exact ⟨ku,ka⟩
    | tail _ i => exact H.made.vars _ i
  · intro y i
    cases i with
    | head => exact j
    | tail _ i => exact H.good.vars _ i

end Surface.Reread
