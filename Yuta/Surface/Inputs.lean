import Yuta.Surface.Meets

/-! Interpretations before and after a source reading. -/
namespace Surface.Reread
open Yuta.Term Yuta.Term.Expr Yuta.Metatheory
open _root_.Yuta.Typing (Sig Declared Decl)
open Yuta.Admission.Many (erase)
open Yuta.Admission.Moves (Even El Ty Vals Shut Ev Tells)

variable {s : Sig} {M : Marks} {all : List Spec} {home : String} {L : String → Prop} {θ θ' : SigMap} {v : View} {c d : Case}

/-- One value for the unknown constants. -/
abbrev One (θ : SigMap) (η : SigMap) : Prop := η = θ

/-- The functions of the kernel that a name can mean. -/
def Names (v : View) (x : String) (f : FnInfo) : Prop := ∃ m d key e, ownerOf v x = some (m,d) ∧ (key,e) ∈ v.w.fns ∧ e.state = .done f ∧
  if d.tparams.isEmpty then key = baseOf v m d else key.startsWith (baseOf v m d ++ "[") = true

/-- The marks tell apart what the types of the source tell apart. -/
structure Marked (M : Marks) (θ : SigMap) (v : View) (fs : Yuta.Typing.Ordered.Entries) : Prop where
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

structure IsTy (s : Sig) (Q : SigMap → Prop) (L : String → Prop) (a : Expr) : Prop where
  live : In L 0 a
  mean : ∀ θ, Q θ → Ty s.fams (θ.act a)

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
