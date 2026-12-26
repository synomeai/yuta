import Yuta.Surface.Says

/-! What is known of terms while a source is read again: that they are types,
members of types, or values for the binders of a row. `Q` is what the values of
the unknown constants satisfy at the time. Such a fact stays when a step gives
values to more constants (`Stays`). -/
namespace Surface.Reread
open UK2 UK2.Expr UK3
open _root_.Param (Sig Declared Decl)
open OneContext.Moves (Even El Ty Vals Shut Ev Tells)

variable {s : Sig} {Q Q' Q'' P P' : SigMap → Prop} {L L' L'' : String → Prop} {v : View} {c d : Case}

/-- What is good for the case, and `P`. -/
def Now (s : Sig) (P : SigMap → Prop) (L : String → Prop) (v : View) (c : Case) (θ : SigMap) : Prop := P θ ∧ Good L θ s v c

structure Stays (L : String → Prop) (Q : SigMap → Prop) (L' : String → Prop) (Q' : SigMap → Prop) : Prop where
  sub : ∀ k, L k → L' k
  back : ∀ θ', Q' θ' → ∃ θ, Q θ ∧ Ext L θ θ'
theorem Stays.trans (h : Stays L Q L' Q') (k : Stays L' Q' L'' Q'') : Stays L Q L'' Q'' :=
  ⟨fun x l => k.sub x (h.sub x l),fun η q => by
    obtain ⟨θ',q',e'⟩ := k.back η q
    obtain ⟨θ,q,e⟩ := h.back θ' q'
    exact ⟨θ,q,e.trans e' h.sub⟩⟩
theorem Stays.of (sub : ∀ k, L k → L' k) (h : ∀ θ, Q' θ → Q θ) : Stays L Q L' Q' := ⟨sub,fun θ q => ⟨θ,h θ q,.refl _ _⟩⟩

structure IsTy (s : Sig) (Q : SigMap → Prop) (L : String → Prop) (a : Expr) : Prop where
  live : In L 0 a
  mean : ∀ θ, Q θ → Ty s.fams (θ.act a)
structure Is (s : Sig) (Q : SigMap → Prop) (L : String → Prop) (t a : Expr) : Prop where
  live : In L 0 t
  type : In L 0 a
  mean : ∀ θ, Q θ → El s.fams (θ.act t) (θ.act a)
/-- The binders `bs` below the values `seen`, the last one first. -/
structure IsTele (s : Sig) (Q : SigMap → Prop) (L : String → Prop) (seen : List Expr) (bs : Ctx) : Prop where
  live : Ins L 0 seen
  tele : Tele L seen.length bs
  mean : ∀ θ, Q θ → Tells s.fams (seen.map θ.act) (bs.map θ.binder)
/-- `xs` are values for them. -/
structure AreVals (s : Sig) (Q : SigMap → Prop) (L : String → Prop) (seen : List Expr) (bs : Ctx) (xs : List Expr) : Prop where
  live : Ins L 0 xs
  mean : ∀ θ, Q θ → Vals s.fams (seen.map θ.act) (bs.map θ.binder) (xs.map θ.act)

theorem Is.ty {t a} (h : Is s Q L t a) : IsTy s Q L a := ⟨h.type,fun θ q => (h.mean θ q).ty⟩
theorem IsTy.on {a} (h : IsTy s Q L a) (g : Stays L Q L' Q') : IsTy s Q' L' a :=
  ⟨h.live.mono g.sub,fun θ' q => by obtain ⟨θ,q,e⟩ := g.back θ' q; rw [e.act h.live]; exact h.mean θ q⟩
theorem Is.on {t a} (h : Is s Q L t a) (g : Stays L Q L' Q') : Is s Q' L' t a :=
  ⟨h.live.mono g.sub,h.type.mono g.sub,fun θ' q => by obtain ⟨θ,q,e⟩ := g.back θ' q; rw [e.act h.live,e.act h.type]; exact h.mean θ q⟩
theorem IsTele.on {seen bs} (h : IsTele s Q L seen bs) (g : Stays L Q L' Q') : IsTele s Q' L' seen bs :=
  ⟨h.live.mono g.sub,h.tele.mono g.sub,fun θ' q => by obtain ⟨θ,q,e⟩ := g.back θ' q; rw [e.acts h.live,e.tele h.tele]; exact h.mean θ q⟩
theorem AreVals.on {seen bs xs} (t : IsTele s Q L seen bs) (h : AreVals s Q L seen bs xs) (g : Stays L Q L' Q') : AreVals s Q' L' seen bs xs :=
  ⟨h.live.mono g.sub,fun θ' q => by obtain ⟨θ,q,e⟩ := g.back θ' q; rw [e.acts h.live,e.acts t.live,e.tele t.tele]; exact h.mean θ q⟩

/-- `L` and what is known give closed values. -/
def Closes (Q : SigMap → Prop) : Prop := ∀ θ, Q θ → θ.Closed
theorem Now.closes : Closes (Now s P L v c) := fun _ q => q.2.right.names.closed

theorem liveSub {seen : List Expr} {a : Expr} (h : In L seen.length a) (k : Ins L 0 seen) : In L 0 (UK2.subst seen a) := In.subst (by rwa [Nat.zero_add]) k
theorem IsTele.head {seen b bs} (cl : Closes Q) (h : IsTele s Q L seen (b::bs)) : IsTy s Q L (UK2.subst seen b.ty) :=
  ⟨liveSub h.tele.1 h.live,fun θ q => by rw [SigMap.actSub (cl θ q)]; exact (h.mean θ q).1⟩
theorem IsTele.tail {seen b bs x} (cl : Closes Q) (h : IsTele s Q L seen (b::bs)) (m : Is s Q L x (UK2.subst seen b.ty)) : IsTele s Q L (x::seen) bs :=
  ⟨⟨m.live,h.live⟩,h.tele.2,fun θ q => (h.mean θ q).2 _ (by have := m.mean θ q; rwa [SigMap.actSub (cl θ q)] at this)⟩
theorem AreVals.nil {seen} : AreVals s Q L seen [] [] := ⟨trivial,fun _ _ => trivial⟩
theorem AreVals.cons {seen b bs x xs} (cl : Closes Q) (m : Is s Q L x (UK2.subst seen b.ty)) (h : AreVals s Q L (x::seen) bs xs) : AreVals s Q L seen (b::bs) (x::xs) :=
  ⟨⟨m.live,h.live⟩,fun θ q => ⟨by have := m.mean θ q; rwa [SigMap.actSub (cl θ q)] at this,h.mean θ q⟩⟩
theorem AreVals.head {seen b bs x xs} (cl : Closes Q) (t : IsTele s Q L seen (b::bs)) (h : AreVals s Q L seen (b::bs) (x::xs)) : Is s Q L x (UK2.subst seen b.ty) :=
  ⟨h.live.1,(t.head cl).live,fun θ q => by rw [SigMap.actSub (cl θ q)]; exact (h.mean θ q).1⟩
theorem AreVals.tail {seen b bs x xs} (h : AreVals s Q L seen (b::bs) (x::xs)) : AreVals s Q L (x::seen) bs xs := ⟨h.live.2,fun θ q => (h.mean θ q).2⟩

/-! ### Settled types and values -/

theorem IsTy.conv {a b} (h : IsTy s Q L a) (k : In L 0 b) (e : ∀ θ, Q θ → Agree θ a b) : IsTy s Q L b := ⟨k,fun θ q => (h.mean θ q).conv (e θ q)⟩
theorem Is.conv {t a b} (h : Is s Q L t a) (k : In L 0 b) (e : ∀ θ, Q θ → Agree θ a b) : Is s Q L t b := ⟨h.live,k,fun θ q => (h.mean θ q).conv (e θ q)⟩
theorem Is.even {t u a} (h : Is s Q L t a) (k : In L 0 u) (e : ∀ θ, Q θ → Agree θ t u) : Is s Q L u a := ⟨k,h.type,fun θ q => (h.mean θ q).even (e θ q)⟩

/-! ### Steps -/

abbrev TypeIs (s : Sig) (P : SigMap → Prop) (L : String → Prop) (v : View) (c : Case) (x : R Expr) : Prop :=
  Says s P L v c x (fun L r => In L 0 r) fun θ r => Ty s.fams (θ.act r)
abbrev TermIs (s : Sig) (P : SigMap → Prop) (L : String → Prop) (v : View) (c : Case) (x : R (Expr × Expr)) : Prop :=
  Says s P L v c x (fun L r => In L 0 r.1 ∧ In L 0 r.2) fun θ r => El s.fams (θ.act r.1) (θ.act r.2)
abbrev ValueIs (s : Sig) (P : SigMap → Prop) (L : String → Prop) (v : View) (c : Case) (a : Expr) (x : R Expr) : Prop :=
  Says s P L v c x (fun L r => In L 0 r) fun θ r => El s.fams (θ.act r) (θ.act a)

variable {α β : Type} {x : R α} {A : (String → Prop) → α → Prop} {B : SigMap → α → Prop} {A' : (String → Prop) → β → Prop} {B' : SigMap → β → Prop}
/-- What a step says, as facts for the next one. -/
theorem Says.next {f : α → R β} (h : Says s P L v c x A B)
    (k : ∀ r L' P' d, Made L' v d → Stays L (Now s P L v c) L' (Now s P' L' v d) → A L' r → (∀ θ, Now s P' L' v d θ → B θ r) → Says s P' L' v d (f r) A' B') :
    Says s P L v c (x >>= f) A' B' :=
  h.bind fun r L' d g m a => k r L' _ d m ⟨g.sub,fun θ' ⟨⟨_,θ,p,y,e⟩,_⟩ => ⟨θ,⟨p,y⟩,e⟩⟩ a fun _ q => q.1.1
theorem TypeIs.next {x : R Expr} {f : Expr → R β} (h : TypeIs s P L v c x)
    (k : ∀ r L' P' d, Made L' v d → Stays L (Now s P L v c) L' (Now s P' L' v d) → IsTy s (Now s P' L' v d) L' r → Says s P' L' v d (f r) A' B') :
    Says s P L v c (x >>= f) A' B' := Says.next h fun r L' P' d m g a b => k r L' P' d m g ⟨a,b⟩
theorem TermIs.next {x : R (Expr × Expr)} {f : Expr × Expr → R β} (h : TermIs s P L v c x)
    (k : ∀ t a L' P' d, Made L' v d → Stays L (Now s P L v c) L' (Now s P' L' v d) → Is s (Now s P' L' v d) L' t a → Says s P' L' v d (f (t,a)) A' B') :
    Says s P L v c (x >>= f) A' B' := Says.next h fun r L' P' d m g a b => k r.1 r.2 L' P' d m g ⟨a.1,a.2,b⟩
theorem ValueIs.next {a} {x : R Expr} {f : Expr → R β} (h : ValueIs s P L v c a x) (ka : In L 0 a)
    (k : ∀ r L' P' d, Made L' v d → Stays L (Now s P L v c) L' (Now s P' L' v d) → Is s (Now s P' L' v d) L' r a → Says s P' L' v d (f r) A' B') :
    Says s P L v c (x >>= f) A' B' := Says.next h fun r L' P' d m g l b => k r L' P' d m g ⟨l,ka.mono g.sub,b⟩

theorem IsTy.done {a} (m : Made L v c) (h : IsTy s (Now s P L v c) L a) : TypeIs s P L v c (pure a) := .pure m h.live fun θ g p => h.mean θ ⟨p,g⟩
theorem Is.done {t a} (m : Made L v c) (h : Is s (Now s P L v c) L t a) : TermIs s P L v c (pure (t,a)) := .pure m ⟨h.live,h.type⟩ fun θ g p => h.mean θ ⟨p,g⟩
theorem Is.value {t a} (m : Made L v c) (h : Is s (Now s P L v c) L t a) : ValueIs s P L v c a (pure t) := .pure m h.live fun θ g p => h.mean θ ⟨p,g⟩

/-- Settling a type, or a value, or the type of a value. -/
theorem IsTy.settle {a} {f : Expr → R β} (m : Made L v c) (h : IsTy s (Now s P L v c) L a)
    (k : ∀ b, IsTy s (Now s P L v c) L b → (∀ θ, Now s P L v c θ → Agree θ a b) → Says s P L v c (f b) A' B') : Says s P L v c (Reread.settle a >>= f) A' B' :=
  (Quiet.settle a).then_ fun b q => by
    have l := settleIn' (fun k t e => (m.known.defs k t e).2.mono m.plain) m.facts q h.live
    have e : ∀ θ, Now s P L v c θ → Agree θ a b := fun θ g => settleSame g.2.right.names.closed g.2.right.defs g.2.facts q
    exact k b (h.conv l e) e
theorem Is.settle {t a} {f : Expr → R β} (m : Made L v c) (h : Is s (Now s P L v c) L t a)
    (k : ∀ u, Is s (Now s P L v c) L u a → (∀ θ, Now s P L v c θ → Agree θ t u) → Says s P L v c (f u) A' B') : Says s P L v c (Reread.settle t >>= f) A' B' :=
  (Quiet.settle t).then_ fun b q => by
    have l := settleIn' (fun k t e => (m.known.defs k t e).2.mono m.plain) m.facts q h.live
    have e : ∀ θ, Now s P L v c θ → Agree θ t b := fun θ g => settleSame g.2.right.names.closed g.2.right.defs g.2.facts q
    exact k b (h.even l e) e
/-- Two types that settle to the same term. -/
theorem sameSettled {a b : Expr} {f : R β} {p m'} (m : Made L v c) (ka : In L 0 a) (kb : In L 0 b)
    (h : (∀ θ, Now s P L v c θ → Agree θ a b) → Says s P L v c f A' B') :
    Says s P L v c (Reread.settle a >>= fun x => Reread.settle b >>= fun y => if (x == y) = true then f else Reread.wrong p m') A' B' :=
  (Quiet.settle a).then_ fun x q => (Quiet.settle b).then_ fun y r => by
    split
    · rename_i e; cases eq_of_beq e
      exact h fun θ g => (settleSame g.2.right.names.closed g.2.right.defs g.2.facts q).trans (settleSame g.2.right.names.closed g.2.right.defs g.2.facts r).symm
    · exact .wrong

/-- Opening a value of a type. -/
theorem Is.openUp {t a} (h : Is s (Now s P L v c) L t a) (m : Made L v c) {A : (String → Prop) → α → Prop} {B : SigMap → α → Prop} : Says s P L v c (Reread.openUp t a : R α) A B :=
  .openUp m h.live h.type fun θ g p => h.mean θ ⟨p,g⟩

/-- Names for values. -/
abbrev Vars (s : Sig) (Q : SigMap → Prop) (L : String → Prop) (vars : List (String × Expr × Expr)) : Prop := ∀ x ∈ vars, Is s Q L x.2.1 x.2.2
theorem Vars.within {vars} {x : R α} (m : Made L v c) (h : Vars s (Now s P L v c) L vars)
    (k : ∀ P', Made L {v with vars := vars ++ v.vars} c → Stays L (Now s P L v c) L (Now s P' L {v with vars := vars ++ v.vars} c) →
      Says s P' L {v with vars := vars ++ v.vars} c x A B) : Says s P L v c (Reread.within vars x) A B :=
  .within m (fun x i => ⟨(h x i).live,(h x i).type⟩) (fun θ g p x i => (h x i).mean θ ⟨p,g⟩) fun m => k _ m (.of (fun _ h => h) fun _ q => q.1)
/-- A name in scope. -/
theorem varIs {x t a} (m : Made L v c) (h : v.vars.lookup x = some (t,a)) : Is s (Now s P L v c) L t a := by
  have i : (x,t,a) ∈ v.vars := by
    generalize v.vars = xs at h
    induction xs with
    | nil => cases h
    | cons p ps ih =>
      obtain ⟨y,p⟩ := p
      rw [List.lookup_cons] at h
      split at h
      · rename_i e; cases h; cases eq_of_beq e; exact .head _
      · exact .tail _ (ih h)
  exact ⟨(m.vars _ i).1,(m.vars _ i).2,fun θ q => q.2.vars _ i⟩

/-- The part of reaching a constructor that needs the interpretation of the
    waiting functions. A successful call must give a member of the same type. -/
def CallsTyped (s : Sig) (n : Nat) : Prop :=
  ∀ {P L v c t a}, Made L v c → Is s (Now s P L v c) L t a →
    UK3.mentions (c.waiting.map (·.name)).contains t = true →
    Says s P L v c (goesOn n t)
      (fun M r => ∀ u, r = some u → In M 0 u)
      (fun η r => ∀ u, r = some u → El s.fams (η.act u) (η.act a))

theorem Is.reached {n} (calls : ∀ i, i < n → CallsTyped s i) {t a}
    (m : Made L v c) (j : Is s (Now s P L v c) L t a) : ValueIs s P L v c a (Reread.reached n t) := by
  induction n generalizing P L v c t with
  | zero => exact .deep
  | succ n ih =>
    unfold Reread.reached
    refine j.settle m fun t' j' _ => (Quiet.waits _).then_ fun w e => ?_
    cases w
    · exact j'.value m
    refine Says.next (calls n (Nat.lt_succ_self _) m j' e.symm) fun r M Q d md st k h => ?_
    cases r with
    | none => exact (j'.on st).value md
    | some u =>
      exact ih (fun i l => calls i (Nat.lt_succ_of_lt l)) md
        ⟨k u rfl,j.type.mono st.sub,fun θ p => h θ p u rfl⟩

#print axioms Is.reached
end Surface.Reread
