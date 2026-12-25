import K11.H.World

namespace Yuta.K11.H
variable {C D E S U V F : Type}

-- K11-H5. Only the relation on private states is exposed; failures still
-- have an observable history. Synchronous matching is intentionally strong.
inductive Related (R : S → U → Prop) : Out E S → Out E U → Prop
  | failed (es) : Related R (es,none) (es,none)
  | done (es) {x y} (ok : R x y) : Related R (es,some x) (es,some y)

theorem prepend {R : S → U → Prop} {x : Out E S} {y : Out E U}
    (l : List E) (h : Related R x y) :
    Related R (l ++ x.1,x.2) (l ++ y.1,y.2) := by
  cases h with
  | failed => exact .failed _
  | done _ p => exact .done _ p

theorem horizontal {X Y : Type} {Q : X → Y → Prop} {R : S → U → Prop} {x : Out E S} {y : Out E U}
    (h : Related R x y) {f : S → Out E X} {g : U → Out E Y}
    (next : ∀ s u, R s u → Related Q (f s) (g u)) :
    Related Q (cont x f) (cont y g) := by
  cases h with
  | failed => exact .failed _
  | @done es s u ok =>
    exact prepend es (next s u ok)

theorem vertical {R : S → U → Prop} {Q : U → V → Prop}
    {x : Out E S} {y : Out E U} {z : Out E V}
    (h : Related R x y) (k : Related Q y z) :
    Related (fun s v => ∃ u, R s u ∧ Q u v) x z := by
  cases h with
  | failed => cases k; exact .failed _
  | done _ a => cases k with | done _ b => exact .done _ ⟨_,a,b⟩

-- Disjoint stores and tagged events. The scheduler supplies the order.
def parallel (a : World C E S) (b : World D F U) :
    World (Sum C D) (Sum E F) (S × U) :=
  fun (s,u) c => match c with
  | .inl l => (a s l).map fun (e,t) => (e.map Sum.inl,t,u)
  | .inr r => (b u r).map fun (e,v) => (e.map Sum.inr,s,v)

def Sim (a : World C E S) (b : World C E U) (R : S → U → Prop) :=
  ∀ c x y, R x y → Related R (one a c x) (one b c y)

theorem stepMatch {a : World C E S} {b : World C E U} {R : S → U → Prop}
    (p : Sim a b R) (c : C) {x y} (h : R x y) :
    (a x c = none ∧ b y c = none) ∨
    ∃ e s u, a x c = some (e,s) ∧ b y c = some (e,u) ∧ R s u := by
  have r := p c x y h
  unfold one at r
  generalize a x c = v at *
  generalize b y c = w at *
  rcases v with _|⟨i,s⟩ <;> rcases w with _|⟨j,u⟩ <;> simp at r ⊢
  all_goals cases r
  exact ⟨_,_,⟨rfl,rfl⟩,_,⟨rfl,rfl⟩,by assumption⟩

theorem spatial {W : Type} {a : World C E S} {b : World C E U}
    {c : World D F V} {d : World D F W} {R : S → U → Prop} {Q : V → W → Prop}
    (l : Sim a b R) (r : Sim c d Q) :
    Sim (parallel a c) (parallel b d) (fun x y => R x.1 y.1 ∧ Q x.2 y.2) := by
  rintro (i|i) ⟨s,v⟩ ⟨u,w⟩ ⟨p,q⟩
  · rcases stepMatch l i p with ⟨e,f⟩|⟨_,_,_,e,f,z⟩
    · simp [one,parallel,e,f]; exact .failed _
    · simp [one,parallel,e,f]; exact .done _ ⟨z,q⟩
  · rcases stepMatch r i q with ⟨e,f⟩|⟨_,_,_,e,f,z⟩
    · simp [one,parallel,e,f]; exact .failed _
    · simp [one,parallel,e,f]; exact .done _ ⟨p,z⟩

-- K11-H6: clients may choose the next command from each public reply.
inductive Client (C E : Type)
  | stop
  | ask (cmd : C) (next : E → Client C E)

def interact (w : World C E S) : Client C (List E) → S → Out E S
  | .stop,s => ([],some s)
  | .ask c k,s =>
    match w s c with
    | none => ([],none)
    | some (e,t) => let o := interact w (k e) t; (e ++ o.1,o.2)

theorem contextual {a : World C E S} {b : World C E U} {R : S → U → Prop}
    (p : Sim a b R) (k : Client C (List E)) {x y} (h : R x y) :
    Related R (interact a k x) (interact b k y) := by
  induction k generalizing x y with
  | stop => exact .done _ h
  | ask c k ih =>
    rcases stepMatch p c h with ⟨l,r⟩|⟨e,_,_,l,r,z⟩
    · simp [interact,l,r]; exact .failed _
    · simp only [interact,l,r]
      exact prepend e (ih e z)

-- K11-H7: one source command may compile to any finite target block.
def Implements (a : World C E S) (b : World D E U) (R : S → U → Prop) (emit : C → List D) :=
  ∀ c x y, R x y → Related R (one a c x) (audit b (emit c) y)

theorem compile {a : World C E S} {b : World D E U} {R : S → U → Prop}
    {emit : C → List D} (p : Implements a b R emit) (cs : List C) {x y} (h : R x y) :
    Related R (audit a cs x) (audit b (cs.flatMap emit) y) := by
  induction cs generalizing x y with
  | nil => exact .done _ h
  | cons c cs ih =>
    rw [List.flatMap_cons,append,audit]
    exact horizontal (p c x y h) (fun _ _ => ih)

end Yuta.K11.H
