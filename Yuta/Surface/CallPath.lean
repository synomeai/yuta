import Yuta.Surface.Checked

/-! What the next call consumes. Only applications on the path traversed
    by goesOn are inspected, and the argument has its own typing evidence. -/
namespace Surface.Reread
open UK2 UK3
open _root_.Param (Sig)
open OneContext.Moves (El)

variable {s : Sig} {P : SigMap → Prop} {L : String → Prop} {v : View} {c : Case}
variable {n : Nat}

/-- The call exposed by the evaluation contexts of goesOn. -/
inductive Focus (key : String) (x : Expr) : Nat → Expr → Prop where
  | head : Focus key x 0 (.app (.global key) x)
  | app : Focus key x depth t → Focus key x (depth+1) (.app t y)
  | elim : Focus key x depth t → Focus key x (depth+1) (.elim k i m bs t)
  | split : Focus key x depth t → Focus key x (depth+1) (.split t m b)

/-- A checked argument at the domain actually used by called. -/
def Domains (s : Sig) (P : SigMap → Prop) (L : String → Prop) (v : View) (c : Case)
    (t : Expr) : Prop :=
  ∀ {key x f depth}, Focus key x depth t → c.waiting.find? (·.name == key) = some f →
    ∀ {k b A B}, settle f.type v c = .ok (.pi k b A B,c) →
      InCase s P L v c x A

/-- The local obligation at the one stored body. Its correctness must
    include agreement with the name, since the enclosing type may depend on it. -/
def CallsAt (s : Sig) (P : SigMap → Prop) (L : String → Prop) (v : View) (c : Case)
    (n : Nat) (t : Expr) : Prop :=
  ∀ {key x f depth i}, Focus key x depth t → n = i+1+depth → c.waiting.find? (·.name == key) = some f →
    ∀ {k b A B}, settle f.type v c = .ok (.pi k b A B,c) →
    InCase s P L v c x A →
    Says s P L v c (called i f x) (fun M u => In M 0 u)
      (fun η u => Agree η (.app (.global key) x) u)

abbrev Unfolds (s : Sig) (P : SigMap → Prop) (L : String → Prop) (v : View) (c : Case)
    (t : Expr) (x : R (Option Expr)) : Prop :=
  Says s P L v c x (fun M r => ∀ u, r = some u → In M 0 u)
    (fun η r => ∀ u, r = some u → Agree η t u)

private theorem wrap {x : R (Option Expr)} {t : Expr}
    (h : Unfolds s P L v c t x) (g : Expr → Expr)
    (scope : ∀ M, (∀ k, L k → M k) → ∀ u, In M 0 u → In M 0 (g u))
    (eq : ∀ η u, Agree η t u → Agree η (g t) (g u)) :
    Unfolds s P L v c (g t) (do return (← x).map g) := by
  refine Says.bind h fun r M d gr md kr => ?_
  cases r with
  | none => exact .pure md (fun _ e => by cases e) (fun _ _ _ _ e => by cases e)
  | some u =>
    exact .pure md (fun _ e => by cases e; exact scope M gr.sub u (kr _ rfl))
      fun η _ p _ e => by cases e; exact eq η u (p.1 _ rfl)

private theorem runCall {key x f}
    (dom : Domains s P L v c (.app (.global key) x))
    (hit : c.waiting.find? (·.name == key) = some f) (r : CallsAt s P L v c (n+1) (.app (.global key) x)) :
    Unfolds s P L v c (.app (.global key) x) (do return some (← called n f x)) := by
  have h : Says s P L v c (called n f x) (fun M u => In M 0 u)
      (fun η u => Agree η (.app (.global key) x) u) := by
    cases n with
    | zero => exact .deep
    | succ n =>
      by_cases pi : ∃ k b A B, settle f.type v c = .ok (.pi k b A B,c)
      · obtain ⟨_,_,_,_,q⟩ := pi
        exact r .head rfl hit q (dom .head hit q)
      unfold called
      split
      · refine (Quiet.settle _).then_ fun a q => ?_
        split
        · rename_i k b A B
          apply False.elim
          apply pi
          refine ⟨k,b,A,B,?_⟩
          change ofE (settleIn v.w.defs c.facts f.type) v c = _
          rw [q]; rfl
        · exact .stop
      · exact .stop
  refine Says.bind h fun u _ _ _ md ku => ?_
  exact .pure md (fun _ e => by cases e; exact ku) fun _ _ p _ e => by cases e; exact p.1

theorem goesOnChecked {t} (m : Made L v c) (kt : In L 0 t)
    (dom : Domains s P L v c t) (calls : CallsAt s P L v c n t) :
    Unfolds s P L v c t (goesOn n t) := by
  induction n generalizing t with
  | zero => exact .deep
  | succ n ih =>

    rw [goesOn.eq_def]
    cases t <;> dsimp only <;> try exact .pure m (fun _ e => by cases e) (fun _ _ _ _ e => by cases e)
    case app f x =>
      have rest := wrap (ih kt.1 (fun p => dom (.app p))
        (fun p e => calls (.app p) (by rw [e]; rfl))) (fun y => y.app x)
        (fun _ w _ l => ⟨l,kt.2.mono w⟩) (fun _ _ h => h.app (.refl _))
      split
      · refine Quiet.get.then_ fun _ eq => ?_
        subst eq
        split
        · rename_i hit
          exact runCall dom hit calls
        · exact rest
      · exact rest
    case elim k i a bs x =>
      exact wrap (ih kt.2.2 (fun p => dom (.elim p))
        (fun p e => calls (.elim p) (by rw [e]; rfl))) (.elim k i a bs ·)
        (fun _ w _ l => ⟨kt.1.mono w,kt.2.1.mono w,l⟩)
        (fun _ _ h => Agree.elim (Alike.all _) h)
    case split x a b =>
      exact wrap (ih kt.1 (fun p => dom (.split p))
        (fun p e => calls (.split p) (by rw [e]; rfl))) (.split · a b)
        (fun _ w _ l => ⟨l,kt.2.1.mono w,kt.2.2.mono w⟩)
        (fun _ _ h => h.split (.refl _))

/-- Only the arguments encountered on this run need checking. In particular
    a failed settlement or a value with no waiting occurrence has no children. -/
def CheckedPath (s : Sig) (v : View) :
    Nat → (SigMap → Prop) → (String → Prop) → Case → Expr → Prop
  | 0,_,_,_,_ => True
  | n+1,P,L,c,t =>
    ∀ u, settleIn v.w.defs c.facts t = .ok u →
      UK3.mentions (c.waiting.map (·.name)).contains u = true →
      Domains s P L v c u ∧ CallsAt s P L v c n u ∧
      (∀ y d M, goesOn n u v c = .ok (some y,d) → Grow L c M d → Made M v d →
        CheckedPath s v n (After s P L v c (fun η => ∀ z, some y = some z → Agree η u z)) M d y)

theorem reachedChecked {t a} (m : Made L v c) (j : Is s (Now s P L v c) L t a)
    (path : CheckedPath s v n P L c t) :
    ValueIs s P L v c a (reached n t) := by
  induction n generalizing P L c t with
  | zero => exact .deep
  | succ n ih =>
    unfold reached
    refine (Quiet.settle _).then_ fun u q => ?_
    have ku := settleIn' (fun k t e => (m.known.defs k t e).2.mono m.plain) m.facts q j.live
    have ju := j.even ku fun θ g =>
      settleSame g.2.right.names.closed g.2.right.defs g.2.facts q
    refine (Quiet.waits _).then_ fun w eq => ?_
    cases w
    · exact ju.value m
    obtain ⟨dom,calls,next⟩ := path u q eq.symm
    refine Says.bindRun (goesOnChecked (n := n) m ku dom calls) fun r M d run gr md kr => ?_
    have st : Stays L (Now s P L v c) M
        (Now s (After s P L v c (fun η => ∀ z, r = some z → Agree η u z)) M v d) :=
      ⟨gr.sub,fun _ h => by
        obtain ⟨_,_,p,g,e⟩ := h.1
        exact ⟨_,⟨p,g⟩,e⟩⟩
    cases r with
    | none => exact (ju.on st).value md
    | some y =>
      exact ih md ((ju.on st).even (kr _ rfl) fun _ p => p.1.1 y rfl)
        (next y d M run gr md)

#print axioms reachedChecked
#print axioms goesOnChecked
end Surface.Reread
