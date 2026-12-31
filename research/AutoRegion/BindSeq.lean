import Yuta.Ownership.JointOwnership
namespace AutoRegion.Joint
open Yuta.Term Yuta.Admission Surface.Machine
open Research.Ownership (Valid Rights)
variable {D : Fams} {is : List Item} {r : List Bool} {g : List Value} {ps : List Ptr}
  {h : Store} {m : Research.Ownership.Heap} {a f : Rights} {t u : Expr} {it : Item}

theorem loadedNext {v : Value} (ld : Loaded D is r g) (e : it.body = some t)
    (hv : Holds D true v ((scope is).at_ t)) :
    Loaded D (it::is) (true::r) (v::g) := by
  have eq : (scope (it::is)).sub = Yuta.Metatheory.Sub.put (scope is).sub ((scope is).at_ t) := by
    simp [scope,Scope.add,e,Scope.put]
  constructor
  · simp [ld.size]
  · intro i x hx
    rw [eq]
    cases i with
    | zero => cases hx; exact hv.loose
    | succ i => exact ld.loose i x hx
  · intro i j x hj l d hx
    rw [eq]
    cases i with
    | zero => cases hx; exact hv
    | succ i => exact ld.full i j x hj l (by simpa using d) hx

def codeOf (q : Issued D (scope is) t) := q.output.code (is.map (·.mode.live))

inductive BindSeq (D : Fams) : List Item → List Bool → Expr → Type where
  | done {is : List Item} {r : List Bool} {t : Expr} (q : Issued D (scope is) t)
      (ask : ∀ i, Reads t i → r.getD i false = true) :
      BindSeq D is r ((scope is).at_ t)
  | bind {is : List Item} {r : List Bool} {t : Expr} {it : Item} {u : Expr} (q : Issued D (scope is) t)
      (ask : ∀ i, Reads t i → r.getD i false = true)
      (ok : ItemOK D (scope is) it) (e : it.body = some t)
      (rest : BindSeq D (it::is) (true::r) u) : BindSeq D is r u

def BindSeq.exec (n : Nat) : ∀ {is r u}, BindSeq D is r u → List Ptr → Store → E (Ptr × Store)
  | _,_,_,.done q _, ps, h => run n ps (codeOf q) h
  | _,_,_,.bind q _ _ _ rest, ps, h => do
    let (p,s) ← run n ps (codeOf q) h
    rest.exec n (p::ps) s

theorem betaNext (e : it.body = some t) (x : Expr) :
    (scope (it::is)).at_ x =
    subst [(scope is).at_ t] (place (Yuta.Metatheory.up (scope is).sub) x) := by
  rw [betaPlace]
  simp [scope,Scope.add,e,Scope.put,Scope.at_]

theorem logical (T : Table D) (B : Built D is) (W : Whole is) (L : Loaded D is r g)
    (q : Issued D (scope is) t) (ask : ∀ i, Reads t i → r.getD i false = true) :
    Runs (fun n => evalAt n g (codeOf q)) (fun x => Holds D true x ((scope is).at_ t)) := by
  exact Surface.Machine.evalRuns (R := Surface.Machine.reference) T B W L q.typed
    q.admit ask (fun i b e d => fitsLive (u := fun _ => q.cost.den i) (q.budget i ⟨b,.univ 0⟩
      (by simp only [Scope.frame,namesOf,List.getElem?_map,e,Option.map_some])) d) (q.output.emits _)

theorem composed (T : Table D) (B : Built D is) (W : Whole is) (L : Loaded D is r g)
    (c : BindSeq D is r u) :
    ∃ v, Holds D true v u ∧ ∃ n, ∀ k ≥ n,
      ∀ {ps h m a f}, Many h g ps → Closed h → Backed h m → Valid m a f →
      ∃ p s z b, c.exec k ps h = .ok (p,s) ∧ Rep s v p ∧ Grows h s ∧
        Transition h m a s z b ∧ Valid z b f ∧
        (∀ i j, f i = some j → z i = m i ∧ s[i]? = h[i]?) := by
  induction c generalizing g with
  | done q ask =>
    obtain ⟨v,hv,n,ev⟩ := logical T B W L q ask
    refine ⟨v,hv,n,?_⟩
    intro k hk ps h m a f env cl back val
    obtain ⟨p,s,z,b,eq,rp,tr,grow,_⟩ := (realize env cl back val (ev k hk)).transition cl
    obtain ⟨ok,fr⟩ := tr.frame back val
    exact ⟨p,s,z,b,eq,rp,grow,tr,ok,fun i j e => ⟨(fr i j e).1,(fr i j e).2.1⟩⟩
  | @bind is r t it u q ask good e rest ih =>
    obtain ⟨v,hv,n,ev⟩ := logical T B W L q ask
    have w : Whole (it::is) := by
      intro i hi
      rcases List.mem_cons.mp hi with rfl | hi
      · simp [e]
      · exact W i hi
    obtain ⟨x,hx,l,go⟩ := ih (.cons B good) w (loadedNext L e hv)
    refine ⟨x,hx,max n l,?_⟩
    intro k hk ps h m a f env cl back val
    obtain ⟨p,s,z,b,eq,rp,tr,grow,_⟩ := (realize env cl back val (ev k (Nat.le_trans (Nat.le_max_left _ _) hk))).transition cl
    obtain ⟨y,o,j,d,ans,rep,more,step,ok,_⟩ := go k (Nat.le_trans (Nat.le_max_right _ _) hk)
      (.cons rp (env.keep grow)) tr.closed tr.backed (tr.frame back val).1
    have total := tr.trans step val
    have fr := (total.frame back val).2
    refine ⟨y,o,j,d,?_,rep,grow.trans more,total,ok,fun i a e => ⟨(fr i a e).1,(fr i a e).2.1⟩⟩
    rw [BindSeq.exec,eq]
    exact ans

open Research.Ownership (empty noneHeld initial)
theorem start (T : Table D) (c : BindSeq D [] r u) :
    ∃ v, Holds D true v u ∧ ∃ n, ∀ k ≥ n,
    ∃ p s z b, c.exec k [] #[] = .ok (p,s) ∧ Rep s v p ∧ Closed s ∧
      Transition #[] empty noneHeld s z b ∧ Valid z b noneHeld := by
  have L : Loaded D [] r [] := ⟨rfl,by simp,by simp⟩
  obtain ⟨v,hv,n,go⟩ := composed T .nil (by simp [Whole]) L c
  refine ⟨v,hv,n,?_⟩
  intro k hk
  obtain ⟨p,s,z,b,eq,rep,_,step,val,_⟩ := go k hk (h := #[]) .nil (by intro i x e; simp at e)
    (by simp [Backed,BackedSize,empty]) initial
  exact ⟨p,s,z,b,eq,rep,step.closed,step,val⟩

def bitC : Code := .node "B" 1 []
def twiceC (c : Code) : Code := .pair true true c c
def sharedC : E (Ptr × Store) := do
  let (p,h) ← run 4 [] bitC #[]
  run 4 [p] (twiceC (.slot 0)) h
def inlineC := run 4 [] (twiceC bitC) #[]
def sz : E (Ptr × Store) → Nat
  | .ok (_,h) => h.size
  | _ => 0
theorem cost_diff : sz sharedC = 2 ∧ sz inlineC = 3 := by constructor <;> rfl
theorem val_same :
    (do let x ← evalAt 4 [] bitC; evalAt 4 [x] (twiceC (.slot 0))) =
    evalAt 4 [] (twiceC bitC) := by rfl
#print axioms start
#print axioms betaNext
#print axioms composed
#print axioms val_same
#print axioms cost_diff
end AutoRegion.Joint
