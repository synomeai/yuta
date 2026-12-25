import research.B52.Schema

/- Generalize Elim.realizes and GeneratedRows.computes to a schedule per row.
   The VM instruction set and the branch checker are unchanged. -/
namespace B52
open YutaCore YutaUsage YutaRun Direct Direct.Elim Meaning
variable {d : Decl} {ds : List Decl} {t : Task d ds} {p : Policy d}

def feed (f : Value → E Value) : List Op → List Value → List Value → E (List Value)
  | [],[],g => .ok g
  | o::os,x::xs,g => do
    if !live x then throw "absent field"
    if o = .down then feed f os xs ((← f x)::.absent::g)
    else feed f os xs (x::g)
  | _,_,_ => .error "field count"

def execute (tab : Checked t p) : Nat → Value → E Value
  | 0,_ => .error "depth"
  | n+1,v => do
    let (j,xs) ← unpack d v
    let g ← feed (execute tab n) (plan p j) xs (frame (d::ds))
    eval (n+1) g (tab j).code

theorem compute (tab : Checked t p) (j : Tag d) (xs : List Value)
    (len : xs.length = (row d j).length) (n : Nat) :
    execute tab (n+1) (node d j xs) =
      (feed (execute tab n) (plan p j) xs (frame (d::ds))).bind
        (fun g => eval (n+1) g (tab j).code) := by
  rw [execute,unpackNode j xs len]; rfl

-- R is available as an induction hypothesis only at a selected child.
inductive Arrange (R : Value → Value → Prop) :
    List Op → List Value → List Value → List Value → Prop where
  | nil : Arrange R [] [] g g
  | pass : o ≠ .down → Arrange R os xs (v::g) out → Arrange R (o::os) (v::xs) g out
  | child : R v r → Arrange R os xs (r::.absent::g) out →
      Arrange R (.down::os) (v::xs) g out

private theorem layout (f : Nat → Value → E Value) (R : Value → Value → Prop)
    (os : List Op) (xs g : List Value) (len : xs.length = os.length)
    (on : ∀ b v, (b,v) ∈ (os.map Op.field).zip xs → live v = true)
    (ih : ∀ v, (.child,v) ∈ (os.map Op.field).zip xs → ∃ r, R v r ∧ Eventually (fun n => f n v) r) :
    ∃ out, Arrange R os xs g out ∧ Eventually (fun n => feed (f n) os xs g) out := by
  induction os generalizing xs g with
  | nil =>
    simp at len; subst xs
    exact ⟨_,.nil,0,fun _ _ => rfl⟩
  | cons o os step =>
    cases xs with
    | nil => contradiction
    | cons v xs =>
      have l := on o.field v (.head _)
      have next := fun g => step xs g (Nat.succ.inj len) (fun _ _ h => on _ _ (.tail _ h))
        (fun _ h => ih _ (.tail _ h))
      by_cases h : o = .down
      · subst o
        obtain ⟨r,ok,n,en⟩ := ih v (.head _)
        obtain ⟨out,q,m,em⟩ := next (r::.absent::g)
        refine ⟨out,.child ok q,n+m,fun i hi => ?_⟩
        specialize en i (by omega)
        specialize em i (by omega)
        simp [feed,l,en,bind,Except.bind,em]
      · obtain ⟨out,q,n,en⟩ := next (v::g)
        refine ⟨out,.pass h q,n,fun i hi => ?_⟩
        simp [feed,l,h,en i hi]

def Obligation (tab : Checked t p) (P : Value → Prop) (R : Value → Value → Prop) :=
  ∀ j xs g, Built d P (node d j xs) →
    Arrange R (plan p j) xs (frame (d::ds)) g →
    ∃ y, Runs g (tab j).code y ∧ R (node d j xs) y

theorem inductionRule {tab : Checked t p} {P R} (law : Obligation tab P R)
    {x} (ok : Built d P x) : ∃ y, R x y ∧ Eventually (fun n => execute tab n x) y := by
  induction ok with
  | make j xs len payload kids ih =>
    have eq := original p j
    have l := congrArg List.length eq
    rw [List.length_map] at l
    obtain ⟨g,arr,n,en⟩ := layout (execute tab) R (plan p j) xs (frame (d::ds))
      (len.trans l.symm)
      (by rw [eq]; intro b v h; cases b with
          | param => exact (payload v h).2
          | child => exact (kids v h).liveValue) (by rw [eq]; exact ih)
    obtain ⟨y,ev,post⟩ := law j xs g (.make j xs len payload kids) arr
    obtain ⟨m,em⟩ := ev.eventually
    refine ⟨y,post,n+m+1,fun k hk => ?_⟩
    cases k with
    | zero => omega
    | succ k =>
      dsimp only at en ⊢
      rw [compute tab j xs len k,en k (by omega)]
      exact em _ (by omega)

private theorem saved {g out : List Value} {os : List Op} {xs : List Value}
    (arr : Arrange Eq os xs g out)
    (on : ∀ b x, (b,x) ∈ (os.map Op.field).zip xs → live x = true) :
    Arguments out (slots os) xs ∧ ∀ i, out[widthOf os + i]? = g[i]? := by
  induction arr with
  | nil => exact ⟨.nil,by simp [widthOf]⟩
  | @pass o _ _ v _ _ legal _ ih =>
    have lv := on o.field v (.head _)
    have gap : o.gap = 1 := by cases o <;> first | rfl | contradiction
    obtain ⟨args,idx⟩ := ih (fun _ _ h => on _ _ (.tail _ h))
    rw [slots,widthOf,gap]
    refine ⟨.cons (.slot (idx 0) lv) lv args,fun i => ?_⟩
    rw [Nat.add_assoc,idx,Nat.add_comm 1]; rfl
  | @child v _ _ _ _ _ eq _ ih =>
    cases eq
    have lv := on .child v (.head _)
    obtain ⟨args,idx⟩ := ih (fun _ _ h => on _ _ (.tail _ h))
    rw [slots,widthOf,Op.gap]
    refine ⟨.cons (.slot (idx 0) lv) lv args,fun i => ?_⟩
    rw [Nat.add_assoc,idx,Nat.add_comm 2]; rfl

def Matches (tab : Checked t p) := ∀ j, (tab j).code = expected p j
instance (tab : Checked t p) : Decidable (Matches tab) := by unfold Matches; infer_instance

theorem localProof {tab : Checked t p} (h : Matches tab) (P : Value → Prop) :
    Obligation tab P Eq := by
  intro j xs out built arr
  have facts : xs.length = (row d j).length ∧
      ∀ b x, (b,x) ∈ (row d j).zip xs → live x = true := by
    generalize eq : node d j xs = v at built
    cases built with
    | make i ys len pay kids =>
      obtain ⟨rfl,rfl⟩ := injective eq
      refine ⟨len,?_⟩
      intro b x h
      cases b with
      | param => exact (pay x h).2
      | child => exact (kids x h).liveValue
  obtain ⟨args,idx⟩ := saved arr (by rw [original]; exact facts.2)
  rw [h]
  refine ⟨_,?_,rfl⟩
  refine construct (j := j) (f := .slot (widthOf (plan p j) + j.val)) ?_ args facts.1
  have found := installed d ds j
  cases found with
  | slot eq l => exact .slot ((idx j.val).trans eq) l

structure Certificate (t : Task d ds) (p : Policy d) where
  tab : Checked t p
  matchesCode : Matches tab

def generate (fuel : Nat) (t : Task d ds) (p : Policy d) : E (Certificate t p) := do
  let tab ← B52.prepare fuel t p (rebuild t p)
  if h : Matches tab then return ⟨tab,h⟩
  throw "branch layout"

theorem Certificate.correct (c : Certificate t p) {P x} (hx : Built d P x) :
    Eventually (fun n => execute c.tab n x) x := by
  obtain ⟨_,rfl,r⟩ := inductionRule (localProof c.matchesCode P) hx
  exact r
end B52
