import research.B53.Examples

namespace B53.Certificate
open YutaRun.Direct (Field Tag row)
open B52 (Op)

-- Receiver checks the original fields and the requested choice independently.
-- No sender-provided binder types, offsets, usage or code are authoritative.
def agrees (p : Nat → Bool) : List Op → Bool
  | [] => true
  | o::os => (match o with
    | .payload => true
    | .keep => !p 0
    | .down => p 0) && agrees (p ∘ Nat.succ) os

def validRow (p : Nat → Bool) (fs : List Field) (os : List Op) :=
  os.map Op.field == fs && agrees p os

theorem uniqueRow (p : Nat → Bool) (fs : List Field) (os : List Op) :
    validRow p fs os = true ↔ os = B52.schedule p fs := by
  induction fs generalizing os p with
  | nil => cases os <;> simp [validRow,agrees,B52.schedule]
  | cons f fs ih =>
    cases os with
    | nil => simp [validRow,agrees,B52.schedule]
    | cons o os =>
      have h := ih (p ∘ Nat.succ) os
      simp [validRow] at h
      cases f <;> cases o <;> cases hp : p 0 <;>
        simp [validRow,agrees,B52.Op.field,hp,B52.schedule,h]

abbrev Raw (k : Key) := Tag k.decl → List Op
def Valid (k : Key) (p : Routes) (a : Raw k) :=
  ∀ j, validRow (policy k p j) (row k.decl j) (a j) = true
instance (k : Key) (p : Routes) (a : Raw k) : Decidable (Valid k p a) := by
  unfold Valid; infer_instance

abbrev Plan (k : Key) (p : Routes) := {a : Raw k // Valid k p a}
def receive (k : Key) (p : Routes) (a : Raw k) : E (Plan k p) :=
  if h : Valid k p a then .ok ⟨a,h⟩ else .error "bad plan"

variable {k : Key} {p : Routes}
theorem exactPlan (a : Raw k) : Valid k p a ↔ a = ops k p := by
  unfold Valid
  simp only [uniqueRow]
  exact funext_iff.symm

def build (k : Key) (p : Routes) : Plan k p := ⟨ops k p,(exactPlan _).mpr rfl⟩
theorem unique (a b : Plan k p) : a = b :=
  Subtype.ext (((exactPlan _).mp a.property).trans ((exactPlan _).mp b.property).symm)

def routes (a : Plan k p) : Routes := List.ofFn fun j => bits (a.val j)
theorem normalized (a : Plan k p) : routes a = canonical k p := by
  unfold routes
  rw [(exactPlan _).mp a.property]
  rfl

theorem recovered (a : Plan k p) (j : Tag k.decl) : ops k (routes a) j = a.val j := by
  rw [normalized,canonical_ops,(exactPlan _).mp a.property]

-- An arbitrary accepted plan yields exactly the receiver's normalized term,
-- including all branches, even when the subject is a variable.
def instantiate (a : Plan k p) (M : Term n) (bs : Tag k.decl → Term n) (x : Term n) :=
  Term.elim k (routes a) M bs x

theorem checked (a : Plan k p) (ds : List YutaRun.Direct.Decl) (g : Scope n)
    (M : Term n) (bs : Tag k.decl → Term n) (x : Term n) (live : Bool) :
    infer ds live g (instantiate a M bs x) =
      infer ds live g (.elim k (canonical k p) M bs x) := by
  rw [instantiate,normalized]

theorem computation (a : Plan k p) (j : Tag k.decl) (M : Term n)
    (bs : Tag k.decl → Term n) (xs : Pos k j → Term n) :
    step k (routes a) j M bs xs = step k (canonical k p) j M bs xs := by
  rw [normalized]

def modes : Term n → List YutaUsage.Mode
  | .pi _ b _ B => b :: modes B
  | _ => []
def binders (o : Op) : List YutaUsage.Mode :=
  if o == .down then [.index,lin] else [lin]

theorem renModes (t : Term n) (r : Ren n m) : modes (ren r t) = modes t := by
  induction t generalizing m <;> simp_all [ren,modes]

theorem method (k : Key) (p : Routes) (j : Tag k.decl) (M : Term n)
    (v : Pos k j → Term n) (is : List (Pos k j)) :
    modes (telescope k p j M v is) = is.flatMap fun i => binders (route k p j i) := by
  induction is generalizing n with
  | nil => rfl
  | cons i is ih =>
    simp only [telescope,List.flatMap_cons]
    split <;> rename_i e <;> simp only [modes,wk,renModes,ih,binders,e,ite_true,List.cons_append,List.nil_append] <;> rfl

def spine : Term n → Nat
  | .app f _ => spine f + 1
  | _ => 0

theorem args (k : Key) (p : Routes) (j : Tag k.decl) (M : Term n)
    (bs : Tag k.decl → Term n) (xs : Pos k j → Term n) (f : Term n) (is : List (Pos k j)) :
    spine (feed k p j M bs xs f is) =
      spine f + (is.flatMap fun i => binders (route k p j i)).length := by
  induction is generalizing f with
  | nil => simp [feed]
  | cons i is ih =>
    simp only [feed,ih,List.flatMap_cons,binders]
    split <;> simp [spine] <;> omega

theorem projection (o : Op) (x y : α) :
    (binders o).map YutaUsage.Mode.live = deliver o false true true ∧
    (deliver o x x y).length = (binders o).length := by cases o <;> exact ⟨rfl,rfl⟩
end B53.Certificate

namespace B53.Certificate
open Examples
open YutaRun.Direct (Tag)
-- Arity in the generated method equals the number of syntactic applications
-- added by the actual logical step. No assumption that the arm is a lambda.
theorem arity (k : Key) (p : Routes) (j : Tag k.decl) (M : Term n)
    (bs : Tag k.decl → Term n) (xs : Pos k j → Term n) :
    spine (step k p j M bs xs) = spine (bs j) + (modes (methodTy k p M j)).length := by
  rw [step,methodTy,args,method]

def rows : Nat → List (List B52.Op)
  | 0 => [[]]
  | n+1 => [B52.Op.payload,.keep,.down].flatMap fun o => (rows n).map (o :: ·)

def test : E Unit := do
  let ds := (← B52.Examples.read B52.Examples.src).map (·.decl)
  let [_,_,_,d] := ds | throw "shape"
  let k : Key := ⟨3,d⟩
  let v ← node k 4 [← node k 0 [],zero,← node k 0 [],num 1,← node k 0 []]
  for m in List.range 64 do
    let p := maskFor k m
    let mut accepted := 0
    for os in rows 5 do
      let raw : Raw k := fun j => if j.val == 4 then os else ops k p j
      if let .ok a := receive k p raw then
        accepted := accepted + 1
        let t := Term.app (← rawRebuild k (routes a)) v
        expect ds t (.ref k) v
    unless accepted == 1 do throw "ambiguity"
    if (receive k p (ops k (maskFor k ((m+1)%64)))).isOk then throw "wrong policy"
  let left : Routes := [[],[true,false]]
  let right : Routes := [[],[false,true]]
  let j : Tag T.decl := Tests.Direct.fork
  let a := ops T left j
  let b := ops T right j
  unless a.map B52.Op.field == b.map B52.Op.field && B52.widthOf a == B52.widthOf b &&
      B52.calls a == B52.calls b && !(receive T left (ops T right)).isOk do throw "summary"
  unless !(receive T left (fun _ => [])).isOk do throw "missing"
  unless !(receive T left (fun i => ops T left i ++ [.keep])).isOk do throw "extra"
#eval test
#guard test.isOk
end B53.Certificate
