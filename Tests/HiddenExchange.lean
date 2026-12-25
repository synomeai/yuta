import research.UK3.Interchange

/-! The interchange theorem at work. `S` is hidden, with a start, a step and a
test. One side counts modulo 2, the other modulo 4. "Same parity" is kept by
all three, so every checked client gets one answer. -/
namespace Tests.HiddenExchange
open UK2 UK2.Expr UK3 UK3.Many YutaUsage

abbrev many : Mode := .pass .reuse
abbrev S := fam "S" []
abbrev B := fam "B" []
def tag (k : String) (j : Nat) := intro k j []
def cases_ (k : String) (n : Nat) (ty : Expr) (arms : List Expr) : Expr :=
  .lam .many many (fam k []) (elim k (List.replicate n []) (.lam .many .index (fam k []) ty) arms (.var 0))

def env : Env where
  families := [("S",true,⟨[],[]⟩),("Q",true,⟨[],List.replicate 4 ⟨[],[]⟩⟩),("B",true,⟨[],List.replicate 2 ⟨[],[]⟩⟩)]
  data := ["S","Q","B"]
  globals := [⟨"test",⟨many,.pi .many many S B⟩,.external⟩,⟨"step",⟨many,.pi .many many S S⟩,.external⟩,
    ⟨"start",⟨many,S⟩,.external⟩]

/-- `false` counts modulo 2 and `true` modulo 4. -/
def key (i : Bool) : String := if i then "Q" else "B"
def code : Bool → String → Expr
  | false,"start" => tag "B" 0
  | false,"step" => cases_ "B" 2 B [tag "B" 1,tag "B" 0]
  | false,"test" => .lam .many many B (.var 0)
  | true,"start" => tag "Q" 0
  | true,"step" => cases_ "Q" 4 (fam "Q" []) [tag "Q" 1,tag "Q" 2,tag "Q" 3,tag "Q" 0]
  | true,"test" => cases_ "Q" 4 B [tag "B" 0,tag "B" 1,tag "B" 0,tag "B" 1]
  | _,k => .global k

def fill (i : Bool) : SigMap := ⟨fun k => if k = "S" then key i else k,code i⟩

theorem closed (i : Bool) : (fill i).Closed := by
  intro k s
  simp only [fill]
  unfold code
  split <;> simp [tag,cases_,UK3.up,List.replicate]

instance : Sides Bool := sides fill closed fun _ => false
instance : Inhabited Bool := ⟨false⟩

/-- The value `m` on both sides. -/
def at_ (m : Nat) : Tup Bool := fun i => tag (key i) (if i then m else m % 2)
def Parity : Rel Bool := fun t => ∃ m < 4, Same t (at_ m)

def given : Given Bool := {family := fun k => if k = "S" then some fun _ => Parity else none}

theorem good : given.Good where
  family := by
    intro k D h
    simp only [given] at h
    split at h <;> cases h
    exact ⟨fun _ _ _ j ⟨m,l,h⟩ => ⟨m,l,j.symm.trans h⟩,fun _ => rfl⟩
  constant := by intro k D h; cases h

theorem hides : Hides given env.families := by
  intro k b f m
  simp only [env,List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at m
  rcases m with ⟨rfl,_,rfl⟩ | ⟨rfl,_,rfl⟩ | ⟨rfl,_,rfl⟩ <;> exact ⟨by decide,by decide⟩

theorem codeOf (i : Bool) (k : String) : Sides.code i k = erase (code i k) := rfl

/-- What an operation gives on a constructor, on both sides. -/
theorem steps {m} (h : m < 4) :
    Same (fun i => .app (.global "step") (at_ m i)) (at_ ((m+1) % 4)) ∧
    Same (fun i => .app (.global "test") (at_ m i)) fun _ => tag "B" (m % 2) := by
  have : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by omega
  constructor <;> intro i <;> cases i <;> rcases this with rfl | rfl | rfl | rfl <;>
    simp only [bare,codeOf,code,erase,cases_,at_,key,tag,List.replicate,List.map_cons,List.map_nil] <;>
    refine Star.join (Compute.star (n := 8) ?_) <;> rfl

theorem ground : Grounded env (model given env.families) := by
  have good := modelGood good env.families
  have hs : Means (model given env.families) (fun _ : Bool => S) Parity := .fam (xs := []) trivial .nil
  have hb : Means (model given env.families) (fun _ : Bool => B) ((model given env.families).data "B" []) :=
    .fam (xs := []) trivial .nil
  have bit : ∀ j < 2, (model given env.families).data "B" [] fun _ : Bool => tag "B" j := by
    intro j h
    refine Data.fold ⟨j,⟨[],[]⟩,[],?_,.refl _,.refl _,.nil⟩
    have : j = 0 ∨ j = 1 := by omega
    rcases this with rfl | rfl <;> rfl
  intro a i m
  simp only [env,List.zipIdx_cons,List.zipIdx_nil,List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at m
  rcases m with ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩
  · refine ⟨_,.pi (fun _ Q => Q = _) hs (fun _ _ => ⟨_,rfl⟩) fun _ _ h => h ▸ .step (.eq fun _ => by simp [UK2.subst,mapVars]) hb,?_⟩
    rintro x ⟨m,l,h⟩ _ rfl
    exact good.data _ _ (((Same.refl _).app h).trans (steps l).2).symm (bit _ (Nat.mod_lt _ (by decide)))
  · refine ⟨_,.pi (fun _ Q => Q = _) hs (fun _ _ => ⟨_,rfl⟩) fun _ _ h => h ▸ .step (.eq fun _ => by simp [UK2.subst,mapVars]) hs,?_⟩
    rintro x ⟨m,l,h⟩ _ rfl
    exact ⟨_,Nat.mod_lt _ (by decide),((Same.refl _).app h).trans (steps l).1⟩
  · refine ⟨_,hs,0,by decide,fun i => ?_⟩
    cases i <;> simp only [bare,codeOf,code,erase,at_,key,tag,List.map_nil] <;> exact .refl _

/-- Every checked client of `S` that answers with a `B` has one answer. -/
theorem oneAnswer {t} (ok : env.audit false = .ok ()) (j : Judges env [] t B)
    (av : avoids given.hides t = true) : ∃ v, Datum (fun k => !given.hides k) v ∧
      (∀ i, Join (erase ((fill i).act t)) v) ∧ ∀ i w ok, Datum ok w → Star ((fill i).act t) w → w = v := by
  refine interchange fill closed (fun _ => false) ?_ good ok hides ground ?_ j av (by decide)
  · intro i k _
    simp only [SigMap.types,Bool.false_eq_true,ite_false]
    show SigMap.act _ (erase (code i k)) = erase (code i k)
    unfold code
    split <;> simp [erase,bare,SigMap.act,tag,cases_,fill,key,List.replicate]
  · intro i k h
    simp only [given,Given.hides] at h
    split at h <;> simp_all [fill]

/-- The premises hold: the signature passes its audit and a client checks. -/
def client : Expr := .app (.global "test") (.app (.global "step") (.app (.global "step") (.app (.global "step") (.global "start"))))

def main : IO Unit := do
  unless env.audit false matches .ok () do throw <| .userError "audit"
  let .ok p := infer env 100 true [] client | throw <| .userError "client"
  unless p.ty == B && avoids given.hides client do throw <| .userError "type"
  for i in [false,true] do
    unless compute ((fill i).act client) matches .ok (.intro "B" 1 []) do throw <| .userError "answer"
  IO.println "one answer on both sides"

#print axioms oneAnswer
#eval main
end Tests.HiddenExchange
