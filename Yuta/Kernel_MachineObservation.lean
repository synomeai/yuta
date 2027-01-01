import Yuta.Kernel_EnvironmentNormalization
import Yuta.Kernel_ValueProjection

namespace Yuta.Metatheory.Observation
open Yuta.Term Yuta.Observation

-- Project a data constructor before evaluating its fields.
def node (d : Env) (go : Expr → E Yuta.Observation.View) (key : String) (j : Nat)
    (xs : List Expr) : E Yuta.Observation.View := do
  let f ← family d key
  let some row := f.rows[j]? | throw "tag"
  unless row.fields.length == xs.length do throw "arity"
  let args := retained ((row.fields.zip xs).map fun (b,x) => ((b.binding key).mode,x))
  return .node key j (← args.mapM go)

def pair (go : Expr → E Yuta.Observation.View) (s x y : Expr) : E Yuta.Observation.View := do
  match s with
  | .sigma b c _ _ => return .pair (← (visible b x ++ visible c y).mapM go)
  | _ => throw "expected first-order data"

-- At a head redex, follow the ordinary evaluator. At a data boundary,
-- only live arguments are submitted for recursive evaluation. When the
-- head is blocked, delegate to the ordinary evaluator for that subtree.
def early (d : Env) : Nat → Nat → Expr → E Yuta.Observation.View
  | 0,_,_ => throw conversionExhausted
  | _+1,0,_ => throw "projection budget"
  | n+1,k+1,t => do
    if let some u := step t then return ← early d n (k+1) u
    match t with
    | .intro key j xs => node d (early d n k) key j xs
    | .pack s x y => pair (early d n k) (← computeAt n s) x y
    | _ => payload d (k+1) (← computeAt (n+1) t)

variable {d : Env} {n k : Nat}

def args (key : String) (fs : List Field) (xs : List Expr) :=
  retained ((fs.zip xs).map fun (b,x) => ((b.binding key).mode,x))

-- Projection can discard fields before evaluation. Its cost need not
-- coincide with the depth of closure evaluation.
private def Matches (d : Env) (t : Expr) :=
  ∃ u, Star t u ∧ Compute.settled u = true ∧
    ∃ b, ∀ n ≥ b, ∀ k, early d n k t = payload d k u

private theorem fields {xs : List Expr} (h : ∀ x ∈ xs, Matches d x) :
    ∃ ys, Compute.Stars xs ys ∧ (ys.map Compute.settled).all id = true ∧
      xs.length = ys.length ∧ ∃ b, ∀ n ≥ b, ∀ k key fs,
        (args key fs xs).mapM (early d n k) = (args key fs ys).mapM (payload d k) := by
  induction xs with
  | nil => exact ⟨[],.nil,rfl,rfl,0,by intros; simp [args,retained]⟩
  | cons x xs ih =>
    obtain ⟨y,p,f,i,e⟩ := h x (by simp)
    obtain ⟨ys,q,g,len,j,r⟩ := ih (fun a m => h a (by simp [m]))
    refine ⟨y::ys,.cons p q,by simp only [List.map_cons,List.all_cons,id_eq,f,g,Bool.and_self],
      congrArg Nat.succ len,max i j,?_⟩
    intro n le k key fs
    cases fs with
    | nil => rfl
    | cons b fs =>
      change (visible (b.binding key).mode x ++ args key fs xs).mapM _ =
        (visible (b.binding key).mode y ++ args key fs ys).mapM _
      cases l : (b.binding key).mode.live <;>
        simp only [visible,l,ite_true,Bool.false_eq_true,ite_false,List.nil_append,
          List.cons_append,List.mapM_cons,e n (by omega),r n (by omega)]

private theorem matchesSN {t} (sn : SN t) : Matches d t := by
  have a := sn.below
  induction a with
  | intro t _ ih =>
    cases red : step t with
    | some u =>
      obtain ⟨v,p,f,b,r⟩ := ih u (.inl (headRed red)) (sn.red (headRed red))
      refine ⟨v,.cons (headPar red) p,f,b+1,?_⟩
      rintro (_|n) le (_|k)
      · omega
      · omega
      · rfl
      · rw [early.eq_def]; simp only [red]; exact r n (by omega) _
    | none =>
      obtain ⟨b,u,done⟩ := Compute.ends sn
      obtain ⟨p,f⟩ := Compute.correct (done b (Nat.le_refl _))
      cases t
      case intro key j xs _ =>
        obtain ⟨ys,q,g,len,i,r⟩ := fields (d := d) (xs := xs)
          (fun x m => ih x (.inr (.intro m)) (sn.child (.intro m)))
        refine ⟨.intro key j ys,q.under _ (fun e => .intro e),
          by simpa only [Compute.settled] using g,i+1,?_⟩
        rintro (_|n) le (_|k)
        · omega
        · omega
        · rfl
        · rw [early.eq_def]
          simp only [step]
          change node d (early d n k) key j xs = node d (payload d k) key j ys
          simp only [node,len]
          congr 1
          funext fam
          split
          · rename_i row _
            have eq := r n (by omega) k key row.fields
            unfold args at eq
            simp only [eq]
          · rfl
      case pack s x y _ =>
        obtain ⟨i,s',hs⟩ := Compute.ends (sn.child .packS)
        obtain ⟨ps,fs⟩ := Compute.correct (hs i (Nat.le_refl _))
        obtain ⟨x',px,fx,j,ex⟩ := ih x (.inr .packL) (sn.child .packL)
        obtain ⟨y',py,fy,l,ey⟩ := ih y (.inr .packR) (sn.child .packR)
        refine ⟨.pack s' x' y',Compute.starPack ps px py,by simp [Compute.settled,fs,fx,fy],i+j+l+1,?_⟩
        rintro (_|n) le (_|k)
        · omega
        · omega
        · rfl
        · rw [early.eq_def]
          simp only [step,hs n (by omega)]
          change pair (early d n k) s' x y = payload d (k+1) (.pack s' x' y')
          cases s' <;> simp only [payload,pair] <;> try rfl
          case sigma b c _ _ =>
            cases eb : b.live <;> cases ec : c.live <;>
              simp only [visible,eb,ec,ite_true,Bool.false_eq_true,ite_false,
                List.nil_append,List.cons_append,List.mapM_cons,List.mapM_nil,ex n (by omega),ey n (by omega)]
      all_goals
        refine ⟨u,p,f,b+1,?_⟩
        rintro (_|n) le (_|k)
        · omega
        · omega
        · rfl
        · rw [early.eq_def]; simp only [red,done (n+1) (by omega)]; rfl

theorem earlyEq {t u} (sn : SN t) (path : Star t u) (nf : normal u = true) (d : Env) :
    ∃ b, ∀ n ≥ b, ∀ k, early d n k t = payload d k u := by
  obtain ⟨v,q,f,h⟩ := matchesSN (d := d) sn
  obtain ⟨z,l,r⟩ := confluence path q
  rw [(l.stable nf).trans (Compute.starSettled r f).symm]
  exact h

theorem replayEq {a t} (r : Replay d a t) :
    ∃ b, ∀ n ≥ b, ∀ k, early d n k (expanded d t) = payload d k r.term :=
  earlyEq (checkedStrong r.original).1 r.reached r.stable d

theorem observed {a t v} (ok : observe d a t n = .ok v) :
    ∃ b, early d b n (expanded d t) = .ok v := by
  unfold observe at ok
  rw [bindOK] at ok
  obtain ⟨r,_,h⟩ := ok
  obtain ⟨b,p⟩ := replayEq r.toReplay
  exact ⟨b,(p b (Nat.le_refl _) n).trans h⟩

#print axioms earlyEq
#print axioms observed
end Yuta.Metatheory.Observation
