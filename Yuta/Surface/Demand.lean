import Yuta.Surface.Runs
import Yuta.Kernel.UK2.Sharing
import Std.Data.TreeSet.Lemmas

namespace Surface.Machine
open UK2 UK25
open UK3 (Sub up)
open UK2.Shared

abbrev demanded (t : Expr) := (free t).headD false
abbrev Demands := Shared.Table (β := fun _ => Bool) demanded

/-- Levels are signed so even open terms need no outer context. Only keys
at or below d are observable at depth d, so leaving a binder costs nothing. -/
private abbrev Levels := Std.TreeSet Int
private def bit (s : Levels) (d : Int) (i : Nat) := s.contains (d - i)
private def push (s : Levels) (d : Int) (b : Bool) : Levels :=
  if b then s.insert d else s.erase d

private theorem bit_push (s : Levels) (d : Int) (b : Bool) (i : Nat) :
    bit (push s (d+1) b) (d+1) i = match i with
      | 0 => b
      | j+1 => bit s d j := by
  cases i <;> cases b <;>
    simp [bit,push,Std.TreeSet.contains_insert,Std.TreeSet.contains_erase]
  all_goals simp [show ∀ j : Nat, d+1-(↑j+1) = d-↑j by intro; omega,
    show ∀ j : Nat, d+1 ≠ d-↑j by intro; omega]

private def levels : List Bool → Int → Levels
  | [],_ => ∅
  | b::bs,d => push (levels bs (d-1)) d b

private theorem bit_levels (bs : List Bool) (d : Int) (i : Nat) :
    bit (levels bs d) d i = bs.getD i false := by
  induction bs generalizing d i with
  | nil => simp [levels,bit]
  | cons b bs ih =>
    rw [levels,show push (levels bs (d-1)) d b = push (levels bs (d-1)) (d-1+1) b by simp]
    conv => lhs; arg 2; rw [← Int.sub_add_cancel d 1]
    rw [bit_push]
    cases i <;> simp [ih]

private abbrev Summary (d : Int) (t : Expr) :=
  {s : Levels // ∀ i, bit s d i = (free t).getD i false}

private def demandOf {d : Int} (t : Expr) (scan : StateM Demands (Summary d t)) :
    StateM Demands (Result (demanded t)) :=
  memo (f := demanded) t 0 t exprEq do
    let r ← scan
    return ⟨bit r.val d 0,by rw [r.property, demanded, headAt]⟩

private theorem bit_join (x y : Levels) (d : Int) (i : Nat) :
    bit (x ∪ y) d i = (bit x d i || bit y d i) := Std.TreeSet.contains_union

private theorem bit_var (j : Nat) (d : Int) (i : Nat) :
    bit ((∅ : Levels).insert (d-j)) d i = (free (.var j)).getD i false := by
  apply Bool.eq_iff_iff.mpr
  change _ ↔ Reads (.var j) i
  rw [readsVar]
  simp [bit,Std.TreeSet.contains_insert] <;> omega

/-- Each body contributes its level set to its parent. Save just the bit
needed by both generators, before leaving a directly applied binder. -/
private def collectFree : Nat → (d : Int) → (t : Expr) → StateM Demands (Summary d t)
  | 0,d,t => pure ⟨levels (free t) d,bit_levels _ _⟩
  | n+1,d,t =>
    let visit := fun k x => Subtype.val <$> collectFree n k x
    let many := fun xs : List Expr => do
      return (← xs.mapM (visit d)).foldr (· ∪ ·) (∅ : Levels)
    let walk : StateM Demands Levels := do
      match t with
      | .var i => return (∅ : Levels).insert (d-i)
      | .global _ | .univ _ => return ∅
      | .lam _ _ a t | .pi _ _ a t | .sigma _ _ a t => return (← visit d a) ∪ (← visit (d+1) t)
      | .app (.lam _ _ _ b) x =>
        let r ← collectFree n (d+1) b
        let used ← demandOf b (pure r)
        if used.val then return (← visit d x) ∪ r.val else return r.val
      | .app f x => return (← visit d f) ∪ (← visit d x)
      | .pack a x y => return (← visit d a) ∪ ((← visit d x) ∪ (← visit d y))
      | .split x m t => return (← visit d x) ∪ ((← visit (d+1) m) ∪ (← visit (d+1+1) t))
      | .fam _ xs | .intro _ _ xs => many xs
      | .elim _ _ m bs x => return (← visit d x) ∪ ((← visit d m) ∪ (← many bs))
    have ok (i) : bit (value walk) d i = (free t).getD i false := by
      have read (k x j) : bit (value (visit k x)) k j = (free x).getD j false :=
        (value (collectFree n k x)).property j
      have all (xs : List Expr) : bit (value (many xs)) d i = (freeAll xs).getD i false := by
        simp only [many,valBind,valPure,valList]
        induction xs <;> simp only [List.map,List.foldr,freeAll,bit_join,eitherAt, *]
        simp [bit]
      have shift (s : Levels) (k : Int) (j : Nat) : bit s k j = bit s (k+1) (j+1) := by
        unfold bit; congr 1; omega
      have one (x) : bit (value (visit (d+1) x)) d i = (free x).getD (i+1) false := by rw [shift,read]
      have two (x) : bit (value (visit (d+1+1) x)) d i = (free x).getD (i+1+1) false := by
        rw [shift,shift _ (d+1),read]
      have body (x) : bit (value (collectFree n (d+1) x)).val d i = (free x).getD (i+1) false := one x
      have empty : bit ∅ d i = [].getD i false := by simp [bit]
      unfold walk
      cases t
      case' app f x => cases f
      all_goals simp only [valBind,valPure,resultEq,demanded,bit_join,read,one,two,all,empty,bit_var,
        free,eitherAt,tailAt]
      split <;> simp only [valBind,valPure,bit_join,read,body,eitherAt,tailAt]
    fun s =>
      let v := walk s
      (⟨v.1,by change ∀ i, bit (walk s).1 d i = _; rw [Subsingleton.elim s default]; exact ok⟩,v.2)

def demand (t : Expr) : StateM Demands (Result (demanded t)) :=
  demandOf t (collectFree limit 0 t)

private def generate (ds : Demands) (d : UK2.Env) : Nat → Sub → Int → Levels → Expr → E Code
  | 0,_,_,_,_ => throw tooDeep
  | n+1,s,k,live,t => do
  let go := generate ds d n s k live
  match t with
  | .var i => return if bit live k i then .slot i else .absent
  | .lam _ b _ t => return .fn (← generate ds d n (up s) (k+1) (push live (k+1) b.live) t)
  -- A discarded argument was skipped by collectFree. Keep its generation
  -- inside the branch so it cannot start another scan on a cache miss.
  | .app (.lam _ b _ t) x =>
    let body ← generate ds d n (bound s x) (k+1) (push live (k+1) b.live) t
    return .call (.fn body) (← if (demand t ds).1.val then go x else pure .absent)
  | .app f x => return .call (← go f) (← go x)
  | .pack a x y =>
    let part := fun (b c : YutaUsage.Mode) => do
      return .pair b.live c.live (← only b.live (go x)) (← only c.live (go y))
    match a with
    | .sigma b c _ _ => part b c
    | _ =>
      let .sigma b c _ _ ← computeAt n (OneContext.place s a) | throw "expected the type of a pair"
      part b c
  | .split x _ t =>
    let inner := push (push live (k+1) true) (k+1+1) true
    return .split (← go x) (← generate ds d n (up (up s)) (k+1+1) inner t)
  | .intro k j xs =>
    let some row := (← family d k).rows[j]? | throw "unknown constructor"
    return .node k j (← (row.fields.zip xs).mapM fun (f,x) => only (f.binding k).mode.live (go x))
  | .elim _ routes _ bs x => return .elim routes (← bs.mapM go) (← go x)
  | .fam .. | .pi .. | .sigma .. | .univ _ => return .absent
  | .global k => throw s!"{k} is still a name"

private theorem deeper (bs : List Bool) (k : Int) (b : Bool) :
    push (levels bs k) (k+1) b = levels (b::bs) (k+1) := by simp [levels]

private theorem generate_eq (ds : Demands) (d : UK2.Env) (n : Nat) (s : Sub) (k : Int) (bs : List Bool) :
    generate ds d n s k (levels bs k) = genAt d n s bs := by
  induction n generalizing s k bs with
  | zero => funext t; rfl
  | succ n ih =>
    funext t
    cases t
    case' app f x => cases f
    all_goals simp only [generate,genAt,bit_levels,deeper,ih,resultEq,demanded,only]
    case var i =>
      simp only [List.getD_eq_getElem?_getD]
      cases bs[i]? <;> simp
    case app.lam _ _ _ t => cases (free t).headD false <;> rfl
    all_goals rfl

/-- The same demand table can be passed on to symbolic compilation. -/
def prepareCode (ds : Demands) (d : UK2.Env) (n : Nat) (s : Sub) (bs : List Bool) (t : Expr) :
    E Code × Demands :=
  let table := (demand t ds).2
  (generate table d n s 0 (levels bs 0) t,table)

theorem prepareCode_eq (ds : Demands) (d : UK2.Env) (n : Nat) (s : Sub) (bs : List Bool) (t : Expr) :
    (prepareCode ds d n s bs t).1 = genAt d n s bs t := by
  simp only [prepareCode,generate_eq]

#print axioms prepareCode_eq
end Surface.Machine
