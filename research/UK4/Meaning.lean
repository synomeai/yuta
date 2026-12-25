import research.UK35.Bridge
import YutaLang.Display

namespace UK4
open UK2 UK25 UK35.Bridge
open YutaLang.Rows (Key Node display)
open YutaRun.Direct (Tag)

-- Fail closed on a wrong family or a truncated/overlong row. Read fields
-- according to the receiver's registry, not names supplied by the program.
def render : Nat → Key → View → E String
  | 0,_,_ => throw "output depth exhausted"
  | n+1,k,.node name tag xs => do
    unless name == k.label do throw "wrong result family"
    if h : tag < k.root.decl.shape.rows.length then
      let some ctor := k.root.ctors[tag]? | throw "unknown tag"
      let fields ← k.fields ⟨tag,h⟩
      unless fields.length == xs.length do throw "constructor arity"
      if xs.isEmpty then return ctor
      let args ← (fields.zip xs).mapM fun (t,x) => render n t x
      return ctor ++ "(" ++ String.intercalate ", " args ++ ")"
    throw "invalid tag"
  | _+1,_,.pair _ => throw "expected constructor"

namespace Meaning
structure Item where
  key : Key
  tree : Node
  term : Expr
  data : View
  runtime : YutaRun.Value
  text : String

def parent (k : Key) (j : Tag k.root.decl) (name : String) (cs : List Item) : Item :=
  ⟨k,.call name (cs.map Item.tree),.intro k.label j.val (cs.map Item.term),
   .node k.label j.val (cs.map Item.data),
   YutaRun.Direct.node k.root.decl j (cs.map Item.runtime),
   if cs.isEmpty then name else name ++ "(" ++ String.intercalate ", " (cs.map Item.text) ++ ")"⟩

-- Shape and name conditions only. In particular the relation assumes no
-- successful evaluation, encoding, projection, decoding or pretty printing.
def Represents (d : Env) (registry : List Key) : Nat → Item → Prop
  | 0,_ => False
  | n+1,x => ∃ (k : Key) (l : Layout d registry k) (j : Tag k.root.decl) (name : String)
      (cs : List Item), k.root.ctors[j.val]? = some name ∧ k.root.ctors.idxOf name = j.val ∧
      cs.map Item.key = (l.aligned j).keys ∧ (∀ c ∈ cs, Represents d registry n c) ∧
      x = parent k j name cs

def Agrees (d : Env) (n : Nat) (x : Item) :=
  UK35.Pipeline.encode [] n x.key x.tree = .ok x.term ∧
  payload d n x.term = .ok x.data ∧
  display n x.key x.runtime = .ok x.text ∧
  render n x.key x.data = .ok x.text

private theorem mapped {α β γ : Type} (f : α → β) (g : β → E γ)
    (v : α → γ) (xs : List α) (h : ∀ c ∈ xs, g (f c) = .ok (v c)) :
    (xs.map f).mapM g = .ok (xs.map v) := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    rw [List.map_cons,List.mapM_cons,h a (by simp),ih (fun c p => h c (by simp [p]))]
    rfl

private theorem paired {α : Type} (f : Item → α) (xs : List Item) :
    (xs.map Item.key).zip (xs.map f) = xs.map (fun c => (c.key,f c)) := by
  induction xs with
  | nil => rfl
  | cons a as ih => simp [ih]

theorem correspondence {d registry n x} (p : Represents d registry n x) :
    Agrees d n x := by
  induction n generalizing x with
  | zero => contradiction
  | succ n ih =>
    obtain ⟨k,l,j,name,cs,ctor,idx,keys,all,rfl⟩ := p
    have good : ∀ c ∈ cs, Agrees d n c := fun c h => ih (all c h)
    have fields := (l.aligned j).source.trans (congrArg Except.ok keys.symm)
    have len : (cs.map Item.runtime).length = (YutaRun.Direct.row k.root.decl j).length := by
      rw [← (l.aligned j).width,← keys]; simp
    have ⟨unpack,projection⟩ := l.constructor j (cs.map Item.runtime) (cs.map Item.term)
      (payload d n) len (by simp)
    unfold Agrees
    simp only [parent]
    refine ⟨?_,?_,?_,?_⟩
    · have entries := mapped (fun c : Item => (c.key,c.tree))
        (fun (k,t) => UK35.Pipeline.encode [] n k t) Item.term cs
        (fun c m => (good c m).1)
      rw [UK35.Pipeline.encode.eq_def]
      simp only [List.findIdx?_nil,idx,j.isLt, dite_true,Fin.eta,fields,Bind.bind,Except.bind,
        List.length_map,beq_self_eq_true,ite_true,paired,entries]
      rfl
    · change UK3.Observation.node d (payload d n) k.label j.val (cs.map Item.term) = _
      rw [projection,mapped Item.term _ Item.data cs (fun c m => (good c m).2.1)]
      rfl
    · have entries := mapped (fun c : Item => (c.key,c.runtime))
        (fun (k,t) => display n k t) Item.text cs (fun c m => (good c m).2.2.1)
      rw [display]
      simp only [unpack,ctor,fields,Bind.bind,Except.bind,paired,entries,List.isEmpty_map]
      split <;> rfl
    · have entries := mapped (fun c : Item => (c.key,c.data))
        (fun (k,t) => render n k t) Item.text cs (fun c m => (good c m).2.2.2)
      rw [render.eq_def]
      simp only [j.isLt, dite_true,Fin.eta,ctor,fields,Bind.bind,Except.bind,
        List.length_map,beq_self_eq_true,ite_true,paired,entries,List.isEmpty_map]
      split <;> rfl

#print axioms correspondence
end Meaning
end UK4
