import Yuta.Kernel.Memory.Single
import Yuta.Kernel.Memory.Direct
import Yuta.Kernel.Memory.Readback

namespace Yuta.Memory
open UK2 UK3 Model OneContext

theorem HeapTyped.exclusiveNode {s p h names ty i b k j f}
    (typed : HeapTyped s p h names ty) (live : cell h i = some b)
    (kind : b.kind = .node k j) (found : s.find k = some f) (no : f.share = none) :
    ¬ shareAt s ty i := by
  obtain ⟨w,tw,link⟩ := typed
  obtain ⟨o,atO,shape,_⟩ := link _ _ live
  obtain ⟨d,t⟩ := tw _ _ atO
  rw [kind] at shape
  cases shape
  generalize names i = x at d t
  cases d
  obtain ⟨_,_,_,_,_,v⟩ := t.form
  intro c
  obtain ⟨_,step,yes⟩ := Copyable.join c v.symm
  obtain ⟨_,rfl,_⟩ := Param.starFam step
  rw [copies,found] at yes
  simp [no] at yes

theorem Owned.nodeCount {s t p n i b k j f} (own : Owned s t p)
    (live : cell (heapOf (run n (init p))) i = some b)
    (kind : b.kind = .node k j) (found : s.find k = some f) (no : f.share = none) :
    incoming (heapOf (run n (init p))) (roots (run n (init p))) i = 1 := by
  obtain ⟨_,_,_,q⟩ := own
  exact ((q n).2.2 _ _ live ((q n).1.exclusiveNode live kind found no)).2

theorem Realizes.owned {s t w v names ty tree} (er : TreeOf s t tree)
    (ev : Eval (shareAt s ty) [] [] tree w [] v) (tw : TypedWorld s w names ty)
    (r : Realizes (shareAt s ty) tree.lower.program w v) : Owned s t tree.lower.program := by
  obtain ⟨_,tr,links⟩ := r
  exact ⟨names,ty,⟨tree,w,v,er,rfl,ev,tw,fun n => (links n).1⟩,fun n => ⟨⟨w,tw,(links n).1⟩,(links n).2,fun _ _ e =>
    uniqueReference tr.scheduled n (fun l _ => (links l).2) e⟩⟩

theorem nullaryBack {share k j w v}
    (ev : Eval share [] [] (.node k j [] .nil) w [] v) :
    Realizes share (Tree.node k j [] .nil).lower.program w v := by
  cases ev with
  | node args =>
    cases args
    exact single share rfl (.intro (k := k) (j := j)) .node rfl

namespace Token
def base : Fams := { sig := {} }
def decl : Param.Decl := ⟨"Token",0,none,⟨[],[⟨[],[]⟩]⟩⟩
def data := base.push decl []
def value := Expr.intro "Token" 0 []
def ty := Expr.fam "Token" []
def tree := Tree.node "Token" 0 [] .nil
def p := tree.lower.program
def obj := Object.node "Token" 0 [] []

theorem found : data.sig.find "Token" = some decl := by rfl
theorem image : Compiles data.sig value p :=
  ⟨_,TreeAt.lower (.intro (d := Param.flat data.sig) found
    (r := ⟨[],[]⟩) (j := 0) rfl .nil),rfl⟩

theorem own : Owned data.sig value p := by
  have tw : TypedWorld data.sig [obj] (fun _ => value) (fun _ => ty) :=
    singletonTyped (.node found (row := ⟨[],[]⟩) rfl .nil)
      (.intro found (row := ⟨[],[]⟩) rfl .nil)
  have er : TreeOf data.sig value tree := .intro found (r := ⟨[],[]⟩) rfl .nil
  have ev : Eval (shareAt data.sig (fun _ => ty)) [] [] tree [obj] [] (.ptr 0) :=
    .node .nil rfl (by simp [Grant,Object.slots,paintValues])
  exact Realizes.owned er ev tw (nullaryBack ev)

theorem live : cell (heapOf (run 1 (init p))) 0 = some ⟨.node "Token" 0,[],none⟩ := rfl

theorem one : incoming (heapOf (run 1 (init p))) (roots (run 1 (init p))) 0 = 1 :=
  own.nodeCount live rfl found rfl

theorem cannotCopy {names τ} (q : HeapTyped data.sig p (heapOf (run 1 (init p))) names τ) :
    ¬ Copyable data.sig (marks []) (τ 0) :=
  q.exclusiveNode live rfl found rfl

#guard @decide _ (dataR (D := base) Param.Declared.nil decl [])

theorem sameSteps : ∀ n, fastRun (· == 0) p n = run n (init p) := by
  obtain ⟨_,_,h,q⟩ := directAgreement own
  apply q
  intro i eq
  simp at eq
  subst i
  exact cannotCopy (h 1)

end Token

namespace ReusedName
def T := Expr.pi .once linear (.univ 1) (.univ 1)
def f := Expr.lam .once linear (.univ 1) (.var 0)
def it : Item := ⟨reuse,T,some f⟩
def S := Expr.sigma linear linear T T
def term := Expr.pack S (.var 0) (.var 0)

#guard match (Module.empty (D := Token.base)).push Param.Declared.nil.ready it with
  | some m => @decide _ (termR Param.Declared.nil.ready m.known term S)
  | none => false

theorem exclusive : ¬ Copyable Token.base.sig (marks []) T := by
  rintro ⟨_,st,yes⟩
  cases Compute.starSettled st (by simp [Compute.settled,T])
  simp [copies,T] at yes

theorem expanded : (scope [it]).at_ term = .pack S f f := by rfl

def code := Frag.fn linear (.var 0)
def p := (Frag.make (.pack linear linear) [code,code]).program
theorem image : Compiles Token.base.sig ((scope [it]).at_ term) p := by
  rw [expanded]
  refine ⟨_,.pack (l := T) (r := T) ?_ (.keep rfl (.lam .var) (.keep rfl (.lam .var) .nil)),rfl⟩
  rw [Param.flatAct]
  exact .refl _

theorem trace : Finishes p [(.fn linear 0,[]),(.fn linear 1,[]),
    (.pair,[⟨linear,.ptr 1⟩,⟨linear,.ptr 0⟩])] (.ptr 2) := by
  exact .cons (.new (args := []) (xs := []) .closure rfl (by simp))
    (.cons (.new (args := []) (xs := [⟨linear,.ptr 0⟩]) .closure rfl (by simp))
      (.cons (.new (args := [⟨linear,.ptr 1⟩,⟨linear,.ptr 0⟩]) (xs := [])
        .pack rfl (by simp; rfl)) .nil))

theorem safeExpanded (n : Nat) (e : Fault) : run n (init p) ≠ .failed e :=
  Model.safe trace.scheduled n e

#guard match run 4 (init p) with
  | .done [some _,some _,some b] (.ptr 2) => vals b.fields == [.ptr 1,.ptr 0]
  | _ => false
end ReusedName
end Yuta.Memory
