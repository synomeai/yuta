import Yuta.Kernel.Memory.Provenance
namespace Yuta.Memory
open UK2 UK3 OneContext
open YutaUsage (Mode Fits)

structure Checked (D : Fams) (t : Expr) : Prop where
  has : Param.Has D.sig [] t
  shown : Shown D [] t

def Future (b : Book) (P : Names → Prop) := ∀ names ty, Agrees b names ty → P ty

def ResultOf (D : Fams) (T : Expr) (b : Book) (r : Rho) (tree : Tree) :=
  ∃ c v w, Ext b c ∧ SoundBook D.sig c ∧ Star T w ∧ Points c v w ∧
    Future c (fun ty => Eval (shareAt D.sig ty) b.objs r tree c.objs (burn tree.reads r) v)

def Task (D : Fams) (T : Expr) :=
  ∀ ⦃g e tree u σ b r⦄, UK3.run σ e = T → Paid (Param.flat D.sig) g e tree u →
    Param.Maps D.sig σ g [] → Stock D.sig b g σ r u tree.reads →
    SoundBook D.sig b → Checked D T → ResultOf D T b r tree

def Smaller (D : Fams) (T : Expr) := ∀ U, Relation.TransGen Below U T → Task D U

variable {D : Fams} {T U V x y A B : Expr} {g : Ctx} {σ : Sub} {b c : Book}

theorem Checked.star (q : Checked D T) (tab : Tabled D) (st : Star T U) : Checked D U :=
  ⟨⟨_,Param.multiType tab.table.2.ready.tidy q.has.choose_spec st⟩,
    multiShown tab.table.2.ready tab.table.2.plain .nil q.shown q.has st⟩

theorem Future.prev {P} (q : Future b P) (e : Ext b c) : Future c P :=
  fun _ _ h => q _ _ (e.prev h)

theorem descend (st : Star T U) (next : Relation.TransGen Below V U) :
    Relation.TransGen Below V T := by
  have p := st.reds
  clear st
  induction p with
  | refl => exact next
  | cons step _ ih => exact .tail (ih next) (.inl step)

theorem mapsPush {s m} (maps : Param.Maps s σ g []) (j : Param.Types s [] x (UK3.run σ A)) :
    Param.Maps s (Compute.push σ x) (⟨m,A⟩::g) [] := by
  have eq : Compute.push σ x = snoc σ x := by funext i; cases i <;> rfl
  rw [eq]
  intro i z e
  cases i with
  | zero =>
    simp at e; subst z
    rw [snocLift]
    exact j
  | succ i =>
    rw [← lift_add (i+1) 1,snocLift]
    exact maps i _ e

theorem Checked.app (q : Checked D (.app x y)) :
    ∃ k m A B, Param.Types D.sig [] x (.pi k m A B) ∧ Param.Types D.sig [] y A ∧
      Checked D x ∧ Checked D y := by
  have args : ∀ {g t T}, Param.Types D.sig g t T → t = .app x y →
      ∃ k m A B, Param.Types D.sig g x (.pi k m A B) ∧ Param.Types D.sig g y A := by
    intro g t T j
    induction j using Param.Types.rec (motive_2 := fun _ _ _ _ _ => True)
      (motive_3 := fun _ _ _ _ _ _ _ _ => True) with
    | app f v a _ _ =>
      intro eq
      cases eq
      cases a with
      | cons arg _ => exact ⟨_,_,_,_,.conv f v,by simpa using arg⟩
    | conv _ _ ih => exact ih
    | _ => first | trivial | intro e; contradiction
  obtain ⟨k,m,A,B,f,a⟩ := args q.has.choose_spec rfl
  cases q.shown with
  | app _ _ fx ax _ => exact ⟨k,m,A,B,f,a,⟨⟨_,f⟩,fx⟩,⟨⟨_,a⟩,ax⟩⟩

theorem Checked.split (q : Checked D (.split x A B)) : Checked D x := by
  cases q.shown with
  | split j _ sh _ _ => exact ⟨⟨_,j⟩,sh⟩

theorem Checked.elim {key p bs} (q : Checked D (.elim key p A bs x)) : Checked D x := by
  obtain ⟨_,_,_,_,j,_⟩ := q.has.choose_spec.elimination
  cases q.shown with
  | elim _ _ sh => exact ⟨⟨_,j⟩,sh⟩

theorem burn_false (r : Rho) : burn (fun _ => false) r = r := by
  induction r <;> simp [burn, *]

theorem evalImm {r} (ok : SoundBook D.sig b) (say : Says b.terms .unit T) :
    ResultOf D T b r .imm := by
  refine ⟨b,.unit,T,.refl _,ok,.refl,⟨say,by simp⟩,?_⟩
  intro names ty eq
  rw [show Tree.imm.reads = (fun _ => false) by rfl,burn_false]
  exact .imm

theorem evalVar {r i} (ok : SoundBook D.sig b)
    (st : Stock D.sig b g σ r (delta i) (Tree.var i).reads) :
    ResultOf D (σ i) b r (.var i) := by
  obtain ⟨⟨m,v⟩,a,e,_,_,on,pt,_⟩ := st.read i (by simp [Tree.reads])
  obtain ⟨z,h⟩ := liveFetch on v
  refine ⟨b,v,σ i,.refl _,ok,.refl,pt,?_⟩
  intro names ty eq
  have same : burn (Tree.var i).reads r = r.set i (some z) := by
    apply List.ext_getElem?
    intro j
    rw [burn_at,Tree.reads]
    by_cases p : i = j
    · subst j
      have lt := (List.getElem?_eq_some_iff.mp e).choose
      rw [e]
      cases h <;> simp [lt,retire,linear,reuse]
    · rw [List.getElem?_set_ne p]; simp [Ne.symm p]
  rw [same]
  exact .var e h

end Yuta.Memory
