import Yuta.Kernel.Memory.Construct
import Yuta.Kernel.Memory.Payload

namespace Yuta.Memory
open UK2 UK3 OneContext
open YutaUsage (Mode)

structure Book where
  objs : World
  terms : Names
  ty : Names

def Agrees (b : Book) (x y : Names) :=
  ∀ i, i < b.objs.length → x i = b.terms i ∧ y i = b.ty i

def Stable (s : Param.Sig) (b : Book) :=
  ∀ x y, Agrees b x y → TypedWorld s b.objs x y

def Ext (b c : Book) := b.objs <+: c.objs ∧ Agrees b c.terms c.ty

variable {s : Param.Sig} {b c d : Book} {x y : Names} {t T : Expr} {o : Object}

theorem Agrees.refl (b : Book) : Agrees b b.terms b.ty := fun _ _ => ⟨rfl,rfl⟩

theorem Ext.refl (b : Book) : Ext b b := ⟨List.prefix_refl _,.refl _⟩

theorem Ext.prev (f : Ext b c) (a : Agrees c x y) : Agrees b x y := by
  intro i l
  obtain ⟨p,q⟩ := a i (Nat.lt_of_lt_of_le l f.1.length_le)
  exact ⟨p.trans (f.2 i l).1,q.trans (f.2 i l).2⟩

theorem Ext.trans (f : Ext b c) (g : Ext c d) : Ext b d :=
  ⟨f.1.trans g.1,f.prev g.2⟩

def Book.add (b : Book) (o : Object) (t T : Expr) : Book :=
  ⟨b.objs ++ [o],fun i => if i = b.objs.length then t else b.terms i,
    fun i => if i = b.objs.length then T else b.ty i⟩

theorem Book.extendsAdd : Ext b (b.add o t T) :=
  ⟨List.prefix_append _ _,fun _ l => by simp [Book.add,Nat.ne_of_lt l]⟩

theorem Agrees.last (a : Agrees (b.add o t T) x y) :
    x b.objs.length = t ∧ y b.objs.length = T := by
  simpa [Book.add] using a b.objs.length (by simp [Book.add])

theorem Stable.add (st : Stable s b) (j : Param.Types s [] t T)
    (desc : ∀ x y, Agrees b x y → Describes s x o t) : Stable s (b.add o t T) := by
  intro x y eq i z m
  have old := Book.extendsAdd.prev eq
  change (b.objs ++ [o])[i]? = _ at m
  by_cases lt : i < b.objs.length
  · rw [List.getElem?_append_left lt] at m
    exact st x y old i z m
  rw [List.getElem?_append_right (by omega)] at m
  cases e : i - b.objs.length with
  | succ => simp [e] at m
  | zero =>
    simp [e] at m
    subst z
    rw [show i = b.objs.length by omega,eq.last.1,eq.last.2]
    exact ⟨desc _ _ old,j⟩

def Produces (s : Param.Sig) (r : Tree) (t T : Expr) :=
  Intro r ∧ ∀ b, Stable s b → ∃ c v, Ext b c ∧ Stable s c ∧
    ∀ x y, Agrees c x y →
      Eval (shareAt s y) b.objs [] r c.objs [] v ∧ Says x v t ∧
      ∀ i, v = .ptr i → y i = T

def PaysFields (s : Param.Sig) (seen : List Expr) (bs : Ctx) (ts : List Expr) :=
  ∀ i (b : Binder), bs[i]? = some b → b.mode.live = true →
    Copyable s (marks []) (UK2.subst ((ts.take i).reverse ++ seen) b.ty)

def ProducesArgs (s : Param.Sig) (rs : Trees) (ms : List Mode) (ts : List Expr)
    (paid : Prop) :=
  IntroArgs rs ∧ ∀ b, Stable s b → ∃ c vs, Ext b c ∧ Stable s c ∧
    vs.length = (ms.filter Mode.live).length ∧
    ∀ x y, Agrees c x y →
      EvalArgs (shareAt s y) b.objs [] rs c.objs [] vs ∧
      Contents x ms (paintValues ms vs) ts ∧
      (paid → ∀ z ∈ paintValues ms vs, ∀ i, z.val = .ptr i → shareAt s y i)

theorem producesImm (s : Param.Sig) (T : Expr) (say : ∀ x, Says x .unit t) :
    Produces s .imm t T :=
  ⟨trivial,fun b st => ⟨b,.unit,.refl _,st,fun x _ _ => ⟨.imm,say x,by simp⟩⟩⟩

theorem producesLambda {k m A src body}
    (er : TreeOf s (.lam k m A src) (.fn k m A src body))
    (j : Param.Types s [] (.lam k m A src) T) :
    Produces s (.fn k m A src body) (.lam k m A src) T := by
  refine ⟨trivial,?_⟩
  intro b st
  let o := Object.fn k m A src body []
  have d : ∀ x y, Agrees b x y → Describes s x o (.lam k m A src) := by
    intro x y _
    have upId : UK3.up Expr.var = Expr.var := by
      funext i; cases i <;> simp [UK3.up,lift,mapVars,Nat.add_comm]
    have h := Describes.fn (terms := x) (caps := []) (σ := Expr.var) er rfl (by simp) (by simp)
    simpa only [upId,idRun,id] using h
  refine ⟨_,.ptr b.objs.length,Book.extendsAdd,st.add j d,?_⟩
  intro x y a
  exact ⟨.fn .nil (by simp [Grant,Object.slots]),a.last.1 ▸ Says.address,
    fun _ e => by cases e; exact a.last.2⟩

variable {rs : Trees} {ms : List Mode} {ts : List Expr} {m : Mode} {paid : Prop} {r : Tree}

theorem producesNil : ProducesArgs s .nil [] [] paid :=
  ⟨trivial,fun b st => ⟨b,[],.refl _,st,rfl,fun _ _ _ => ⟨.nil,.nil,by simp [paintValues]⟩⟩⟩

theorem ProducesArgs.skip (q : ProducesArgs s rs ms ts paid) (off : m.live = false) :
    ProducesArgs s rs (m::ms) (t::ts) paid := by
  refine ⟨q.1,?_⟩
  intro b st
  obtain ⟨c,vs,e,f,l,g⟩ := q.2 b st
  refine ⟨c,vs,e,f,by simp [off,l],?_⟩
  intro x y a
  obtain ⟨ev,z,h⟩ := g x y a
  simp only [paintValues,List.filter_cons,off,Bool.false_eq_true,↓reduceIte]
  exact ⟨ev,.skip off z,h⟩

theorem ProducesArgs.keep (q : ProducesArgs s rs ms ts paid) (on : m.live = true)
    (p : Produces s r t T) (copy : paid → Copyable s (marks []) T) :
    ProducesArgs s (.cons r rs) (m::ms) (t::ts) paid := by
  refine ⟨⟨p.1,q.1⟩,?_⟩
  intro b st
  obtain ⟨c,vs,e,f,l,g⟩ := q.2 b st
  obtain ⟨d,v,i,j,k⟩ := p.2 c f
  refine ⟨d,v::vs,e.trans i,j,by simp [on,l],?_⟩
  intro x y a
  obtain ⟨ev,z,h⟩ := g x y (i.prev a)
  obtain ⟨ev',say,ty⟩ := k x y a
  simp only [paintValues,List.filter_cons,on,↓reduceIte,List.zipWith_cons_cons]
  refine ⟨.cons ev ev',.keep on say z,?_⟩
  intro cp slot mem idx val
  rcases List.mem_cons.mp mem with rfl | tail
  · unfold shareAt
    rw [ty _ val]
    exact copy cp
  · exact h cp _ tail _ val

theorem producesBox (j : Param.Types s [] t T)
    (args : ProducesArgs s rs ms ts (Copyable s (marks []) T))
    (box : List Slot → Object) (slots : ∀ fs, (box fs).slots = fs)
    (desc : ∀ {x fs}, Contents x ms fs ts → Describes s x (box fs) t)
    (form : IntroArgs rs → Intro r)
    (mk : ∀ {share h u vs}, EvalArgs share h [] rs u [] vs →
      vs.length = (ms.filter Mode.live).length →
      Grant share u.length (box (paintValues ms vs)) →
      Eval share h [] r (u ++ [box (paintValues ms vs)]) [] (.ptr u.length)) :
    Produces s r t T := by
  refine ⟨form args.1,?_⟩
  intro b st
  obtain ⟨c,vs,e,f,l,g⟩ := args.2 b st
  let obj := box (paintValues ms vs)
  have add : Ext c (c.add obj t T) := Book.extendsAdd
  refine ⟨_,.ptr c.objs.length,e.trans add,
    f.add j (fun x y a => desc (g x y a).2.1),?_⟩
  intro x y a
  obtain ⟨ev,z,h⟩ := g x y (add.prev a)
  refine ⟨mk ev l ?_,a.last.1 ▸ Says.address,fun _ eq => by cases eq; exact a.last.2⟩
  intro slot mem copy
  rw [slots] at mem
  unfold shareAt at copy
  rw [a.last.2] at copy
  exact h copy slot mem

theorem PaysFields.tail {seen bs b} (p : PaysFields s seen (b::bs) (t::ts)) :
    PaysFields s (t::seen) bs ts := by
  intro i z e live
  simpa using p (i+1) z (by simpa using e) live

end Yuta.Memory
