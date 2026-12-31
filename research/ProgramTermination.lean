import research.EnvironmentNormalization

open Yuta.Typing (TypesWith Listed)
open Yuta.Typing.Ordered (asSig)

namespace Yuta.Metatheory.Termination
open Yuta.Term Expr

-- Scope alone does not rule out a negative recursively stored field.
-- A forged cache exposes D = roll (D → D) and permits self-application.
namespace Negative
def D := fam "D" []
def F := pi .once (.reuse) D D
def bad : Env := { families := [("D",true,⟨[],[⟨[.stored ⟨lin,F⟩],[]⟩]⟩)], data := ["D"] }
def motive := lam .many .index D D
def arm (x : Expr) := lam .once lin F (app (.var 0) x)
def unroll (x y : Expr) := elim "D" [[false]] motive [arm y] x
def fn := lam .once (.reuse) D (unroll (.var 0) (.var 1))
def arg := intro "D" 0 [fn]
def loop := app fn arg
def mid := unroll arg arg
def last := app (arm arg) fn

theorem beta : step loop = some mid := by
  simp [loop,mid,fn,unroll,step,← runPlug,arm,runElim,runLam,up,plug,motive,D,F]
  simp [arg,fn,unroll,motive,D,F,arm,lift,mapVars]
theorem iota : step mid = some last := by rfl
theorem recur : step last = some loop := by
  simp [last,arm,step,← runPlug,plug,loop]
  simp [arg,fn,unroll,motive,D,F,arm,up,lift,mapVars]
theorem scopeOK : bad.scoped = true := by
  simp [bad,Env.scoped,familyScoped,scopedTel,fixedAt,rowClosed,motiveTy,D,F,Field.binding,mapVars]

theorem rejected : bad.audit true = .error "unknown family D" := by rfl

def field : Binder := ⟨lin,F⟩
def row : Row := ⟨[.stored field],[]⟩
def decl : Family := ⟨[],[row]⟩
theorem found : family bad "D" = .ok decl := rfl
theorem dType (g : Ctx) : TypesWith Listed (asSig bad) g D (.univ 0) := .fam (Yuta.Typing.Ordered.found found) .nil
theorem fType (g : Ctx) : TypesWith Listed (asSig bad) g F (.univ 0) := .pi (dType _) (dType _)

theorem dSub (xs : List Expr) : Yuta.Term.subst xs D = D := by simp [D,Yuta.Term.subst,mapVars]
theorem fSub (xs : List Expr) : Yuta.Term.subst xs F = F := by simp [D,F,Yuta.Term.subst,mapVars]
theorem fUnroll (x : Expr) : Par (app motive x) D := by
  rw [← dSub [x]]
  exact .beta (.same _) (.same _)

theorem typedFn : TypesWith Listed (asSig bad) [] fn F := by
  let g : Ctx := [⟨.reuse,D⟩]
  have x : TypesWith Listed (asSig bad) g (.var 0) D := by
    have h : lift 1 D = D := by simp [D,lift,mapVars]
    exact h ▸ (Yuta.Typing.Derivation.var (conversion := true) (resolve := Yuta.Typing.Listed) (d := Yuta.Typing.Ordered.asSig bad) (g := g) (i := 0) (b := ⟨.reuse,D⟩) rfl)
  have y : TypesWith Listed (asSig bad) (field::g) (.var 1) D := by
    have h : lift 2 D = D := by simp [D,lift,mapVars]
    exact h ▸ (Yuta.Typing.Derivation.var (conversion := true) (resolve := Yuta.Typing.Listed) (d := Yuta.Typing.Ordered.asSig bad) (g := field::g) (i := 1) (b := ⟨.reuse,D⟩) rfl)
  have z : TypesWith Listed (asSig bad) (field::g) (.var 0) F := by
    have h : lift 1 F = F := by simp [D,F,lift,mapVars]
    exact h ▸ (Yuta.Typing.Derivation.var (conversion := true) (resolve := Yuta.Typing.Listed) (d := Yuta.Typing.Ordered.asSig bad) (g := field::g) (i := 0) (b := field) rfl)
  have body : TypesWith Listed (asSig bad) (field::g) (.app (.var 0) (.var 1)) D := by
    have j := Yuta.Typing.Derivation.app (conversion := true) z (Join.refl F) (.cons (by rw [dSub]; exact y) .nil)
    rw [dSub] at j
    exact j
  let s : Branch := {ctx := [field],originals := [.var 0],slots := [.var 0]}
  have layoutOK : branchScope "D" row [false] motive = .ok s := by
    simp [branchScope,buildScope,grow,row,Field.binding,Branch.push,Branch.arg,field,fSub,layout]
    rfl
  have goalEq : s.expected "D" 0 row motive =
      pi .once lin F (app motive (intro "D" 0 [.var 0])) := by
    simp [s,Branch.expected,Branch.goal,row,field,motive,D,lift,mapVars,apps]
  have a : TypesWith Listed (asSig bad) g (arm (.var 1)) (s.expected "D" 0 row motive) := by
    rw [goalEq]
    exact .lam (fType _) (body.conv (fUnroll _).join.symm)
  have j : TypesWith Listed (asSig bad) g (unroll (.var 0) (.var 1)) (app motive (.var 0)) :=
    .elimZero (Yuta.Typing.Ordered.found found) rfl rfl (.lam (dType _) (dType _)) x (.refl _) (.branch (Yuta.Typing.Ordered.scopeZero.mp layoutOK) .zero a .empty)
  exact .lam (dType _) (j.conv (fUnroll _).join)

theorem typed : TypesWith Listed (asSig bad) [] loop D := by
  have z : TypesWith Listed (asSig bad) [] arg D :=
    .intro (Yuta.Typing.Ordered.found found) (row := row) rfl (.cons (by simpa [row,field,Field.binding] using typedFn) .nil)
  have j := Yuta.Typing.Derivation.app (conversion := true) typedFn (Join.refl F) (.cons (by rw [dSub]; exact z) .nil)
  rw [dSub] at j
  exact j
end Negative

end Yuta.Metatheory.Termination

namespace Yuta.Metatheory.Termination.Negative
open Yuta.Term Expr
private def Cycle (t : Expr) := t = loop ∨ t = mid ∨ t = last

private theorem one {x y} (h : Cycle x) (p : Par x y) : Cycle y := by
  have nf : normal fn = true := by simp [fn,unroll,motive,arm,F,D,normal,step]
  have na : normal arg = true := by simp [arg,normal,nf]
  have nb : normal (arm arg) = true := by simp [arm,normal,step,F,D,na]
  have nm : normal motive = true := by simp [motive,D,normal]
  rcases h with rfl|rfl|rfl
  · cases p with
    | app l r => cases l.stable nf; cases r.stable na; exact .inl rfl
    | beta l r =>
      cases r.stable na
      cases l.stable (by simp [unroll,motive,arm,F,D,normal,step])
      exact .inr (.inl (Option.some.inj beta))
  · cases p with
    | elim m b x =>
      cases m.stable nm; cases x.stable na
      cases b with
      | cons z zs => cases z.stable nb; cases zs; exact .inr (.inl rfl)
    | iota m b xs e f _ =>
      cases m.stable nm
      cases b with
      | cons z zs =>
        cases z.stable nb; cases zs
        cases xs with
        | cons a as' =>
          cases a.stable nf; cases as'
          simp only [List.getElem?_cons_zero,Option.some.injEq] at e f
          cases e; cases f
          exact .inr (.inr rfl)
  · cases p with
    | app l r => cases l.stable nb; cases r.stable nf; exact .inr (.inr rfl)
    | beta l r =>
      cases r.stable nf
      cases l.stable (by simp [normal,step,na])
      exact .inl (Option.some.inj recur)

-- Every possible parallel path remains in the same three states, so the
-- failure is independent of the selected evaluation order.
theorem noNormal {u} (p : Star loop u) : ¬ normal u = true := by
  have reach : ∀ {x y}, Star x y → Cycle x → Cycle y := by
    intro x y h
    induction h with
    | refl => exact id
    | cons a _ ih => exact fun h => ih (one h a)
  intro normalU
  have head := headStable u normalU
  rcases reach p (.inl rfl) with rfl|rfl|rfl
  · rw [beta] at head; contradiction
  · rw [iota] at head; contradiction
  · rw [recur] at head; contradiction

#print axioms noNormal
end Yuta.Metatheory.Termination.Negative

namespace Yuta.Metatheory.Termination
open Yuta.Term Expr

-- Weak normalization is a mathematical property, including for raw terms.
-- For checked terms strong normalization also gives executable convergence.
def Total (t : Expr) := ∃ u, normal u = true ∧ Star t u
def AllTotal (xs : List Expr) := ∀ x ∈ xs, Total x

theorem insufficient : ¬ (∀ {d t a}, Env.scoped d = true → TypesWith Listed (asSig d) [] t a → Total t) := by
  intro h
  obtain ⟨_,n,p⟩ := h Negative.scopeOK Negative.typed
  exact Negative.noNormal p n

theorem Total.computes {d q t} (h : Total t) (ok : Request.check q d t = .ok ()) :
    ∃ u b, normal u = true ∧ ∀ n ≥ b, computeAt n t = .ok u := by
  obtain ⟨u,n,p⟩ := h
  obtain ⟨b,v,r,f,e⟩ := checkedComputes ok
  obtain ⟨z,l,k⟩ := confluence p r
  rw [l.stable n,← Compute.starSettled k f] at n
  exact ⟨v,b,n,e⟩

theorem Total.expandedComputes {d q t} (h : Total (expanded d t)) (ok : Request.check q d t = .ok ()) :
    ∃ u b, normal u = true ∧ ∀ n ≥ b, computeAt n (expanded d t) = .ok u := by
  obtain ⟨u,n,p⟩ := h
  obtain ⟨b,v,f,e⟩ := checkedHalts ok
  cases (confluence p (Compute.star (e b (Nat.le_refl _)))).unique n f
  exact ⟨_,b,n,e⟩

section
variable {a b t u x y : Expr} {xs : List Expr}

theorem Total.head (red : step t = some u) (h : Total u) : Total t := by
  obtain ⟨w,n,p⟩ := h
  exact ⟨w,n,.cons (headPar red) p⟩

theorem Total.beta {k m} (h : Total (Yuta.Term.subst [x] t)) :
    Total (.app (.lam k m a t) x) := .head rfl h

theorem Total.unpack (h : Total (Yuta.Term.subst [y,x] t)) :
    Total (.split (.pack a x y) b t) := .head rfl h

theorem Total.identity {k m} (h : Total x) : Total (.app (.lam k m a (.var 0)) x) := by
  apply Total.beta
  rw [← runPlug,runVar]; exact h

theorem Total.ofNormal (h : normal t = true) : Total t := ⟨t,h,.refl⟩

theorem Total.var (i) : Total (.var i) := .ofNormal (by rw [normal])
theorem Total.univ (i) : Total (.univ i) := .ofNormal (by rw [normal])

-- Lift both reductions through a binary constructor, one operand at a time.
theorem under₂ (f : Expr → Expr → Expr)
    (congr : ∀ {a b t u}, Par a b → Par t u → Par (f a t) (f b u))
    (l : Star a b) (r : Star t u) : Star (f a t) (f b u) :=
  (l.map (f · t) (fun e => congr e (.same _))).trans
    (r.map (f b) (fun e => congr (.same _) e))

theorem Total.pi {k m} (h : Total a) (r : Total t) : Total (.pi k m a t) := by
  obtain ⟨u,p,l⟩ := h
  obtain ⟨v,q,w⟩ := r
  exact ⟨.pi k m u v,by simp [normal,p,q],under₂ (.pi k m) .pi l w⟩

theorem Total.sigma {k m} (h : Total a) (r : Total t) : Total (.sigma k m a t) := by
  obtain ⟨u,p,l⟩ := h
  obtain ⟨v,q,w⟩ := r
  exact ⟨.sigma k m u v,by simp [normal,p,q],under₂ (.sigma k m) .sigma l w⟩

theorem Total.lam {k m} (h : Total a) (r : Total t) : Total (.lam k m a t) := by
  obtain ⟨u,p,l⟩ := h
  obtain ⟨v,q,w⟩ := r
  exact ⟨.lam k m u v,by simp [normal,p,q],under₂ (.lam k m) .lam l w⟩

theorem Total.pack (h : Total a) (r : Total x) (s : Total y) : Total (.pack a x y) := by
  obtain ⟨u,p,l⟩ := h
  obtain ⟨v,q,w⟩ := r
  obtain ⟨z,n,k⟩ := s
  exact ⟨.pack u v z,by simp [normal,p,q,n],Compute.starPack l w k⟩

theorem AllTotal.uniform (h : AllTotal xs) :
    ∃ ys, (ys.map normal).all id = true ∧ Compute.Stars xs ys := by
  induction xs with
  | nil => exact ⟨[],rfl,.nil⟩
  | cons x xs ih =>
    obtain ⟨y,p,l⟩ := h x (by simp)
    obtain ⟨ys,q,w⟩ := ih (fun t m => h t (by simp [m]))
    exact ⟨y::ys,by simp [p,q],.cons l w⟩

theorem Total.intro {key tag} (h : AllTotal xs) : Total (.intro key tag xs) := by
  obtain ⟨ys,n,p⟩ := h.uniform
  exact ⟨.intro key tag ys,by simpa only [normal] using n,p.under _ (fun e => .intro e)⟩

theorem Total.fam {key} (h : AllTotal xs) : Total (.fam key xs) := by
  obtain ⟨ys,n,p⟩ := h.uniform
  exact ⟨.fam key ys,by simpa only [normal] using n,p.under _ (fun e => .fam e)⟩

-- An arm may use arbitrary higher-order or dependent code. Its obligation
-- mentions only total arguments and the arity, not the recursive call site.
def Accepts (arm : Expr) (width : Nat) :=
  ∀ args : List Expr, args.length = width → AllTotal args → Total (apps arm args)

def width : List Bool → Nat
  | [] => 0
  | false :: rest => width rest + 1
  | true :: rest => width rest + 2

end
mutual
inductive Tree (key : String) (p : Routes) (bs : List Expr) : Expr → Prop where
  | node : p[j]? = some bits → bs[j]? = some arm →
      Fields key p bs bits xs → Tree key p bs (.intro key j xs)
inductive Fields (key : String) (p : Routes) (bs : List Expr) : List Bool → List Expr → Prop where
  | nil : Fields key p bs [] []
  | plain : Total x → Fields key p bs bits xs → Fields key p bs (false::bits) (x::xs)
  | recur : Tree key p bs x → Fields key p bs bits xs → Fields key p bs (true::bits) (x::xs)
end

variable {x t : Expr} {xs : List Expr}
theorem allCons (h : Total x) (k : AllTotal xs) : AllTotal (x::xs) := by
  intro y hy
  cases List.mem_cons.mp hy with
  | inl e => exact e.symm ▸ h
  | inr e => exact k _ e

variable {key : String} {p : Routes} {bs : List Expr}

def Arms (p : Routes) (bs : List Expr) :=
  ∀ j : Nat, ∀ bits arm, p[j]? = some bits → bs[j]? = some arm → Accepts arm (width bits)

theorem recursiveTotal (m : Expr) (arms : Arms p bs) (data : Tree key p bs t) :
    Total t ∧ Total (.elim key p m bs t) := by
  induction data using Tree.rec (motive_2 := fun bits xs _ =>
      bits.length = xs.length ∧ AllTotal xs ∧
      (inputs key p m bs xs bits).length = width bits ∧ AllTotal (inputs key p m bs xs bits)) with
  | node route found _ ih =>
    exact ⟨.intro ih.2.1, .head (dispatch found route ih.1)
      (arms _ _ _ route found _ ih.2.2.1 ih.2.2.2)⟩
  | nil => exact ⟨rfl,by simp [AllTotal],rfl,by simp [AllTotal,inputs]⟩
  | plain x _ ih =>
    exact ⟨congrArg Nat.succ ih.1,allCons x ih.2.1,congrArg Nat.succ ih.2.2.1,allCons x ih.2.2.2⟩
  | recur _ _ x ih =>
    exact ⟨congrArg Nat.succ ih.1,allCons x.1 ih.2.1,congrArg Nat.succ (congrArg Nat.succ ih.2.2.1),
      allCons x.1 (allCons x.2 ih.2.2.2)⟩

theorem typedFold {q : Request} {d : Env} {m : Expr} (arms : Arms p bs)
    (data : Tree key p bs t) (checked : q.check d (.elim key p m bs t) = .ok ()) :
    ∃ u b, normal u = true ∧ Yuta.Typing.Types (asSig d) q.ctx u q.expected ∧
      ∀ n ≥ b, computeAt n (.elim key p m bs t) = .ok u := by
  obtain ⟨u,b,h,go⟩ := (recursiveTotal m arms data).2.computes checked
  exact ⟨u,b,h,checkedNorm checked (go b (Nat.le_refl _)),go⟩

#print axioms insufficient
#print axioms typedFold

theorem Accepts.nullary (h : Total t) : Accepts t 0 := by
  intro args len _
  cases List.length_eq_zero_iff.mp len
  exact h

theorem Accepts.unary {k m A} (h : ∀ x, Total x → Total (Yuta.Term.subst [x] t)) :
    Accepts (.lam k m A t) 1 := by
  rintro (_|⟨x,(_|_)⟩) len args <;> simp only [List.length_cons,List.length_nil] at len <;> try omega
  exact Total.beta (h x (args x (List.mem_cons_self ..)))

-- A binary method which forwards the inductive hypothesis. The annotation
-- of its second binder can depend on the first argument.
theorem Accepts.forward {A B} (h : ∀ x, Total x → Total (Yuta.Term.subst [x] B)) :
    Accepts (.lam .once .index A (.lam .once lin B (.var 0))) 2 := by
  rintro (_|⟨x,(_|⟨y,(_|_)⟩)⟩) len args <;> simp only [List.length_cons,List.length_nil] at len <;> try omega
  obtain ⟨v,hv,go⟩ := h x (args x (by simp))
  obtain ⟨z,hz,gy⟩ := args y (by simp)
  let f := app (.lam .once .index A (.lam .once lin B (.var 0))) x
  have first : step f = some (.lam .once lin (Yuta.Term.subst [x] B) (.var 0)) := by
    simp [f,step,← runPlug,up]
  have second : step (.app (.lam .once lin v (.var 0)) z) = some z := by
    rw [step,← runPlug,runVar]; rfl
  have lf : Star f (.lam .once lin v (.var 0)) :=
    .cons (headPar first) (go.map (.lam .once lin · (.var 0)) (fun r => .lam r (.same _)))
  exact ⟨z,hz,(Compute.starApp lf gy).trans (.cons (headPar second) .refl)⟩

#print axioms Accepts.forward
end Yuta.Metatheory.Termination

namespace Yuta.Metatheory.Termination
open Yuta.Term Expr

-- Instantiation without any user-supplied termination assumption. For a
-- base tag and a single recursive field, the second arm forwards the IH.
def iterate (key : String) : Nat → Expr
  | 0 => .intro key 0 []
  | n+1 => .intro key 1 [iterate key n]

def foldArms (key : String) : List Expr :=
  [.intro key 0 [], .lam .once .index (.fam key []) (.lam .once lin (.fam key []) (.var 0))]

theorem iterateTotal (key : String) (n : Nat) :
    Total (.elim key [[],[true]] (.lam .many .index (.fam key []) (.fam key []))
      (foldArms key) (iterate key n)) := by
  have tree : Tree key [[],[true]] (foldArms key) (iterate key n) := by
    induction n with
    | zero => exact .node (arm := .intro key 0 []) rfl rfl .nil
    | succ n ih =>
      exact .node (bits := [true]) (arm := .lam .once .index (.fam key [])
        (.lam .once lin (.fam key []) (.var 0))) rfl rfl (.recur ih .nil)
  have arms : Arms [[],[true]] (foldArms key) := by
    rintro (_|_|j) bits arm route found
    · simp [foldArms] at route found
      subst bits; subst arm
      exact .nullary (.intro (by simp [AllTotal]))
    · simp [foldArms] at route found
      subst bits; subst arm
      apply Accepts.forward
      intro x _
      simp only [Yuta.Term.subst,mapVars,List.map_nil]
      exact .fam (by simp [AllTotal])
    · simp at route
  exact (recursiveTotal _ arms tree).2

#print axioms iterateTotal
end Yuta.Metatheory.Termination
