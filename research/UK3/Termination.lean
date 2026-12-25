import research.UK3.ClosedEvaluation

namespace UK3.Termination
open UK2 Expr

-- Scope alone does not rule out a negative recursively stored field.
-- A forged cache exposes D = roll (D → D) and permits self-application.
namespace Negative
def D := fam "D" []
def F := pi .once (.pass .reuse) D D
def bad : Env := { families := [("D",true,⟨[],[⟨[.stored ⟨lin,F⟩],[]⟩]⟩)], data := ["D"] }
def motive := lam .many .index D D
def arm (x : Expr) := lam .once lin F (app (.var 0) x)
def unroll (x y : Expr) := elim "D" [[false]] motive [arm y] x
def fn := lam .once (.pass .reuse) D (unroll (.var 0) (.var 1))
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
theorem timesOut (n : Nat) : norm n loop = .error conversionExhausted := by
  suffices norm n loop = .error conversionExhausted ∧ norm n mid = .error conversionExhausted ∧
      norm n last = .error conversionExhausted from this.1
  induction n with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ n ih =>
    constructor
    · rw [norm.eq_def]; simp only [beta]; exact ih.2.1
    constructor
    · rw [norm.eq_def]; simp only [iota]; exact ih.2.2
    · rw [norm.eq_def]; simp only [recur]; exact ih.1

theorem scopeOK : bad.scoped = true := by
  simp [bad,Env.scoped,familyScoped,scopedTel,fixedAt,rowClosed,motiveTy,D,F,Field.binding,mapVars]

theorem rejected : bad.audit true = .error "unknown family D" := by rfl

def field : Binder := ⟨lin,F⟩
def row : Row := ⟨[.stored field],[]⟩
def decl : Family := ⟨[],[row]⟩
theorem found : family bad "D" = .ok decl := rfl
theorem dType (g : Ctx) : Judges bad g D (.univ 0) := .fam found .nil
theorem fType (g : Ctx) : Judges bad g F (.univ 0) := .pi (dType _) (dType _)

theorem dSub (xs : List Expr) : UK2.subst xs D = D := by simp [D,UK2.subst,mapVars]
theorem fSub (xs : List Expr) : UK2.subst xs F = F := by simp [D,F,UK2.subst,mapVars]
theorem fUnroll (x : Expr) : Par (app motive x) D := by
  rw [← dSub [x]]
  exact .beta (.same _) (.same _)

theorem typedFn : Judges bad [] fn F := by
  let g : Ctx := [⟨.pass .reuse,D⟩]
  have x : Judges bad g (.var 0) D := by
    have h : lift 1 D = D := by simp [D,lift,mapVars]
    exact h ▸ (Judges.var (d := bad) (g := g) (i := 0) (b := ⟨.pass .reuse,D⟩) rfl)
  have y : Judges bad (field::g) (.var 1) D := by
    have h : lift 2 D = D := by simp [D,lift,mapVars]
    exact h ▸ (Judges.var (d := bad) (g := field::g) (i := 1) (b := ⟨.pass .reuse,D⟩) rfl)
  have z : Judges bad (field::g) (.var 0) F := by
    have h : lift 1 F = F := by simp [D,F,lift,mapVars]
    exact h ▸ (Judges.var (d := bad) (g := field::g) (i := 0) (b := field) rfl)
  have body : Judges bad (field::g) (.app (.var 0) (.var 1)) D := by
    have j := Judges.app z (View.refl (a := F)) (.cons (by rw [dSub]; exact y) .nil)
    rw [dSub] at j
    exact j
  let s : Branch := {ctx := [field],originals := [.var 0],slots := [.var 0]}
  have layoutOK : branchScope "D" row [false] motive = .ok s := by
    simp [branchScope,buildScope,grow,row,Field.binding,Branch.push,Branch.arg,field,fSub,layout]
    rfl
  have goalEq : s.expected "D" 0 row motive =
      pi .once lin F (app motive (intro "D" 0 [.var 0])) := by
    simp [s,Branch.expected,Branch.goal,row,field,motive,D,lift,mapVars,apps]
  have a : Judges bad g (arm (.var 1)) (s.expected "D" 0 row motive) := by
    rw [goalEq]
    exact .lam (fType _) (body.cast (fUnroll _).join.symm)
  have j : Judges bad g (unroll (.var 0) (.var 1)) (app motive (.var 0)) :=
    .elim found rfl rfl (.lam (dType _) (dType _)) x .refl (.branch layoutOK a .empty)
  exact .lam (dType _) (j.cast (fUnroll _).join)

theorem typed : Judges bad [] loop D := by
  have z : Judges bad [] arg D :=
    .intro found (row := row) rfl (.cons (by simpa [row,field,Field.binding] using typedFn) .nil)
  have j := Judges.app typedFn (View.refl (a := F)) (.cons (by rw [dSub]; exact z) .nil)
  rw [dSub] at j
  exact j
end Negative

-- Totality refers to the actual normalizer, including normalization of
-- annotations. The same answer must be obtained at every sufficient fuel.
def Total (t : Expr) := ∃ u b, normal u = true ∧ ∀ n ≥ b, norm n t = .ok u
def AllTotal (xs : List Expr) := ∀ x ∈ xs, Total x

theorem insufficient : ¬ (∀ {d t a}, Env.scoped d = true → Judges d [] t a → Total t) := by
  intro h
  obtain ⟨_,n,_,p⟩ := h Negative.scopeOK Negative.typed
  have eq := p n (Nat.le_refl n)
  rw [Negative.timesOut] at eq
  contradiction

section
variable {a b t u x y : Expr} {xs : List Expr}

theorem Total.head (red : step t = some u) (h : Total u) : Total t := by
  obtain ⟨w,c,h,p⟩ := h
  refine ⟨w,c+1,h,?_⟩
  rintro (_|n) le
  · omega
  rw [norm.eq_def]
  simp only [red]
  exact p n (by omega)

theorem Total.beta {k m} (h : Total (UK2.subst [x] t)) :
    Total (.app (.lam k m a t) x) := .head rfl h

theorem Total.unpack (h : Total (UK2.subst [y,x] t)) :
    Total (.split (.pack a x y) b t) := .head rfl h

theorem Total.identity {k m} (h : Total x) : Total (.app (.lam k m a (.var 0)) x) := by
  apply Total.beta
  rw [← runPlug,runVar]; exact h

theorem Total.var (i) : Total (.var i) :=
  ⟨.var i,1,by rw [normal],by rintro (_|n) l; omega; rfl⟩

theorem Total.univ (i) : Total (.univ i) :=
  ⟨.univ i,1,by rw [normal],by rintro (_|n) l; omega; rfl⟩

theorem Total.pi {k m} (h : Total a) (r : Total t) : Total (.pi k m a t) := by
  obtain ⟨a',i,p,q⟩ := h
  obtain ⟨t',j,s,w⟩ := r
  refine ⟨.pi k m a' t',max i j + 1,by simp [normal,p,s],?_⟩
  rintro (_|n) l
  · omega
  simp [norm,step,q n (by omega),w n (by omega)]; rfl

theorem Total.sigma {m c} (h : Total a) (r : Total t) : Total (.sigma m c a t) := by
  obtain ⟨a',i,p,q⟩ := h
  obtain ⟨t',j,s,w⟩ := r
  refine ⟨.sigma m c a' t',max i j + 1,by simp [normal,p,s],?_⟩
  rintro (_|n) l
  · omega
  simp [norm,step,q n (by omega),w n (by omega)]; rfl

theorem Total.lam {k m} (h : Total a) (r : Total t) : Total (.lam k m a t) := by
  obtain ⟨a',i,p,q⟩ := h
  obtain ⟨t',j,s,w⟩ := r
  refine ⟨.lam k m a' t',max i j + 1,by simp [normal,p,s],?_⟩
  rintro (_|n) l
  · omega
  simp [norm,step,q n (by omega),w n (by omega)]; rfl

theorem Total.pack (h : Total a) (r : Total x) (s : Total y) : Total (.pack a x y) := by
  obtain ⟨a',i,p,q⟩ := h
  obtain ⟨x',j,px,qx⟩ := r
  obtain ⟨y',k,py,qy⟩ := s
  refine ⟨.pack a' x' y',max i (max j k) + 1,by simp [normal,p,px,py],?_⟩
  rintro (_|n) l
  · omega
  simp [norm,step,q n (by omega),qx n (by omega),qy n (by omega)]; rfl

theorem AllTotal.uniform (h : AllTotal xs) :
    ∃ ys c, (ys.map normal).all id = true ∧ ∀ n ≥ c, xs.mapM (norm n) = .ok ys := by
  induction xs with
  | nil => exact ⟨[],0,rfl,fun _ _ => rfl⟩
  | cons x xs ih =>
    obtain ⟨y,i,p,q⟩ := h x (List.mem_cons_self ..)
    obtain ⟨ys,j,r,s⟩ := ih (fun _ ha => h _ (List.mem_cons_of_mem _ ha))
    refine ⟨y::ys,max i j,by simp [p,r],?_⟩
    intro n le
    simp [List.mapM_cons,q n (by omega),s n (by omega)]; rfl

theorem Total.intro {key tag} (h : AllTotal xs) : Total (.intro key tag xs) := by
  obtain ⟨ys,i,p,q⟩ := h.uniform
  refine ⟨.intro key tag ys,i+1,by simp [normal,p],?_⟩
  rintro (_|n) l
  · omega
  simp [norm,step,q n (by omega)]; rfl

theorem Total.fam {key} (h : AllTotal xs) : Total (.fam key xs) := by
  obtain ⟨ys,i,p,q⟩ := h.uniform
  refine ⟨.fam key ys,i+1,by simp [normal,p],?_⟩
  rintro (_|n) l
  · omega
  simp [norm,step,q n (by omega)]; rfl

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
    ∃ u b, normal u = true ∧ Judges d q.ctx u q.expected ∧
      ∀ n ≥ b, norm n (.elim key p m bs t) = .ok u := by
  obtain ⟨u,b,h,go⟩ := (recursiveTotal m arms data).2
  exact ⟨u,b,h,checkedNorm checked (go b (Nat.le_refl _)),go⟩

#print axioms insufficient
#print axioms typedFold

-- Every already normal term can be read back at some finite fuel.
theorem readback (h : normal t = true) : ∃ b, ∀ n ≥ b, norm n t = .ok t := by
  induction t using Expr.rec (motive_2 := fun xs => (xs.map normal).all id = true →
    ∃ b, ∀ n ≥ b, xs.mapM (norm n) = .ok xs) with
  | univ | var => exact ⟨1,by rintro (_|n) le; omega; rfl⟩
  | global => simp [normal] at h
  | nil => exact ⟨0,fun _ _ => rfl⟩
  | cons _ _ l r =>
    rename_i h
    simp only [List.map_cons,List.all_cons,id_eq,Bool.and_eq_true] at h
    obtain ⟨i,u⟩ := l h.1
    obtain ⟨j,v⟩ := r h.2
    refine ⟨max i j,?_⟩
    intro n le
    simp [List.mapM_cons,u n (by omega),v n (by omega)]; rfl
  | pi _ _ _ _ l r | sigma _ _ _ _ l r | lam _ _ _ _ l r =>
    simp only [normal,Bool.and_eq_true] at h
    obtain ⟨i,u⟩ := l h.1
    obtain ⟨j,v⟩ := r h.2
    refine ⟨max i j+1,?_⟩
    rintro (_|n) le
    · omega
    simp [norm,step,u n (by omega),v n (by omega)]; rfl
  | app f x l r =>
    have e := headStable _ h
    simp only [normal,Bool.and_eq_true] at h
    obtain ⟨i,u⟩ := l h.1.2
    obtain ⟨j,v⟩ := r h.2
    refine ⟨max i j+1,?_⟩
    rintro (_|n) le
    · omega
    rw [norm.eq_def]
    simp only [e,u n (by omega),v n (by omega),pureOK,bindOK]
    exact ⟨_,rfl,_,rfl,_,rfl,by rw [e]; rfl⟩
  | intro _ _ _ l | fam _ _ l =>
    obtain ⟨i,u⟩ := l (by simpa only [normal] using h)
    refine ⟨i+1,?_⟩
    rintro (_|n) le
    · omega
    simp [norm,step,u n (by omega)]; rfl
  | pack _ _ _ l r s =>
    simp only [normal,Bool.and_eq_true] at h
    obtain ⟨i,u⟩ := l h.1.1
    obtain ⟨j,v⟩ := r h.1.2
    obtain ⟨k,w⟩ := s h.2
    refine ⟨max i (max j k)+1,?_⟩
    rintro (_|n) le
    · omega
    simp [norm,step,u n (by omega),v n (by omega),w n (by omega)]; rfl
  | split _ _ _ l r s | elim _ _ _ _ _ l r s =>
    have e := headStable _ h
    simp only [normal,Bool.and_eq_true] at h
    obtain ⟨i,u⟩ := l h.1.1.2
    obtain ⟨j,v⟩ := r h.1.2
    obtain ⟨k,w⟩ := s h.2
    refine ⟨max i (max j k)+1,?_⟩
    rintro (_|n) le
    · omega
    rw [norm.eq_def]
    simp only [e,u n (by omega),v n (by omega),w n (by omega),pureOK,bindOK]
    exact ⟨_,rfl,_,rfl,_,rfl,_,rfl,by rw [e]; rfl⟩

theorem Total.ofNormal (h : normal t = true) : Total t := by
  obtain ⟨b,hb⟩ := readback h
  exact ⟨t,b,h,hb⟩

theorem Accepts.nullary (h : Total t) : Accepts t 0 := by
  intro args len _
  cases List.length_eq_zero_iff.mp len
  exact h

theorem Accepts.unary {k m A} (h : ∀ x, Total x → Total (UK2.subst [x] t)) :
    Accepts (.lam k m A t) 1 := by
  rintro (_|⟨x,(_|_)⟩) len args <;> simp only [List.length_cons,List.length_nil] at len <;> try omega
  exact Total.beta (h x (args x (List.mem_cons_self ..)))

-- A binary method which forwards the inductive hypothesis. The annotation
-- of its second binder can depend on the first argument.
theorem Accepts.forward {A B} (h : ∀ x, Total x → Total (UK2.subst [x] B)) :
    Accepts (.lam .once .index A (.lam .once lin B (.var 0))) 2 := by
  rintro (_|⟨x,(_|⟨y,(_|_)⟩)⟩) len args <;> simp only [List.length_cons,List.length_nil] at len <;> try omega
  obtain ⟨v,i,hv,go⟩ := h x (args x (by simp))
  obtain ⟨z,j,hz,gy⟩ := args y (by simp)
  obtain ⟨k,gz⟩ := readback hz
  let f := app (.lam .once .index A (.lam .once lin B (.var 0))) x
  have first : step f = some (.lam .once lin (UK2.subst [x] B) (.var 0)) := by
    simp [f,step,← runPlug,up]
  have second : step (.app (.lam .once lin v (.var 0)) z) = some z := by
    rw [step,← runPlug,runVar]; rfl
  refine ⟨z,max i (max j k)+4,hz,?_⟩
  rintro (_|n) le
  · omega
  have lf : norm n f = .ok (.lam .once lin v (.var 0)) := by
    match n with
    | 0 | 1 | 2 => omega
    | r+3 =>
      rw [norm.eq_def]
      simp only [first]
      rw [norm.eq_def]
      simp only [step,bindOK,pureOK]
      exact ⟨_,go (r+1) (by omega),.var 0,rfl,_,rfl,rfl⟩
  change norm (n+1) (.app f y) = .ok z
  rw [norm.eq_def]
  have e : step (.app f y) = none := rfl
  simp only [e,bindOK,pureOK]
  exact ⟨_,lf,_,gy n (by omega),_,rfl,by rw [second]; exact gz n (by omega)⟩

#print axioms readback
#print axioms Accepts.forward
end UK3.Termination

namespace UK3.Termination.Negative
open UK2 Expr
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
end UK3.Termination.Negative

namespace UK3.Termination
open UK2 Expr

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
      simp only [UK2.subst,mapVars,List.map_nil]
      exact .fam (by simp [AllTotal])
    · simp at route
  exact (recursiveTotal _ arms tree).2

#print axioms iterateTotal
end UK3.Termination
