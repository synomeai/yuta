/-! Experimental consumers of the placed term. The reference kernel adapter
supplies these operations to the same recursion as the slot machine. -/
def erased : Expr → Prop
  | .univ _ | .pi .. | .sigma .. | .fam .. => True
  | _ => False

/-- Operations supplied when consuming a successful result. Neither
the checker nor the choice of recursive premises takes a target. -/
structure Target (C : Sig → Ctx → Expr → Type) where
  variableCode : ∀ {s g} (i : Nat), C s g (.var i)
  weaken : ∀ {s g t} (a : Binder), C s g t → C s (a::g) (lift 1 t)
  erasedHead : ∀ {s g} (t), erased t → C s g t
  lambda : ∀ {s g k b a e}, Tidy s → C s (⟨b,a⟩::g) e → C s g (.lam k b a e)
  application : ∀ {s g f x k b a e}, Tidy s → Types s g f (.pi k b a e) →
    C s g f → C s g x → C s g (.app f x)
  pair : ∀ {s g a x y b c A B}, Join a (.sigma b c A B) →
    C s g x → C s g y → C s g (.pack a x y)
  decompose : ∀ {s g x b c a e motive body}, Tidy s → Types s g x (.sigma b c a e) →
    C s g x → C s (⟨c,e⟩::⟨b,a⟩::g) body → C s g (.split x motive body)
  node : ∀ {s g} (k : String) (i : Nat) {xs f row}, s.find k = some f →
    f.shape.rows[i]? = some row → Each (C s g) xs → C s g (.intro k i xs)
  dispatch : ∀ {s g} (k : String) (p : Routes) (m : Expr) {bs x f},
    s.find k = some f → Each (C s g) bs → C s g x → C s g (.elim k p m bs x)

variable {C : Sig → Ctx → Expr → Type}

abbrev Bindings (C : Sig → Ctx → Expr → Type) (s : Sig) (S : Scope) := ∀ i, C s S.ctx (S.sub i)

def Bindings.bind (op : Target C) (env : Bindings C s S) (a : Binder) : Bindings C s (S.bind a)
  | 0 => op.variableCode 0
  | i+1 => op.weaken a (env i)

def Bindings.put (env : Bindings C s S) (b : Grant) (x : C s S.ctx t) : Bindings C s (S.put b t)
  | 0 => x
  | i+1 => env i

/-- A local request, with its answer type fixed by the caller. There is
no recursive syntax here. Only the selected operation is evaluated. -/
inductive Demand (D : Fams) (S : Scope) (t : Expr) : Type → Type 1 where
  | use (live : Bool) : Demand D S t (Paid (Admit D S live t))
  | emit {C : Sig → Ctx → Expr → Type} (op : Target C) (env : Bindings C D.sig S) :
      Demand D S t (C D.sig S.ctx (S.at_ t))

/-- The emitting projection keeps both usage and code available.
There is one continuation, with no target or evaluation order fixed yet. -/
structure Visit (D : Fams) (S : Scope) (t : Expr) where
  out : Expr
  eq : out = S.at_ t
  ty : Expr
  typed : Types D.sig S.ctx out ty
  formed : TypeOf D.sig S.ctx ty
  resume : ∀ {R}, Demand D S t R → R

@[inline] def Visit.good (v : Visit D S t) : Good D S t :=
  ⟨v.out,v.eq,v.ty,v.typed,v.formed,fun live => v.resume (.use live)⟩

-- Only a consumer of executable code needs the continuation.
-- The other branch stores the original Good directly.
def View (emit : Bool) (D : Fams) (S : Scope) (t : Expr) : Type 1 :=
  if emit then Visit D S t else ULift (Good D S t)

variable {emit : Bool}

@[inline] def View.good : {e : Bool} → View e D S t → Good D S t
  | false, v => v.down
  | true, v => Visit.good v

@[inline] def View.full (v : View emit D S t) (h : emit = true) : Visit D S t :=
  by subst emit; exact v

inductive Checked (emit : Bool) (D : Fams) (S : Scope) (t : Expr) where
  | no (bad : ¬ OneContext.Fine D S t)
  | yes (v : View emit D S t)

@[inline] def Checked.forget : Checked emit D S t → OneContext.Walk D S t
  | .yes v => .yes v.good
  | .no bad => .no bad

@[inline] def attach (w : OneContext.Walk D S t)
    (make : emit = true → Has D.sig S.ctx (S.at_ t) → ∀ (C : Sig → Ctx → Expr → Type),
      Target C → Bindings C D.sig S → C D.sig S.ctx (S.at_ t)) : Checked emit D S t :=
  match w with
  | .no bad => .no bad
  | .yes info => .yes (by
      cases emit
      · exact ULift.up info
      · exact (⟨info.out,info.eq,info.ty,info.typed,info.formed,by
          intro R req
          cases req with
          | use live => exact info.use live
          | emit op env => exact make rfl info.has _ op env⟩ : Visit D S t))

/-- The two observations characterize the whole continuation, including
both liveness settings and all future choices of target and environment. -/
theorem Visit.reconstruct (v : Visit D S t) :
    attach (emit := true) (.yes v.good) (fun _ _ _ op env => v.resume (.emit op env)) = .yes v := by
  cases v with
  | mk out eq ty typed formed resume =>
    apply congrArg (fun (f : ∀ {R : Type}, Demand D S t R → R) =>
      Checked.yes (emit := true) (⟨out,eq,ty,typed,formed,f⟩ : Visit D S t))
    funext R req
    cases req <;> rfl

structure Fields (D : Fams) (S : Scope) (xs : List Expr) where
  ys : List Expr
  eq : ys = xs.map S.at_
  codes : ∀ {C : Sig → Ctx → Expr → Type}, Target C →
    Bindings C D.sig S → Each (C D.sig S.ctx) ys

inductive Batch (emit : Bool) (D : Fams) (S : Scope) (xs : List Expr) where
  | no (bad : ¬ ∀ x ∈ xs, OneContext.Fine D S x)
  | yes (infos : Each (Good D S) xs)
      (extra : if emit then Fields D S xs else PUnit)

-- No expanded indices or code list in the checking projection.
@[inline] def combine {x : Expr} {xs : List Expr} (v : Checked emit D S x)
    (rest : Batch emit D S xs) : Batch emit D S (x::xs) :=
    match v with
    | .no bad => .no fun h => bad (h _ (List.mem_cons_self ..))
    | .yes info =>
      match rest with
      | .no bad => .no fun h => bad fun y e => h y (List.mem_cons_of_mem _ e)
      | .yes ws more =>
        .yes (.cons info.good ws) (by
          cases emit
          · exact PUnit.unit
          · change Visit D S x at info
            change Fields D S xs at more
            exact (⟨info.out :: more.ys, by rw [info.eq,more.eq]; rfl,
              fun {_} op env => .cons (info.eq.symm ▸ info.resume (.emit op env))
                (more.codes op env)⟩ : Fields D S (x::xs)))

/-- Read back the very answer provided to the usage rule. Its proof
ensures that no fallback, inference pass or second normalization is needed. -/
def premise {P : M1.Total.Rule Expr} (q : M1.Total.Real P) (h : q.run.isSome) :
    {e // P e} :=
  ⟨q.run.get h, (q.iff_run _).mp (Option.some_get h).symm⟩

-- Successful checking rules out every other normal form. Discharge
-- these cases once, before any consumer (including a product) runs.
def emitApp {g f x} (op : Target C) (ok : Tidy s) (hd : {e // Head s g f e})
    (valid : Has s g (.app f x)) (u : C s g f) (v : C s g x) : C s g (.app f x) := by
  obtain ⟨e,h⟩ := hd
  have shape : ∃ k b a body, e = .pi k b a body := by
    obtain ⟨_,_,_,_,pj,_⟩ := needs valid.choose_spec
    obtain ⟨_,l,r⟩ := typeUnique h.2.1 pj
    obtain ⟨_,_,eq,_,_⟩ := r.pi
    exact ⟨_,_,_,_,(h.2.2 l).trans eq⟩
  cases e <;> first | exact op.application ok h.2.1 u v | (exfalso; obtain ⟨_,_,_,_,bad⟩ := shape; cases bad)

@[specialize emit] def applyW (ok : Ready D.sig) (n : Known D S) {f x}
    (no : IsLambda f = false) : Checked emit D S f → Checked emit D S x → Checked emit D S (.app f x)
  | .no bad,_ => .no fun h => bad (fineApp no h).1
  | _,.no bad => .no fun h => bad (fineApp no h).2
  | .yes a,.yes b =>
    let q := Thunk.mk fun _ => headR ok n.formed a.good.ans
    attach (paidApp ok n.formed no a.good b.good q) fun on valid _ op env => by
      rw [atApp no,← b.good.eq] at valid ⊢
      have cb := (b.full on).resume (.emit op env)
      rw [← b.good.eq] at cb
      have hd := premise q.get rfl
      rw [a.good.eq] at hd
      exact emitApp op ok.tidy hd valid ((a.full on).resume (.emit op env)) cb

private def emptyFields : Fields D S [] := ⟨[],rfl,fun {_} _ _ => .nil⟩
abbrev Written (D : Fams) (S : Scope) (t : Expr) :=
  ∀ (C : Sig → Ctx → Expr → Type), Target C → Bindings C D.sig S → C D.sig S.ctx (S.at_ t)

private def writeAbsent (h : erased t) : Written D S t :=
  fun _ op env => op.erasedHead _ (by cases t <;> first | trivial | contradiction)

private def writeVar (i : Nat) : Written D S (.var i) :=
  fun _ _ env => env i

private def writeLam {k b a e A} (_ok : Tidy D.sig) (_eq : A = S.at_ a)
    (y : Visit D (S.bind ⟨b,A⟩) e) : Written D S (.lam k b a e) :=
  fun _ op env => by
    rw [atLam,← _eq]
    exact op.lambda _ok (y.resume (.emit op (env.bind op _)))

private def writeRedex {k b a e x X} (eq : X = S.at_ x)
    (y : Visit D (S.put b X) e) (v : Visit D S x) : Written D S (.app (.lam k b a e) x) :=
  fun _ op env => by
    subst X
    rw [atRedex]
    exact y.resume (.emit op (env.put b (v.resume (.emit op env))))

private def writePair {a x y b c A E} (j : Join (S.at_ a) (.sigma b c A E))
    (u : Visit D S x) (v : Visit D S y) : Written D S (.pack a x y) :=
  fun _ op env => by
    rw [atPack]
    exact op.pair j (u.resume (.emit op env)) (v.resume (.emit op env))

private def writeSplit {x m t b c A B} (_ok : Tidy D.sig) (_j : Types D.sig S.ctx (S.at_ x) (.sigma b c A B))
    (u : Visit D S x) (v : Visit D ((S.bind ⟨b,A⟩).bind ⟨c,B⟩) t) : Written D S (.split x m t) :=
  fun _ op env => by
    rw [atSplit (.index (.sigma b c A B)) ⟨b,A⟩ ⟨c,B⟩]
    exact op.decompose _ok _j (u.resume (.emit op env)) (v.resume (.emit op ((env.bind op _).bind op _)))

private def writeNode {k i xs f row} (found : D.sig.find k = some f) (tag : f.shape.rows[i]? = some row)
    (cs : Fields D S xs) : Written D S (.intro k i xs) :=
  fun _ op env => by
    rw [atIntro,← cs.eq]
    exact op.node k i found tag (cs.codes op env)

private def writeElim {k p m bs x} (_h : Has D.sig S.ctx (S.at_ (.elim k p m bs x)))
    (cs : Fields D S bs) (u : Visit D S x) : Written D S (.elim k p m bs x) :=
  fun _ op env => by
    rw [atElim,← cs.eq] at _h ⊢
    match key : D.sig.find k with
    | none => exact False.elim (by obtain ⟨_,_,_,h,_⟩ := declNeeds _h; rw [key] at h; contradiction)
    | some f => exact op.dispatch k p _ key (cs.codes op env) (u.resume (.emit op env))

private def plainView (w : Good D S t) : View false D S t := ULift.up w
