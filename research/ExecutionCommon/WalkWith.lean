import Yuta.Kernel.OneContext.Walk
namespace OneContext
section
open UK2 UK3 Expr Param Via
open M1.Total (Each yields)
variable {D : Fams} {S : Scope} (ok : Ready D.sig) (w : Formed D.sig S.ctx)
include ok w
-- Shared demand premises. A single lazy answer serves both Via and the
-- consumer. Neither the normal form nor child syntax is reconstructed.
@[inline] def paidApp {f x : Expr} (no : IsLambda f = false) (f' : Good D S f) (x' : Good D S x)
    (head : Thunk (M1.Total.Real (Head D.sig S.ctx f'.out))) : Walk D S (.app f x) :=
    finish (out := .app f'.out x'.out) (by rw [atApp no,f'.eq,x'.eq]) (settle ok w (applyChecked ok w f'.ans x'.ans)) fun _ live =>
      recast (piR head.get fun b => seq (f'.use live) fun u' u _ => seq (x'.use (live && b.consumes)) fun v' v _ =>
        guardR (givesAt ok w b x'.eq ⟨_,x'.typed⟩) fun _ => done (x := plus u (times b.weight v)) (u'.add (v'.times b.weight)) (by subst_vars; simp only [Sparse.denAdd,Sparse.denTimes])) (by
        intro z
        constructor
        · intro h
          obtain ⟨k,b,a,e,⟨_,j,_⟩,u,p,v,q,g,r⟩ := M1.Total.viaPi_inv h
          unfold yields at r; subst r
          exact .app no (f'.eq ▸ j) p q g
        · intro h
          cases h with
          | redex => cases no
          | app _ j p q g =>
            obtain ⟨_,_,hd⟩ := headPi ok w f'.typed f'.formed (f'.eq ▸ j)
            exact ⟨_,hd,_,p,_,q,g,rfl⟩)

@[inline] def paidPair {a x y : Expr} (a' : Good D S a) (l : Nat) (j : Types D.sig S.ctx a'.out (.univ l))
    (x' : Good D S x) (y' : Good D S y)
    (head : Thunk (M1.Total.Real (Normal D.sig S.ctx a'.out))) : Walk D S (.pack a x y) :=
    finish (out := .pack a'.out x'.out y'.out) (by rw [atPack,a'.eq,x'.eq,y'.eq])
      (packChecked ok w (.yes l j) x'.ans y'.ans) fun _ live =>
      recast (pairR head.get fun b c _ _ => seq (a'.use false) fun _ _ _ => seq (x'.use (live && b.consumes)) fun u' u _ =>
        seq (y'.use (live && c.consumes)) fun v' v _ => guardR (givesAt ok w b x'.eq ⟨_,x'.typed⟩) fun _ => guardR (givesAt ok w c y'.eq ⟨_,y'.typed⟩) fun _ =>
        done (x := plus (times b.weight u) (times c.weight v)) ((u'.times b.weight).add (v'.times c.weight)) (by subst_vars; simp only [Sparse.denAdd,Sparse.denTimes])) (by
        intro z
        constructor
        · intro h
          obtain ⟨b,c,_,_,⟨_,_,r,_⟩,_,p,u,q,v,s,g,g',e⟩ := M1.Total.viaPair_inv h
          unfold yields at e; subst e
          exact .pack (a'.eq ▸ r.join) p q s g g'
        · intro h
          cases h with
          | pack r p q s g g' =>
            obtain ⟨_,_,n⟩ := normalSigma ok w ⟨l,j⟩ (a'.eq ▸ r)
            exact ⟨_,n,_,p,_,q,_,s,g,g',rfl⟩)

-- End shared demand premises.
end
namespace WalkWith
open UK2 UK3 Param
open YutaUsage (Mode)
open M1.Total (Each)
variable {D : Fams} {S : Scope} {s : Sig} {t : Expr}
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

def Bindings.put (env : Bindings C s S) (b : Mode) (x : C s S.ctx t) : Bindings C s (S.put b t)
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
-- Shared walk recursion
def withPair {g a x y} {R : Type _} (hd : {e // Normal s g a e})
    (valid : Has s g (.pack a x y)) (k : ∀ {b c A E}, Join a (.sigma b c A E) → R) : R := by
  obtain ⟨e,h⟩ := hd
  have shape : ∃ b c A B, e = .sigma b c A B := by
    obtain ⟨_,_,_,_,orig,_⟩ := (packNeeds valid).2
    obtain ⟨_,l,r⟩ := orig.symm.trans h.2.2.1.join
    obtain ⟨_,_,eq,_,_⟩ := l.sigma
    exact ⟨_,_,_,_,(h.2.2.2 r).trans eq⟩
  cases e <;> first | exact k h.2.2.1.join | (exfalso; obtain ⟨_,_,_,_,bad⟩ := shape; cases bad)

def Batch.forget {xs} : Batch emit D S xs → Goods D S xs
  | .yes infos _ => .yes infos
  | .no bad => .no bad

-- Thread the table through siblings, retaining the same field multiplicity.
@[specialize emit] def batch {σ : Type} : (xs : List Expr) →
    (∀ x ∈ xs, σ → Checked emit D S x × σ) → σ → Batch emit D S xs × σ
  | [],_,st => (.yes .nil (by
      cases emit
      · exact PUnit.unit
      · exact (emptyFields : Fields D S [])), st)
  | x::xs,f,st =>
    let a := f x (List.mem_cons_self ..) st
    let b := batch xs (fun y h => f y (List.mem_cons_of_mem x h)) a.2
    (combine a.1 b.1,b.2)

-- The pure projection of the same field traversal is used in proofs.
def collect (xs : List Expr) (f : ∀ x ∈ xs, Checked emit D S x) : Batch emit D S xs :=
  (batch xs (fun x h s => (f x h,s)) ()).1

private theorem collect_cons (x : Expr) (xs : List Expr) (f : ∀ y ∈ x::xs, Checked emit D S y) :
    collect (x::xs) f = combine (f x (List.mem_cons_self ..))
      (collect xs (fun y h => f y (List.mem_cons_of_mem x h))) := by
  unfold collect
  rw [batch]

@[inline] def fieldsOf {xs : List Expr} (on : emit = true)
    (more : if emit then Fields D S xs else PUnit) : Fields D S xs := by
  subst emit; exact more

@[inline] def regular {σ : Type} (ok : Ready D.sig) (n : Known D S) {f x : Expr}
    (h : IsLambda f = false)
    (go : ∀ y, sizeOf y < sizeOf (.app f x : Expr) → σ → Checked emit D S y × σ)
    (st : σ) : Checked emit D S (.app f x) × σ :=
  let a := go f (by simp_wf; omega) st
  let b := go x (by simp_wf; omega) a.2
  (applyW ok n h a.1 b.1,b.2)

private def withRow {g k i xs} {R : Type _} (valid : Has s g (.intro k i xs))
    (cont : ∀ {f row}, s.find k = some f → f.shape.rows[i]? = some row → R) : R := by
  match key : s.find k with
  | none => exact False.elim (by obtain ⟨_,_,h,_⟩ := declNeeds valid; rw [key] at h; contradiction)
  | some f =>
    match tag : f.shape.rows[i]? with
    | none => exact False.elim (by
        obtain ⟨_,_,h,t,_⟩ := declNeeds valid
        cases key.symm.trans h
        rw [tag] at t
        contradiction)
    | some row => exact cont key tag

-- Only children in the same scope exchange state. Under a binder or a
-- substitution the caller supplies a computation at the new Known index.
@[specialize emit] def rule {σ : Type} (emit : Bool) (ok : Ready D.sig)
    (n : Known D S) : (t : Expr) →
    (∀ x, sizeOf x < sizeOf t → σ → Checked emit D S x × σ) →
    (∀ {R : Scope}, Known D R → ∀ x, sizeOf x < sizeOf t → Checked emit D R x) →
    σ → Checked emit D S t × σ
  | .univ l,_,_,st =>
    let answer : Checked emit D S (.univ l) :=
      attach (univW l) fun _ _ => writeAbsent (t := .univ l) trivial
    (answer,st)
  | .var i,_,_,st =>
    let answer : Checked emit D S (.var i) :=
      attach (varW n i) fun _ _ => writeVar i
    (answer,st)
  | .global _,_,_,st =>
    let answer : Checked emit D S (.global _) :=
      .no fun ⟨_,_,_,h⟩ => nomatch h
    (answer,st)
  | .pi k b a e,go,under,st =>
    let a₁ := go a (by simp_wf; omega) st
    let answer : Checked emit D S (.pi k b a e) :=
      match a₁.1.forget.sorted ok n.formed with
      | .no bad => .no fun h => bad (finePi h).1
      | .yes a' _ l j =>
        attach (piW ok n.formed a'.eq ⟨l,j⟩ l j a'.use
          ((under (n.bind ok ⟨b,a'.out⟩ ⟨l,j⟩) e (by simp_wf; omega)).forget.sorted ok
            (formedOn n.formed (b := ⟨b,_⟩) ⟨l,j⟩))) fun _ _ => writeAbsent (t := .pi k b a e) trivial
    (answer,a₁.2)
  | .sigma b c a e,go,under,st =>
    let a₁ := go a (by simp_wf; omega) st
    let answer : Checked emit D S (.sigma b c a e) :=
      match a₁.1.forget.sorted ok n.formed with
      | .no bad => .no fun h => bad (fineSigma h).1
      | .yes a' _ l j =>
        attach (sigmaW ok n.formed a'.eq ⟨l,j⟩ l j a'.use
          ((under (n.bind ok ⟨b,a'.out⟩ ⟨l,j⟩) e (by simp_wf; omega)).forget.sorted ok
            (formedOn n.formed (b := ⟨b,_⟩) ⟨l,j⟩))) fun _ _ => writeAbsent (t := .sigma b c a e) trivial
    (answer,a₁.2)
  | .fam k xs,go,_,st =>
    let fields := batch xs (fun x h => go x (by have := List.sizeOf_lt_of_mem h; simp_wf; omega)) st
    let answer : Checked emit D S (.fam k xs) :=
      attach (famW ok n.formed k fields.1.forget) fun _ _ => writeAbsent (t := .fam k xs) trivial
    (answer,fields.2)
  | .lam k b a e,go,under,st =>
    let a₁ := go a (by simp_wf; omega) st
    let answer : Checked emit D S (.lam k b a e) :=
      match a₁.1.forget.sorted ok n.formed with
      | .no bad => .no fun h => bad (fineLam h).1
      | .yes a' _ l j =>
        match under (n.bind ok ⟨b,a'.out⟩ ⟨l,j⟩) e (by simp_wf; omega) with
        | .no bad => .no fun h => bad (by rw [a'.eq]; exact (fineLam h).2)
        | .yes body =>
          attach (lamW ok n.formed a'.eq ⟨l,j⟩ l j a'.use (.yes body.good)) fun on _ =>
            writeLam ok.tidy a'.eq (body.full on)
    (answer,a₁.2)
  | .app (.lam k b a e) x,go,under,st =>
    let a₁ := go a (by simp_wf; omega) st
    let x₁ := go x (by simp_wf; omega) a₁.2
    let answer : Checked emit D S (.app (.lam k b a e) x) :=
      match a₁.1.forget.sorted ok n.formed with
      | .no bad => .no fun h => bad (fineRedex h).1
      | .yes a' _ l j =>
        match x₁.1 with
        | .no bad => .no fun h => bad (fineRedex h).2.1.2
        | .yes x' =>
          match against ok n.formed (a := a'.out) ⟨l,j⟩ x'.good.ans with
          | .isFalse bad => .no fun h => bad (x'.good.eq ▸ a'.eq ▸ (fineRedex h).2.1.1)
          | .isTrue v =>
            match under (n.put (m := b) v ⟨l,j⟩) e (by simp_wf; omega) with
            | .no bad => .no fun h => bad (by rw [x'.good.eq]; exact (fineRedex h).2.2)
            | .yes body =>
              attach (redexW ok n.formed a'.eq x'.good.eq ⟨l,j⟩ v a'.use x'.good.use (.yes body.good)) fun on _ =>
                writeRedex x'.good.eq (body.full on) (x'.full on)
    (answer,x₁.2)
  | .app (.var i) x,go,_,st => regular ok n rfl go st
  | .app (.global k) x,go,_,st => regular ok n rfl go st
  | .app (.univ l) x,go,_,st => regular ok n rfl go st
  | .app (.pi k b a e) x,go,_,st => regular ok n rfl go st
  | .app (.sigma b c a e) x,go,_,st => regular ok n rfl go st
  | .app (.app f y) x,go,_,st => regular ok n rfl go st
  | .app (.pack s y z) x,go,_,st => regular ok n rfl go st
  | .app (.split y m t) x,go,_,st => regular ok n rfl go st
  | .app (.fam k ys) x,go,_,st => regular ok n rfl go st
  | .app (.intro k i ys) x,go,_,st => regular ok n rfl go st
  | .app (.elim k p m bs y) x,go,_,st => regular ok n rfl go st
  | .pack a x y,go,_,st =>
    let x₁ := go x (by simp_wf; omega) st
    let y₁ := go y (by simp_wf; omega) x₁.2
    let a₁ := go a (by simp_wf; omega) y₁.2
    let answer : Checked emit D S (.pack a x y) :=
      match x₁.1,y₁.1 with
      | .no bad,_ => .no fun h => bad (finePack h).2.1
      | _,.no bad => .no fun h => bad (finePack h).2.2
      | .yes u,.yes v =>
        match a₁.1.forget.sorted ok n.formed with
        | .no bad => .no fun h => bad (finePack h).1
        | .yes ty proof l j =>
          let q := Thunk.mk fun _ => normalR ok n.formed (a := ty.out) ⟨l,j⟩
          attach (paidPair ok n.formed ty l j u.good v.good q) fun on valid => by
            have hd := premise q.get rfl
            rw [ty.eq] at hd
            rw [atPack] at valid
            exact withPair hd valid fun j => writePair j (u.full on) (v.full on)
    (answer,a₁.2)
  | .split x m t,go,under,st =>
    let x₁ := go x (by simp_wf; omega) st
    let answer : Checked emit D S (.split x m t) :=
      match x₁.1 with
      | .no bad => .no fun h => bad (fineSplit ok n.formed h).1
      | .yes x' =>
        match opens ok n.formed x'.good.ans with
        | .no bad => .no fun h => bad (x'.good.eq ▸ (fineSplit ok n.formed h).2.1)
        | .yes b c A B j ty _ =>
          have l := (needs ty.choose_spec).1
          have r := (needs ty.choose_spec).2
          match under ((n.bind ok ⟨b,A⟩ l).bind ok ⟨c,B⟩ r) t (by simp_wf; omega) with
          | .no bad => .no fun h => bad ((fineSplit ok n.formed h).2.2 (x'.good.eq ▸ j) ty).2
          | .yes y =>
            attach (splitW ok n.formed x'.good j ty
              ((under (n.bind ok (.index _) ty) m (by simp_wf; omega)).forget.sorted ok (formedOn n.formed ty))
              (.yes y.good)) fun on _ =>
              writeSplit ok.tidy (x'.good.eq ▸ j : Types _ _ _ (.sigma b c A B)) (x'.full on) (y.full on)
    (answer,x₁.2)
  | .intro k i xs,go,_,st =>
    let fields := batch xs (fun x h => go x (by have := List.sizeOf_lt_of_mem h; simp_wf; omega)) st
    let answer : Checked emit D S (.intro k i xs) :=
      match fields.1 with
      | .no bad => .no fun h => bad (fineIntro h)
      | .yes ws more =>
        attach (introW ok n.formed k i (.yes ws)) fun on valid => by
          rw [atIntro] at valid
          exact withRow valid fun key tag => writeNode key tag (fieldsOf on more)
    (answer,fields.2)
  | .elim k p m bs x,go,_,st =>
    let fields := batch bs (fun x h => go x (by have := List.sizeOf_lt_of_mem h; simp_wf; omega)) st
    let x₁ := go x (by simp_wf; omega) fields.2
    let m₁ := go m (by simp_wf; omega) x₁.2
    let answer : Checked emit D S (.elim k p m bs x) :=
      match fields.1,x₁.1 with
      | .no bad,_ => .no fun h => bad (fineElim h).2.1
      | _,.no bad => .no fun h => bad (fineElim h).2.2
      | .yes ws more,.yes u =>
        attach (elimW ok n.formed k p m₁.1.forget (.yes ws) (.yes u.good)) fun on valid =>
          writeElim valid (fieldsOf on more) (u.full on)
    (answer,m₁.2)

-- The only recursion over syntax. The result family can include a proof
-- and a table; even then the callback can only visit smaller expressions.
@[specialize node] def descend {A : {R : Scope} → Known D R → Expr → Type u}
    (node : ∀ {R} (m : Known D R) (t : Expr),
      (∀ {P} (p : Known D P) (x : Expr), sizeOf x < sizeOf t → A p x) → A m t)
    {S : Scope} (n : Known D S) (t : Expr) : A n t :=
  node n t (fun m x _ => descend node m x)
termination_by sizeOf t

@[specialize emit] def project (emit : Bool) (ok : Ready D.sig) {S : Scope} (n : Known D S) (t : Expr) : Checked emit D S t :=
  descend (A := fun {R} _ x => Checked emit D R x)
    (fun m x rec_ => (rule emit ok m x (fun y h _ => (rec_ m y h, ())) rec_ ()).1) n t

theorem project_step (e : Bool) (ok : Ready D.sig) (n : Known D S) (t : Expr) :
    project e ok n t = (rule e ok n t (fun x _ _ => (project e ok n x,()))
      (fun m x _ => project e ok m x) ()).1 := by
  unfold project
  rw [descend]

theorem batch_pure {σ : Type} (st : σ) (xs : List Expr) (f : ∀ x ∈ xs, Checked emit D S x) :
    batch xs (fun x h s => (f x h,s)) st = (collect xs f,st) := by
  induction xs with
  | nil => cases emit <;> rfl
  | cons x xs ih => simp only [batch,collect_cons,ih]

theorem rule_pure {σ : Type} (st : σ) (e : Bool) (ok : Ready D.sig) (n : Known D S) (t : Expr) :
    (rule e ok n t (fun x _ s => (project e ok n x,s))
      (fun m x _ => project e ok m x) st).1 = project e ok n t := by
  conv => rhs; rw [project_step]
  cases t
  case' app f x => cases f
  all_goals first | rfl | (simp only [rule,batch_pure] <;> rfl)
/-! The check-only projection preserves the entire kernel result,
including the inferred type and the lazy bill for both liveness modes. -/
theorem forgetAttach {emit : Bool} (x : Walk D S t) (f) : (attach (emit := emit) x f).forget = x := by cases emit <;> cases x <;> rfl

theorem gather_eq (emit : Bool) (ok : Ready D.sig) (n : Known D S) (xs : List Expr) :
    gather (Each.build xs fun x _ => (project emit ok n x).forget) =
      (collect xs (fun x _ => project emit ok n x)).forget := by
  induction xs with
  | nil => rfl
  | cons x xs ind =>
    simp only [Each.build, collect_cons]
    unfold combine
    cases project emit ok n x with
    | no => rfl
    | yes =>
      rw [Checked.forget,gather, ind]
      cases collect xs (fun x _ => project emit ok n x) <;> rfl

theorem forgetYes (v : View emit D S t) : (Checked.yes v).forget = OneContext.Walk.yes v.good := rfl
theorem forgetNo (p : ¬ OneContext.Fine D S t) : (Checked.no (emit := emit) p).forget = OneContext.Walk.no p := rfl

private theorem forgetApp {emit : Bool} (ok : Ready D.sig) (n : Known D S) {f x}
    (no : IsLambda f = false) (a : Checked emit D S f) (b : Checked emit D S x) :
    (applyW ok n no a b).forget = appW ok n.formed no a.forget b.forget := by
  cases a <;> cases b <;> first | rfl | rw [applyW,forgetAttach]; rfl

private theorem collect_eq {e : Bool} {ok : Ready D.sig} {n : Known D S} {xs : List Expr}
    (ih : ∀ x ∈ xs, (project e ok n x).forget = (project false ok n x).forget) :
    (collect xs (fun x _ => project e ok n x)).forget =
    (collect xs (fun x _ => project false ok n x)).forget := by
  rw [← gather_eq,← gather_eq]
  congr 2
  funext x h
  exact ih x h

private theorem down_good (w : Good D S t) : View.good (plainView w) = w := rfl

private def lower : Checked emit D S t → Checked false D S t
  | .no bad => .no bad
  | .yes v => .yes (plainView v.good)
private def lowerBatch {xs} : Batch emit D S xs → Batch false D S xs
  | .no bad => .no bad
  | .yes ws _ => .yes ws PUnit.unit

private theorem lower_eq {a : Checked emit D S t} {b : Checked false D S t}
    (h : a.forget = b.forget) : b = lower a := by
  cases a <;> cases b <;> simp only [forgetYes,forgetNo,Walk.yes.injEq,reduceCtorEq] at h
  · rfl
  · rw [lower,h]; rfl

private theorem lower_list {xs} {a : Batch emit D S xs} {b : Batch false D S xs}
    (h : a.forget = b.forget) : b = lowerBatch a := by
  cases a <;> cases b <;> simp only [Batch.forget,Goods.yes.injEq,reduceCtorEq] at h
  · rfl
  · rw [lowerBatch,h]; rfl

private theorem forgetLower (a : Checked emit D S t) : (lower a).forget = a.forget := by
  cases a <;> rfl

set_option maxHeartbeats 4000000 in
theorem project_eq (e : Bool) (ok : Ready D.sig) {S : Scope} (n : Known D S) (t : Expr) :
    (project e ok n t).forget = (project false ok n t).forget := by
  have ih := fun {R} (m : Known D R) x (_h : sizeOf x < sizeOf t) => project_eq e ok m x
  have child := fun {T} (l : Known D T) x h => lower_eq (ih l x h)
  have fields := fun (xs : List Expr) (h : ∀ x ∈ xs, sizeOf x < sizeOf t) =>
    lower_list (collect_eq (e := e) (ok := ok) (n := n) (xs := xs) fun x hx => ih n x (h x hx))
  rw [project_step,project_step]
  cases t
  case' app => rename_i f x; cases f
  all_goals simp only [rule,regular,batch_pure]
  all_goals try simp (disch := simp_wf; omega) only [forgetAttach,child,forgetLower]
  all_goals try simp (disch := intro x hx; have := List.sizeOf_lt_of_mem hx; simp_wf; omega) only [fields]
  all_goals try (erw [forgetApp,forgetApp]; simp only [forgetLower]; done)
  case fam => congr 1; cases collect _ _ <;> rfl
  all_goals clear child fields ih
  all_goals
    repeat' first
      | rfl
      | exact (forgetAttach _ _).trans (forgetAttach _ _).symm
      | (split <;> try simp_all only [lower,lowerBatch,reduceCtorEq,down_good])
termination_by sizeOf t

def walkBoth (ok : Ready D.sig) {S : Scope} (n : Known D S) (t : Expr) :=
  project true ok n t

end WalkWith
end OneContext
