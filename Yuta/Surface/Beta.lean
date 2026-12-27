import Yuta.Surface.Derivation

/-! The source of a delayed call. Only extraction refers to the slot in
the table. The beta rule consumes one parameter in the captured context. -/
namespace Surface.Reread.Derivation
open UK2 UK3
open Meaning (applyAt evalAt)
open _root_.Param (Sig)

/-- Syntax of the saved function, without the table index or start state. -/
structure Closure where
  vars : Context
  pos : Pos
  params : List Surface.Param
  rhs : Syn
  type : Expr

def closure (f : Waiting) : Closure := ⟨f.view.vars,f.pos,f.params,f.body,f.type⟩

inductive Beta (E : Equations) : Closure → Expr → Closure → Prop where
  | step : Converts E a (.pi k m X B) →
      Beta E ⟨Γ,p,z::zs,e,a⟩ x ⟨(nameOf z,x,X)::Γ,p,zs,e,UK2.subst [x] B⟩

def Closure.source (f : Closure) : Syn := .lam f.pos f.params f.rhs

def Closure.value (f : Closure) (home : String) (ρ : List (String × Meaning.Val)) :=
  Meaning.Val.fn home ρ (f.params.map Meaning.paramName) f.rhs

/-- Both sides use the same fuel. In particular, partial application does
not force the body, and the final application evaluates it exactly once. -/
theorem Beta.source {E f x g} (b : Beta E f x g) (home : String)
    (all : List Module) (ρ : List (String × Meaning.Val)) (w : Meaning.Val) (n : Nat) :
    ∃ z, f.params.head? = some z ∧
      applyAt all (n+1) (f.value home ρ) [w] =
      evalAt all (n+1) home ((nameOf z,w)::ρ) g.source := by
  cases b with
  | @step _ _ _ _ _ _ _ z zs _ _ h =>
    refine ⟨z,rfl,?_⟩
    cases zs with
    | nil =>
      rw [applyAt.eq_def,evalAt.eq_def]
      simp only [Closure.value,Closure.source,List.map_cons,List.map_nil,List.isEmpty_nil,
        ↓reduceIte,nameParam,applyNil]
      simp
    | cons y ys =>
      rw [applyAt.eq_def,evalAt.eq_def]
      simp [Closure.value,Closure.source,nameParam,applyNil]

section
variable {v : View} {c d : Case} {n : Nat} {f : Waiting} {x r t : Expr}

theorem calledExtract (ok : called n f x v c = .ok (r,d)) :
    ∃ g m b, Beta (equations v c) (closure f) x g ∧
      lambda m g.pos g.params g.rhs g.type {f.view with vars := g.vars} c = .ok ((r,b),d) := by
  cases n with
  | zero => cases ok
  | succ n =>
    rw [called.eq_def] at ok
    dsimp only at ok
    cases ps : f.params with
    | nil => rw [ps] at ok; cases ok
    | cons z zs =>
      rw [ps] at ok
      obtain ⟨a,u,p,q⟩ := runBind.mp ok
      obtain ⟨same,eq⟩ := runSettle p
      subst u
      split at q
      · rename_i k mode X B
        obtain ⟨⟨y,b⟩,_,run,ret⟩ := runBind.mp q
        cases ret
        unfold closure
        rw [ps]
        exact ⟨_,n,b,.step (.normal eq),run⟩
      · cases q

/-- The same evaluation context surrounds the redex and the reduct. -/
inductive Plug : (Expr → Expr) → Prop where
  | hole : Plug id
  | app : Plug C → Plug (fun u => .app (C u) y)
  | elim : Plug C → Plug (fun u => .elim k i m bs (C u))
  | split : Plug C → Plug (fun u => .split (C u) m b)

theorem Plug.agree {C} (p : Plug C) {θ : SigMap} (h : Agree θ x r) : Agree θ (C x) (C r) := by
  induction p with
  | hole => exact h
  | app _ ih => exact ih.app (.refl _)
  | elim _ ih => exact Agree.elim (Alike.all _) ih
  | split _ ih => exact ih.split (.refl _)

/-- Evidence retained during extraction, including the actual lookup and
the actual expansion, even for a call several eliminations down. -/
def Exposure (v : View) (c d : Case) (t r : Expr) :=
  ∃ C key f x y n, Plug C ∧ t = C (.app (.global key) x) ∧ r = C y ∧
    c.waiting.find? (·.name == key) = some f ∧ called n f x v c = .ok (y,d)

theorem Exposure.wrap {C : Expr → Expr} (h : Exposure v c d t r)
    (p : ∀ D, Plug D → Plug (fun u => C (D u))) : Exposure v c d (C t) (C r) := by
  obtain ⟨D,key,f,x,y,n,j,rfl,rfl,find,run⟩ := h
  exact ⟨_,key,f,x,y,n,p D j,rfl,rfl,find,run⟩

private theorem mapped {C : Expr → Expr}
    (ih : ∀ {u}, goesOn n t v c = .ok (some u,d) → Exposure v c d t u)
    (p : ∀ D, Plug D → Plug (fun u => C (D u)))
    (ok : (do return (← goesOn n t).map C : R (Option Expr)) v c = .ok (some r,d)) :
    Exposure v c d (C t) r := by
  obtain ⟨o,e,q,ret⟩ := runBind.mp ok
  cases o <;> cases ret
  exact (ih q).wrap p

theorem exposed (ok : goesOn n t v c = .ok (some r,d)) : Exposure v c d t r := by
  induction n generalizing t r with
  | zero => cases ok
  | succ n ih =>
    rw [goesOn.eq_def] at ok
    cases t <;> dsimp only at ok <;> try cases ok
    case app g x =>
      split at ok
      · obtain ⟨_,_,get,q⟩ := runBind.mp ok
        cases get
        rename_i _ key
        cases hit : c.waiting.find? (·.name == key) with
        | some f =>
          rw [hit] at q
          obtain ⟨y,_,run,ret⟩ := runBind.mp q
          cases ret
          exact ⟨id,key,f,x,r,n,.hole,rfl,rfl,hit,run⟩
        | none =>
          rw [hit] at q
          exact mapped (C := (.app · x)) ih (fun _ p => .app p) q
      · exact mapped (C := (.app · x)) ih (fun _ p => .app p) ok
    case elim k i m bs x => exact mapped (C := (.elim k i m bs ·)) ih (fun _ p => .elim p) ok
    case split x m b => exact mapped (C := (.split · m b)) ih (fun _ p => .split p) ok

theorem goesOnExtract (ok : goesOn n t v c = .ok (some r,d)) :
    ∃ C key f x y g m b, Plug C ∧ t = C (.app (.global key) x) ∧ r = C y ∧
      c.waiting.find? (·.name == key) = some f ∧
      Beta (equations v c) (closure f) x g ∧
      lambda m g.pos g.params g.rhs g.type {f.view with vars := g.vars} c = .ok ((y,b),d) := by
  obtain ⟨C,key,f,x,y,_,p,u,w,hit,call⟩ := exposed ok
  obtain ⟨g,m,b,j,l⟩ := calledExtract call
  exact ⟨C,key,f,x,y,g,m,b,p,u,w,hit,j,l⟩

private theorem noStep (ok : goesOn n t v c = .ok (none,d)) : d = c := by
  induction n generalizing t with
  | zero => cases ok
  | succ n ih =>
    rw [goesOn.eq_def] at ok
    have lift : ∀ {u} (F : Expr → Expr),
        (do return (← goesOn n u).map F : R (Option Expr)) v c = .ok (none,d) → d = c := by
      intro u F h
      obtain ⟨o,_,q,ret⟩ := runBind.mp h
      cases o <;> cases ret
      exact ih q
    cases t <;> dsimp only at ok <;> first | (cases ok; rfl) | (exact lift _ ok) | skip
    split at ok
    · obtain ⟨_,_,get,q⟩ := runBind.mp ok
      cases get
      rename_i _ key
      cases hit : c.waiting.find? (·.name == key) with
      | some f =>
        rw [hit] at q
        obtain ⟨_,_,_,ret⟩ := runBind.mp q
        cases ret
      | none => rw [hit] at q; exact lift _ q
    · exact lift _ ok

end

/-- The evidence that the algorithm actually took each of these steps.
There is no domain requirement on an unused entry. -/
inductive Chain (v : View) : Case → Expr → Case → Expr → Prop where
  | finish : Converts (equations v c) a u → Chain v c a c u
  | step : Converts (equations v c) a (C (.app (.global key) x)) → Plug C →
      c.waiting.find? (·.name == key) = some f →
      Beta (equations v c) (closure f) x g →
      lambda m g.pos g.params g.rhs g.type {f.view with vars := g.vars} c = .ok ((y,b),mid) →
      Chain v mid (C y) out z → Chain v c a out z

variable {v : View} {c d : Case} {n : Nat} {r t : Expr}

theorem reachedExtract (ok : reached n t v c = .ok (r,d)) : Chain v c t d r := by
  induction n generalizing c t with
  | zero => cases ok
  | succ n ih =>
    rw [reached] at ok
    obtain ⟨u,_,st,q⟩ := runBind.mp ok
    obtain ⟨same,eq⟩ := runSettle st
    cases same
    obtain ⟨b,_,w,q'⟩ := runBind.mp q
    cases (runWaits w).1
    split at q'
    · obtain ⟨o,mid,k,last⟩ := runBind.mp q'
      cases o with
      | none =>
        cases noStep k
        cases last
        exact .finish (.normal eq)
      | some y =>
        obtain ⟨C,key,f,x,z,g,m,b,p,rfl,rfl,hit,β,lam⟩ := goesOnExtract k
        exact .step (.normal eq) p hit β lam (ih last)
    · cases q'; exact .finish (.normal eq)

/-- This fragment also allows a first irrefutable arm. The algorithm
forces the scrutinee if a later arm has a constructor pattern. -/
inductive BodySyntax : List String → Syn → Prop where
  | localTerm : Local names e → BodySyntax names e
  | inspect : Local names e → Local names rhs →
      BodySyntax names (.cases p e "" ((.wild q,rhs)::branches))

inductive Body (E : Equations) : Context → Syn → Expr → Expr → Prop where
  | localTerm : Reading E Γ e u a → Body E Γ e u a
  | inspect : Reading E Γ e y a → Reading E Γ rhs u b →
      Body E Γ (.cases p e "" ((.wild q,rhs)::branches)) u b
  | conv : Body E Γ e u a → Converts E a b → Body E Γ e u b

section
variable {e : Syn} {want : Option Expr} {a b : Expr}

/-- The final result of armsOf is read in the same equations even if
forcing the subject allocated slots. -/
private theorem firstArm {p q y rhs arms split}
    (h : Local (v.vars.map Prod.fst) rhs)
    (ok : armsOf n p [] y a split want ((.wild q,rhs)::arms) v c = .ok ((t,b),d)) :
    Reading (equations v c) v.vars rhs t b := by
  cases n with
  | zero => cases ok
  | succ n =>
    rw [armsOf] at ok
    obtain ⟨vs,u,pat,last⟩ := runBind.mp ok
    have stay := (keep n).bindPat _ _ _ _ _ _ _ pat
    have eq : vs = some [] := by cases n <;> cases pat; rfl
    subst vs
    dsimp only at last
    have finish : ∀ {mid}, mid.facts = c.facts →
        term n rhs want v mid = .ok ((t,b),d) → Reading (equations v c) v.vars rhs t b := by
      intro mid k read
      have j := ((localExtract n).1 h).ok read
      have eqs : equations v mid = equations v c := by simp [equations,k]
      rw [eqs] at j
      exact j.2
    split at last
    · obtain ⟨ty,_,st,q⟩ := runBind.mp last
      cases (runSettle st).1
      split at q
      · obtain ⟨z,mid,reach,fin⟩ := runBind.mp q
        split at fin
        · exact finish (((keep n).reached _ _ _ _ _ reach).facts.trans stay.facts) fin
        · simp only [Bool.not_false,↓reduceIte] at fin
          obtain ⟨_,_,bad,_⟩ := runBind.mp fin
          unfold openUp at bad
          obtain ⟨_,_,_,bad'⟩ := runBind.mp bad
          split at bad'
          · cases bad'
          · obtain ⟨_,_,_,bad''⟩ := runBind.mp bad'; cases bad''
      · exact finish stay.facts q
    · exact finish stay.facts last

theorem bodyTerm (h : BodySyntax (v.vars.map Prod.fst) e)
    (ok : term n e want v c = .ok ((t,b),d)) : Body (equations v c) v.vars e t b := by
  cases h with
  | localTerm h => exact .localTerm (((localExtract n).1 h).ok ok).2
  | inspect he hr =>
    cases n with
    | zero => cases ok
    | succ n =>
      rw [term.eq_def] at ok
      dsimp only at ok
      obtain ⟨⟨u,A⟩,mid,subject,tail⟩ := runBind.mp ok
      obtain ⟨same,j⟩ := ((localExtract n).1 he).ok subject
      subst mid
      obtain ⟨_,_,same,tail'⟩ := runBind.mp tail
      cases same
      exact .inspect j (firstArm hr tail')

theorem bodyCheck (h : BodySyntax (v.vars.map Prod.fst) e)
    (ok : check n e a v c = .ok (t,d)) : Body (equations v c) v.vars e t a := by
  cases n with
  | zero => cases ok
  | succ n =>
    rw [check] at ok
    obtain ⟨⟨u,b⟩,mid,run,tail⟩ := runBind.mp ok
    have j := bodyTerm h run
    have same : equations v mid = equations v c := by
      simp [equations,((keep n).term _ _ _ _ _ _ run).facts]
    dsimp only at tail
    split at tail
    · rename_i eq; cases eq_of_beq eq; cases tail; exact j
    · obtain ⟨_,_,left,tail₁⟩ := runBind.mp tail
      cases (runSettle left).1
      obtain ⟨_,_,right,tail₂⟩ := runBind.mp tail₁
      split at tail₂
      · rename_i eq; cases eq_of_beq eq; cases tail₂
        rw [← same] at j ⊢
        exact .conv j (.trans (.normal (runSettle left).2) (.symm (.normal (runSettle right).2)))
      · obtain ⟨_,_,bad,_⟩ := runBind.mp tail₂; cases bad

end

section
variable {E : Equations} {s : Sig} {M : Marks} {θ : SigMap} {Γ : Context} {e : Syn} {a : Expr}
  {all : List Module} {home : String} {K N : Nat} {ρ : List (String × Meaning.Val)} {w : Meaning.Val}

theorem Body.sound (h : Body E Γ e t a) (g : Valid θ E) (m : Members s θ Γ)
    (env : Reread.Env s M all (K+cost N) θ ρ Γ) (ev : evalAt all N home ρ e = some w) :
    At s M all K w (θ.act t) (θ.act a) := by
  induction h with
  | localTerm j => exact j.sound g m env ev
  | conv _ h ih => exact (ih ev).conv (.refl _) (h.sound g).symm
  | inspect _ rhs =>
    cases N with
    | zero => cases ev
    | succ n =>
      rw [evalAt.eq_def] at ev
      obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp ev
      obtain ⟨_,choice,result⟩ := Option.bind_eq_some_iff.mp rest
      cases choice
      exact rhs.sound g m (env.down (Nat.add_le_add_left (costMono (Nat.le_succ n)) _)) result

/-- One argument saturates this closure. No global name stands for the
function in this judgement or in the conclusion of its soundness theorem. -/
inductive Applied (caller owner : Equations) : Closure → Expr → Expr → Expr → Prop where
  | beta : Beta caller f u g → g.params = [] → Body owner g.vars g.rhs y g.type →
      Applied caller owner f u y g.type

theorem lastArgument {f : Waiting} {u : Expr}
    (source : BodySyntax (f.params.map nameOf ++ f.view.vars.map Prod.fst) f.body)
    (one : f.params.length = 1) (ok : called n f u v c = .ok (r,d)) :
    ∃ a, Applied (equations v c) (equations f.view c) (closure f) u r a := by
  obtain ⟨g,i,b,β,q⟩ := calledExtract ok
  have ps : g.params = [] ∧ g.rhs = f.body ∧
      g.vars.map Prod.fst = f.params.map nameOf ++ f.view.vars.map Prod.fst := by
    change (closure f).params.length = 1 at one
    change g.params = [] ∧ g.rhs = (closure f).rhs ∧
      g.vars.map Prod.fst = (closure f).params.map nameOf ++ (closure f).vars.map Prod.fst
    revert one
    generalize closure f = saved at *
    cases β
    simp
  refine ⟨g.type,.beta β ps.1 ?_⟩
  rw [ps.1] at q
  cases i with
  | zero => cases q
  | succ i =>
    rw [lambda] at q
    obtain ⟨_,_,read,ret⟩ := runBind.mp q
    cases ret
    apply bodyCheck (v := {f.view with vars := g.vars}) _ read
    change BodySyntax (g.vars.map Prod.fst) g.rhs
    rw [ps.2.1,ps.2.2]; exact source
end

section
variable {s : Sig} {M : Marks} {θ : SigMap} {E F : Equations} {f : Closure} {a u : Expr}
  {K N : Nat} {all : List Module} {home : String} {ρ : List (String × Meaning.Val)}
  {w y : Meaning.Val}

theorem Applied.sound {k m X B} (b : Applied E F f u r a)
    (caller : Valid θ E) (owner : Valid θ F) (captures : Members s θ f.vars)
    (env : Reread.Env s M all (K+cost N) θ ρ f.vars)
    (dom : Converts E f.type (.pi k m X B))
    (typed : Member s θ u X) (arg : At s M all (K+cost N) w (θ.act u) (θ.act X))
    (ev : applyAt all (N+1) (f.value home ρ) [w] = some y) :
    At s M all K y (θ.act r) (θ.act (UK2.subst [u] B)) := by
  cases b with
  | beta step empty read =>
    obtain ⟨z,h,eq⟩ := step.source home all ρ w N
    rw [eq] at ev
    unfold Closure.source at ev
    rw [empty,evalAt.eq_def] at ev
    cases step with
    | @step ty k' m' X' B' Γ p z' zs rhs x convert =>
      cases h
      have pi := (dom.sound caller).symm.trans (convert.sound caller)
      rw [SigMap.act,SigMap.act] at pi
      obtain ⟨left,right⟩ := pi.ofPi
      have typed' : Member s θ u X' := typed.conv left
      have j := read.sound owner (captures.cons typed' _) (.cons (arg.conv (.refl _) left.symm) env)
        (N := N) (home := home) ev
      refine j.conv (.refl _) ?_
      dsimp only
      rw [SigMap.actSub caller.closed,SigMap.actSub caller.closed]
      exact right.inst (.refl _)

theorem Applied.argument {k m X B Γ e σ N'} (b : Applied E F f u r a)
    (caller : Valid θ E) (owner : Valid θ F) (captures : Members s θ f.vars)
    (env : Reread.Env s M all (K+cost N) θ ρ f.vars)
    (dom : Converts E f.type (.pi k m X B))
    (read : Reading E Γ e u X) (vars : Members s θ Γ)
    (src : Reread.Env s M all (K+cost N+cost N') θ σ Γ)
    (value : evalAt all N' home σ e = some w)
    (ev : applyAt all (N+1) (f.value home ρ) [w] = some y) :
    At s M all K y (θ.act r) (θ.act (UK2.subst [u] B)) :=
  b.sound caller owner captures env dom (read.member caller vars) (read.sound caller vars src value) ev

end

#print axioms Beta.source
#print axioms calledExtract
#print axioms goesOnExtract
#print axioms reachedExtract
#print axioms bodyCheck
#print axioms Body.sound
#print axioms lastArgument
#print axioms Applied.sound
#print axioms Applied.argument
end Surface.Reread.Derivation





