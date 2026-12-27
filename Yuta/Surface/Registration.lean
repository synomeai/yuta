import Yuta.Surface.Beta

/-! Resolving a delayed call back to the checked source. -/
namespace Surface.Reread.Derivation
open UK2 UK3
open WaitingProof (ComparedAt sameWaitingSpec)

inductive Slots : List Waiting → Prop where
  | nil : Slots []
  | push : Slots ws → f.name = waitName ws.length → Slots (f::ws)

theorem Slots.bound {ws f} (s : Slots ws) (i : f ∈ ws) :
    ∃ j, j < ws.length ∧ f.name = waitName j := by
  induction s with
  | nil => cases i
  | push _ key ih =>
    cases i with
    | head => exact ⟨_,Nat.lt_succ_self _,key⟩
    | tail _ i =>
      obtain ⟨j,h,k⟩ := ih i
      exact ⟨j,Nat.lt_succ_of_lt h,k⟩

theorem Slots.resolve {ws f} (s : Slots ws) (i : f ∈ ws) :
    ws.find? (·.name == f.name) = some f := by
  induction s with
  | nil => cases i
  | @push ws w s key ih =>
    cases i with
    | head => simp
    | tail _ i =>
      obtain ⟨j,h,k⟩ := s.bound i
      have ne : w.name ≠ f.name := by
        rw [key,k]; intro eq
        exact (Nat.ne_of_lt h) (waitInj eq).symm
      simp [ne,ih i]

variable {p : Pos} {ps : List Surface.Param} {e : Syn} {a b r t x : Expr}
  {v : View} {c d : Case} {key : String} {n : Nat}

/-- The code and its parameter list agree exactly. The captured context
can be either the original one or one selected by sameWaiting. -/
structure Saved (v : View) (c : Case) (p : Pos) (ps : List Surface.Param)
    (e : Syn) (a : Expr) (f : Waiting) : Prop where
  params : f.params = ps
  rhs : f.body = e
  capture : (f.view = v ∧ f.pos = p ∧ f.type = a) ∨ (f ∈ c.waiting ∧ ComparedAt v c p ps e a f)

theorem laterExtract (slots : Slots c.waiting)
    (ok : later p ps e a v c = .ok ((.global key,b),d)) :
    Slots d.waiting ∧ b = a ∧ ∃ f, d.waiting.find? (·.name == key) = some f ∧
      Saved v c p ps e a f := by
  rcases laterRun ok with ⟨rfl,f,i,run,eq⟩ | ⟨rfl,eq⟩
  · cases eq
    have j := (sameWaitingSpec run).2 rfl
    exact ⟨slots,rfl,f,slots.resolve i,⟨j.params,j.body,.inr ⟨i,j⟩⟩⟩
  · cases eq
    have s : Slots (c.register v p ps e a).waiting := .push slots rfl
    exact ⟨s,rfl,_,s.resolve (.head _),⟨rfl,rfl,.inl ⟨rfl,rfl,rfl⟩⟩⟩

/-- A global result of a nonempty lambda entails a completed check of
its residual source in every branch before registration. -/
theorem lambdaExtract {z} (slots : Slots c.waiting)
    (ok : lambda n p (z::ps) e a v c = .ok ((.global key,b),d)) :
    Slots d.waiting ∧ b = a ∧ ∃ k m X B f,
      Converts (equations v c) a (.pi k m X B) ∧
      Covered (discard (within [(nameOf z,.global (freshName c.next),X)]
        (lambda (n-1) p ps e (UK2.subst [.global (freshName c.next)] B)))) v (c.more X) ∧
      d.waiting.find? (·.name == key) = some f ∧ Saved v (c.more X) p (z::ps) e a f := by
  cases n with
  | zero => cases ok
  | succ n =>
    rw [lambda] at ok
    obtain ⟨A,_,ty,tail⟩ := runBind.mp ok
    cases (runSettle ty).1
    split at tail
    · rename_i k m X B
      obtain ⟨_,_,fresh,q⟩ := runBind.mp tail
      rw [runFresh] at fresh; cases fresh
      obtain ⟨o,_,out,q₁⟩ := runBind.mp q
      cases (outsideLeaves _ _ _ _).ok _ _ out |>.1
      cases o with
      | some u =>
        obtain ⟨_,_,_,bad⟩ := runBind.mp q₁
        cases bad
      | none =>
        obtain ⟨_,_,all,run⟩ := runBind.mp q₁
        cases everywhereRestores all
        obtain ⟨s,eq,f,hit,saved⟩ := laterExtract (c := c.more X) slots run
        exact ⟨s,eq,k,m,X,B,f,.normal (runSettle ty).2,everywhereCovers all,hit,saved⟩
    · cases tail

theorem keptLookup {ws f} (well : Slots ws) (member : f ∈ ws) :
    (c.keep ws).waiting.find? (·.name == f.name) = some f :=
  well.resolve member

theorem direct {f} (hit : c.waiting.find? (·.name == key) = some f)
    (q : goesOn n (.app (.global key) x) v c = .ok (some r,d)) :
    ∃ i, called i f x v c = .ok (r,d) := by
  cases n with
  | zero => cases q
  | succ n =>
    rw [goesOn] at q
    obtain ⟨_,_,get,tail⟩ := runBind.mp q
    cases get
    rw [hit] at tail
    obtain ⟨_,_,run,ret⟩ := runBind.mp tail
    cases ret
    exact ⟨n,run⟩

/-- At the first registration, the table cannot supply a different
closure. The result mentions only the original source and its context. -/
theorem firstApplication {z mid fuel} (empty : c.waiting = [])
    (h : BodySyntax (nameOf z :: v.vars.map Prod.fst) e)
    (reg : lambda n p [z] e a v c = .ok ((.global key,b),mid))
    (q : goesOn fuel (.app (.global key) x) v mid = .ok (some r,d)) :
    ∃ R, Applied (equations v c) (equations v c) ⟨v.vars,p,[z],e,a⟩ x r R := by
  have slots : Slots c.waiting := empty.symm ▸ Slots.nil
  obtain ⟨_,_,_,_,X,_,f,_,_,hit,saved⟩ := lambdaExtract slots reg
  obtain ⟨i,call⟩ := direct hit q
  have fresh : f.view = v ∧ f.pos = p ∧ f.type = a := by
    rcases saved.capture with good | ⟨i,_⟩
    · exact good
    · change f ∈ c.waiting at i
      rw [empty] at i; cases i
  obtain ⟨view,pos,ty⟩ := fresh
  have src : BodySyntax (f.params.map nameOf ++ f.view.vars.map Prod.fst) f.body := by
    rw [saved.params,view,saved.rhs]; exact h
  obtain ⟨R,applied⟩ := lastArgument src (by rw [saved.params]; rfl) call
  unfold closure at applied
  rw [view,pos,ty,saved.params,saved.rhs] at applied
  have same : equations v mid = equations v c := by
    simp [equations,((keep n).lambda _ _ _ _ _ _ _ _ reg).facts]
  rw [same] at applied
  exact ⟨R,applied⟩

/-- A complete first registration and call, with the actual argument
reading supplying membership at the function domain. -/
theorem firstApplicationRight {z mid fuel} {k m X B} {s : _root_.Param.Sig} {θ : SigMap}
    {M : Marks} {all : List Module} {home : String} {ρ σ : List (String × Meaning.Val)}
    {Γ : Context} {arg : Syn} {K N N' : Nat} {w y : Meaning.Val}
    (empty : c.waiting = []) (h : BodySyntax (nameOf z :: v.vars.map Prod.fst) e)
    (reg : lambda n p [z] e a v c = .ok ((.global key,b),mid))
    (q : goesOn fuel (.app (.global key) x) v mid = .ok (some r,d))
    (g : Valid θ (equations v c)) (captures : Members s θ v.vars)
    (env : Reread.Env s M all (K+cost N) θ ρ v.vars)
    (dom : Converts (equations v c) a (.pi k m X B))
    (read : Reading (equations v c) Γ arg x X) (vars : Members s θ Γ)
    (src : Reread.Env s M all (K+cost N+cost N') θ σ Γ)
    (value : Meaning.evalAt all N' home σ arg = some w)
    (ev : Meaning.applyAt all (N+1) (.fn home ρ [Meaning.paramName z] e) [w] = some y) :
    At s M all K y (θ.act r) (θ.act (UK2.subst [x] B)) := by
  obtain ⟨_,j⟩ := firstApplication empty h reg q
  exact j.argument g g captures env dom read vars src value ev

#print axioms Slots.resolve
#print axioms laterExtract
#print axioms lambdaExtract
#print axioms keptLookup
#print axioms firstApplication
#print axioms firstApplicationRight
end Surface.Reread.Derivation




