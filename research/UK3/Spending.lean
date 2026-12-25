import research.UK3.Linear
namespace UK3
open UK2
open YutaUsage (Mode Fits Calls)

def Capture (frame : Ctx) (u : Uses) :=
  ∀ i b, frame[i]? = some b → b.mode.weight.get 0 = .many ∨ (u i).get 0 = 0

-- The same telescope modes account for applications, pairs and constructors.
-- Branches may use a non-minimal many bound after substitution.
mutual
inductive Spends (d : Env) : Ctx → Expr → Uses → Prop where
  | var : g[i]? = some b → Spends d g (.var i) (delta i)
  | global : (e,i) ∈ d.globals.zipIdx → e.name = key →
      Spends d g (.global key) (delta (g.length+i))
  | univ : Spends d g (.univ l) zero
  | pi : Spends d g (.pi k b a e) zero
  | sigma : Spends d g (.sigma b c a e) zero
  | fam : Spends d g (.fam key xs) zero
  | lam : Spends d (⟨b,a⟩::g) t u → Fits b (u 0) →
      (k = .many → Capture (resources d g) (tail u)) →
      Spends d g (.lam k b a t) (tail u)
  | app : Judges d g f ty → View ty (.pi k b a e) → Spends d g f u →
      Actuals d g [b] [x] v → Spends d g (.app f x) (plus u v)
  | pack : View a (.sigma b c l r) → Actuals d g [b,c] [x,y] u →
      Spends d g (.pack a x y) u
  | split : Judges d g x ty → View ty (.sigma b c a e) → Spends d g x u →
      Spends d (⟨c,e⟩::⟨b,a⟩::g) t v → Fits b (v 1) → Fits c (v 0) →
      Spends d g (.split x m t) (plus u (tail (tail v)))
  | intro : family d key = .ok f → f.rows[j]? = some row →
      Actuals d g ((row.fields.map (Field.binding key)).map Binder.mode) xs u →
      Spends d g (.intro key j xs) u
  | elim : family d key = .ok f → p.length = f.rows.length → bs.length = f.rows.length →
      Spends d g x u → Alternatives d g key (f.rows.zipIdx.zip (p.zip bs)) v →
      Spends d g (.elim key p m bs x) (plus u v)
inductive Actuals (d : Env) : Ctx → List Mode → List Expr → Uses → Prop where
  | nil : Actuals d g [] [] zero
  | cons : (b.consumes = true → Spends d g x u) → Actuals d g bs xs v →
      Actuals d g (b::bs) (x::xs) (plus (times b.weight u) v)
inductive Alternatives (d : Env) : Ctx → String → Cases → Uses → Prop where
  | empty : Alternatives d g key [] k
  | branch : branchScope key row bits m = .ok b → Spends d g arm u →
      Pays b.recursive u k → Alternatives d g key rest k →
      Alternatives d g key (((row,j),bits,arm)::rest) k
end

def Counts (d : Env) (n : Nat) := ∀ {g t p}, infer d n true g t = .ok p → Spends d g t p.use

variable {d : Env} {n : Nat}
theorem countArgs (ih : Counts d n) {g seen bs xs u}
    (ok : checkArgsFrom (fun l => infer d n l g) true seen bs xs = .ok u) :
    Actuals d g (bs.map Binder.mode) xs u := by
  induction bs generalizing seen xs u with
  | nil =>
    cases xs <;> simp [checkArgsFrom] at ok
    cases ok
    exact .nil
  | cons b bs rec =>
    cases xs with
    | nil => simp [checkArgsFrom,throw] at ok
    | cons x xs =>
      simp only [checkArgsFrom,bindOK,pureOK] at ok
      obtain ⟨p,a,_,_,v,h,rfl⟩ := ok
      exact .cons (u := p.use) (fun live => ih (by simpa [live] using a)) (rec h)

theorem countMethods (ih : Counts d n) {g key m plans} {cs : Cases}
    (ok : (cs.mapM fun x => do
      let s ← branchScope key x.1.1 x.2.1 m
      let q ← infer d n true g x.2.2
      same q.ty (s.expected key x.1.2 x.1.1 m)
      pure (s.recursive,q)) = .ok plans) :
    Alternatives d g key cs (charge plans) := by
  suffices aux : ∀ (zs : Cases) ps, (zs.mapM fun x => do
      let s ← branchScope key x.1.1 x.2.1 m
      let q ← infer d n true g x.2.2
      same q.ty (s.expected key x.1.2 x.1.1 m)
      pure (s.recursive,q)) = .ok ps → ps ⊆ plans →
      Alternatives d g key zs (charge plans) from aux _ _ ok (by simp)
  intro zs
  induction zs with
  | nil => intros; exact .empty
  | cons x xs rec =>
    intro ps h sub
    obtain ⟨⟨row,j⟩,bits,b⟩ := x
    rw [List.mapM_cons] at h
    simp only [bindOK,pureOK] at h
    obtain ⟨_,⟨s,scope,q,term,_,_,rfl⟩,_,rest,rfl⟩ := h
    exact .branch scope (ih term) (fun i c => (captureCost (sub (List.mem_cons_self ..)) i c).2)
      (rec _ rest (fun _ mem => sub (List.mem_cons_of_mem _ mem)))

theorem closed {b l u v} (h : Binder.close ⟨b,l⟩ true u = .ok v) : Fits b u := by
  by_cases t : Fits b u
  · exact t
  · simp [Binder.close,t,throw] at h

def capLoop (u : Uses) (xs : List (Binder × Nat)) : E PUnit :=
  forIn xs PUnit.unit fun z _ => do
    unless z.1.mode.weight.get 0 == .many || (u (z.2+1)).get 0 == 0 do throw "capture"
    pure (ForInStep.yield PUnit.unit)

theorem loopOK {u xs v} (ok : capLoop u xs = .ok v) :
    ∀ z ∈ xs, z.1.mode.weight.get 0 = .many ∨ (u (z.2+1)).get 0 = 0 := by
  induction xs with
  | nil => simp
  | cons z zs ih =>
    unfold capLoop at ok
    rw [List.forIn_cons] at ok
    simp only at ok
    split at ok
    · rename_i h
      simp at h
      exact List.forall_mem_cons.mpr ⟨h,ih ok⟩
    · contradiction

theorem counts (d : Env) (n : Nat) : Counts d n := by
  induction n with
  | zero => intro g t p h; rw [infer] at h; contradiction
  | succ n ih =>
    intro g t p h
    cases t <;> simp only [infer,bindOK,pureOK,checkArgs,discardOK] at h
    case univ => subst p; exact .univ
    case var =>
      split at h
      · rename_i e
        cases h
        exact .var e
      · contradiction
    case global =>
      split at h
      · rename_i e
        cases h
        have name := List.find?_some e
        have r := Spends.global (g := g) (List.mem_of_find?_eq_some e) (eq_of_beq name)
        have flip : ∀ i, delta i = (fun j => if true && j == i then 1 else 0) := by
          intro i; funext j; simp [delta]; split <;> split <;> first | rfl | grind
        rw [flip] at r
        exact r
      · contradiction
    case pi =>
      obtain ⟨_,_,_,_,_,_,rfl⟩ := h
      exact .pi
    case sigma =>
      obtain ⟨_,_,_,_,_,_,_,_,rfl⟩ := h
      exact .sigma
    case lam k b a t =>
      obtain ⟨_,_,_,_,v,body,_,ok,h⟩ := h
      split at h
      · rw [bindOK] at h
        obtain ⟨_,loop,h⟩ := h
        cases h
        refine .lam (ih body) (closed ok) ?_
        intro _ i c found
        have mem : (c,i) ∈ (resources d g).zipIdx := List.mem_zipIdx_iff_getElem?.mpr found
        exact loopOK (xs := (resources d g).zipIdx) (u := v.use) loop _ mem
      · rename_i notMany
        cases h
        exact .lam (ih body) (closed ok) (by intro eq; simp [eq] at notMany)
    case app =>
      obtain ⟨_,a,_,ty,h⟩ := h
      split at h
      · rw [bindOK] at h
        obtain ⟨_,u,h⟩ := h
        cases h
        exact .app (sound d n a) (.computed ty) (ih a) (countArgs ih u)
      · contradiction
    case pack =>
      obtain ⟨_,_,_,ty,h⟩ := h
      split at h
      · rw [bindOK] at h
        obtain ⟨_,u,h⟩ := h
        cases h
        exact .pack (.computed ty) (countArgs ih u)
      · contradiction
    case split =>
      obtain ⟨_,x,_,ty,h⟩ := h
      split at h
      · simp only [bindOK,pureOK] at h
        obtain ⟨_,_,_,e,_,_,_,l,_,r,rfl⟩ := h
        exact .split (sound d n x) (.computed ty) (ih x) (ih e) (closed l) (closed r)
      · contradiction
    case fam =>
      obtain ⟨_,_,_,_,rfl⟩ := h
      exact .fam
    case intro =>
      obtain ⟨_,f,h⟩ := h
      split at h
      · rename_i row
        rw [bindOK] at h
        obtain ⟨_,u,h⟩ := h
        cases h
        exact .intro f row (countArgs ih u)
      · contradiction
    case elim =>
      obtain ⟨_,f,h⟩ := h
      split at h
      · rename_i coverage
        simp at coverage
        simp only [bindOK] at h
        obtain ⟨_,_,_,_,_,_,_,x,_,_,h⟩ := h
        split at h
        · split at h
          · rw [bindOK] at h
            obtain ⟨_,plans,h⟩ := h
            cases h
            exact .elim f coverage.1 coverage.2 (ih x) (countMethods ih plans)
          · contradiction
        · contradiction
      · contradiction
#print axioms counts
end UK3
