import Yuta.Kernel.UK3.Budget

namespace UK3
open UK2 Expr
open YutaUsage (D Mode Q rank Rig Fits)
variable {d : Env} {g : Ctx} {key : String} {p : Routes} {m : Expr} {bs : List Expr}

@[simp] theorem plusZero (u : Uses) : plus u zero = u :=
  funext fun _ => by unfold plus zero; rw [Rig.ac,Rig.za]
@[simp] theorem zeroPlus (u : Uses) : plus zero u = u := funext fun _ => Rig.za _
theorem plusAssoc (u v w : Uses) : plus (plus u v) w = plus u (plus v w) :=
  funext fun _ => Rig.aa _ _ _
theorem plusComm (u v : Uses) : plus u v = plus v u := funext fun _ => Rig.ac _ _
theorem plusLeft (u v w : Uses) : plus u (plus v w) = plus v (plus u w) := by
  rw [← plusAssoc,plusComm u,plusAssoc]
theorem scaleAdd (a : D) (u v : Uses) :
    times a (plus u v) = plus (times a u) (times a v) := funext fun _ => Rig.dist _ _ _

def calls (k : Uses) : List Mode → Uses
  | [] => zero
  | b::ms => plus (times b.weight k) (calls k ms)

theorem appendActual {ms xs v ns ys w}
    (a : Actuals d g ms xs v) (b : Actuals d g ns ys w) :
    Actuals d g (ms ++ ns) (xs ++ ys) (plus v w) := by
  induction ms generalizing xs v with
  | nil => cases a; rw [zeroPlus]; exact b
  | cons _ _ ih =>
    cases a with
    | cons x tail => rw [plusAssoc]; exact .cons x (ih tail)

theorem spendList {seen modes xs f u v}
    (args : Inst d g seen modes xs) (use : Actuals d g (modes.map Binder.mode) xs v)
    (a : Expr) (fn : Judges d g f (UK2.subst seen (arrows modes a))) (paid : Spends d g f u) :
    Spends d g (apps f xs) (plus u v) := by
  induction modes generalizing seen xs f u v with
  | nil => cases args; cases use; rw [plusZero]; exact paid
  | cons b ms ih =>
    cases args with
    | @cons _ x _ _ _ _ head tail =>
      cases use with
      | @cons _ _ w _ _ _ _ paidX rest =>
        rw [← runPlug,show arrows (b::ms) a = .pi .once b.mode b.ty (arrows ms a) from rfl,
          runPi,runPlug] at fn
        have next := Judges.app fn .refl (x := x) (.cons (by simpa using head) .nil)
        rw [openOne] at next
        have call := Spends.app fn .refl paid (Actuals.cons (x := x) (u := w) (b := b.mode) paidX .nil)
        rw [plusZero] at call
        rw [← plusAssoc]
        simpa [apps] using ih tail rest next call

theorem growCosts {f : Family} (el : Elimination d g key p m bs f)
    {ps} {k : Uses} (arms : Alternatives d g key (f.rows.zipIdx.zip (p.zip bs)) ps) (bill : Bill ps k)
    {fs bits xs s out u vs v}
    (scope : grow key m s fs bits = .ok out)
    (src : Actuals d g ((fs.map (Field.binding key)).map Binder.mode) xs u)
    (pre : Actuals d g (s.ctx.reverse.map Binder.mode) vs (plus v (calls k s.recursive))) :
    Actuals d g (out.ctx.reverse.map Binder.mode) (vs ++ inputs key p m bs xs bits)
      (plus (plus v u) (calls k out.recursive)) := by
  induction fs generalizing s bits xs u vs v with
  | nil =>
    cases src
    cases bits with
    | cons => simp [grow,throw] at scope
    | nil =>
      rw [grow] at scope
      cases scope
      simpa [inputs] using pre
  | cons field fs ih =>
    cases src with
    | @cons _ x w _ _ rest _ px tail =>
      cases bits with
      | nil => simp [grow,throw] at scope
      | cons r rs =>
        cases r with
        | false =>
          rw [grow] at scope
          have a := appendActual pre (Actuals.cons (x := x) (b := (field.binding key).mode) (u := w) px .nil)
          rw [plusZero,plusAssoc,plusComm (calls _ _),← plusAssoc] at a
          have next := ih (vs := vs ++ [x]) (v := plus v (times (field.binding key).mode.weight w))
            scope tail (by simpa [Branch.push,Branch.arg] using a)
          simpa [inputs,plusAssoc] using next
        | true =>
          cases field with
          | stored => rw [grow] at scope; contradiction
          | child mode ix =>
            rw [grow] at scope
            let y := Expr.elim key p m bs x
            have py : mode.consumes = true → Spends d g y (plus w k) :=
              fun h => .elim el.found el.routes el.arms (px h) arms bill
            have px' : (keep mode).consumes = true → Spends d g x w :=
              fun h => px (keepConsumes h)
            have a := appendActual pre (Actuals.cons (b := keep mode) (u := w) (x := x)
              px' (Actuals.cons (b := mode) py .nil))
            rw [plusZero,scaleAdd,← plusAssoc (times (keep mode).weight w),
              show plus (times (keep mode).weight w) (times mode.weight w) = times mode.weight w from
                funext fun i => keepDemand mode (w i),
              plusAssoc,plusLeft (calls _ _),← plusAssoc v,plusComm (calls _ _)] at a
            have next := ih (vs := vs ++ [x,y]) (v := plus v (times mode.weight w))
              scope tail (by simpa [Branch.push,Branch.arg,Binder.descend,Binder.index,calls] using a)
            simpa [inputs,plusAssoc,y,Field.binding] using next

theorem sameRec {fs bits m' s s' t t'}
    (a : grow key m s fs bits = .ok t) (b : grow key m' s' fs bits = .ok t')
    (e : s.recursive = s'.recursive) : t.recursive = t'.recursive := by
  induction fs generalizing bits s s' with
  | nil =>
    cases bits with
    | nil => rw [grow] at a b; cases a; cases b; exact e
    | cons => simp [grow,throw] at a
  | cons f fs ih =>
    cases bits with
    | nil => simp [grow,throw] at a
    | cons z zs =>
      cases z with
      | false => rw [grow] at a b; exact ih a b e
      | true =>
        cases f with
        | stored => rw [grow] at a; contradiction
        | child => rw [grow] at a b; exact ih a b (congrArg (List.cons _) e)

theorem built {row bits s} (ok : branchScope key row bits m = .ok s) :
    grow key m {} row.fields bits = .ok s ∧ bits.length = row.fields.length := by
  unfold branchScope at ok
  rw [bindOK] at ok
  obtain ⟨_,h,t⟩ := ok
  simp only at t
  split at t
  · rename_i he
    cases t
    simp at he
    exact ⟨h,he.1.1⟩
  · contradiction

theorem branchPaid {cs : Cases} {k} {ps} (ok : Alternatives d g key cs ps) (bill : ∀ p ∈ ps, Pays p.1 p.2 k) {row j bits arm s}
    (mem : ((row,j),bits,arm) ∈ cs) (scope : branchScope key row bits m = .ok s) :
    ∃ w, Spends d g arm w ∧ Pays s.recursive w k := by
  induction cs generalizing ps with
  | nil => contradiction
  | cons c cs ih =>
    cases ok with
    | branch h term rest =>
      rcases List.mem_cons.mp mem with eq | tail
      · cases eq
        rw [sameRec (built scope).1 (built h).1 rfl]
        exact ⟨_,term,bill _ (List.mem_cons_self ..)⟩
      · exact ih rest (fun p m => bill p (List.mem_cons_of_mem _ m)) tail

theorem chargeEq (k : Uses) (ms : List Mode) (i : Nat) (c : Fin 2) :
    rank (((calls k ms) i).get c) = min 2 (descentCost ms c * rank ((k i).get c)) := by
  have add : ∀ x y : Q, rank (x+y) = min 2 (rank x + rank y) := by
    intro x y; cases x <;> cases y <;> decide
  have mul : ∀ x y : Q, rank (x*y) = min 2 (rank x * rank y) := by
    intro x y; cases x <;> cases y <;> decide
  induction ms with
  | nil => simp [descentCost]; rfl
  | cons b ms ih =>
    change rank (b.weight.get c * (k i).get c + ((calls k ms) i).get c) = _
    rw [add,mul,ih]
    unfold descentCost
    rw [List.map_cons,List.sum_cons,Nat.add_mul]
    omega

def Within (v u : Uses) := ∀ i c,
  rank ((v i).get c) ≤ rank ((u i).get c) ∧
  (rank ((u i).get c) ≤ 1 → (v i).get c = (u i).get c)

theorem withinCharge {ms w k} (h : Pays ms w k) (u : Uses) :
    Within (plus w (plus u (calls k ms))) (plus u k) := by
  rw [plusLeft]
  intro i c
  have cost := h i c
  have eq := chargeEq k ms i c
  unfold FitsArm at cost
  change rank ((u i).get c + ((w i).get c + ((calls k ms) i).get c)) ≤
    rank ((u i).get c + (k i).get c) ∧ _
  have add : ∀ x y : Q, rank (x+y) = min 2 (rank x + rank y) := by
    intro x y; cases x <;> cases y <;> decide
  have inj : ∀ x y : Q, rank x = rank y → x = y := by
    intro x y; cases x <;> cases y <;> decide
  constructor
  · simp only [add]; omega
  · intro l
    apply inj
    change rank ((u i).get c + ((w i).get c + ((calls k ms) i).get c)) =
      rank ((u i).get c + (k i).get c)
    change rank ((u i).get c + (k i).get c) ≤ 1 at l
    simp only [add] at l ⊢
    omega

theorem Within.budget {u v frame} (h : Within v u) (ok : InBudget frame u) :
    InBudget frame v := by
  intro i c
  obtain ⟨l,r⟩ := ok i c
  obtain ⟨bound,fixed⟩ := h i c
  refine ⟨?_,Nat.le_trans bound r⟩
  by_cases small : rank ((u i).get c) ≤ 1
  · rw [fixed small]; exact l
  have z : ∀ m : Mode, 1 < rank (m.weight.get c) → rank (m.low.get c) = 0 := by
    intro m
    match c with
    | 0 | 1 => cases m with
      | index | copied => decide
      | pass a => cases a <;> decide
  rw [z _ (by omega)]
  exact Nat.zero_le _

theorem payBranch (sc : RowScopes d) {j : Nat} {xs f w ps k bits fn} {row : Row}
    (el : Elimination d g key p m bs f)
    (tag : f.rows[j]? = some row)
    (args : Inst d g [] (row.fields.map (Field.binding key)) xs)
    (src : Actuals d g ((row.fields.map (Field.binding key)).map Binder.mode) xs w)
    (arms : Alternatives d g key (f.rows.zipIdx.zip (p.zip bs)) ps) (bill : Bill ps k)
    (arm : bs[j]? = some fn) (route : p[j]? = some bits) :
    ∃ v, Spends d g (apps fn (inputs key p m bs xs bits)) v ∧ Within v (plus w k) := by
  have z : f.rows.zipIdx[j]? = some (row,j) := by simp [tag]
  have mem := List.mem_of_getElem? (zipAt z (zipAt route arm))
  obtain ⟨s,scope,fn⟩ := selected el.methods mem
  obtain ⟨_,pay,cap⟩ := branchPaid arms (fun _ => bill.pays) mem scope
  obtain ⟨growOK,_⟩ := built scope
  have init : Prefix d g {} [] [] := ⟨rfl,rfl,.nil⟩
  have typed := (argumentsGrow el (seen := []) growOK
    (sc _ _ el.found row (List.mem_of_getElem? tag)).1 args init).typed
  rw [List.append_nil,List.reverse_reverse] at typed
  have use := growCosts el arms bill (v := zero) (vs := []) growOK src (by rw [zeroPlus]; exact .nil)
  rw [List.nil_append,zeroPlus] at use
  refine ⟨_,spendList typed use (s.goal key j row m) ?_ pay,withinCharge cap w⟩
  simpa [arrows,Branch.expected,List.foldr_reverse] using fn

theorem payStep (sc : RowScopes d) {j xs f a n ps k u}
    (el : Elimination d g key p m bs f)
    (subj : infer d n true g (.intro key j xs) = .ok a)
    (arms : Alternatives d g key (f.rows.zipIdx.zip (p.zip bs)) ps) (bill : Bill ps k)
    (red : step (.elim key p m bs (.intro key j xs)) = some u) :
    ∃ v, Spends d g u v ∧ Within v (plus a.use k) := by
  obtain ⟨row,tag,args,_⟩ := introInfo el.found subj
  have src : Actuals d g ((row.fields.map (Field.binding key)).map Binder.mode) xs a.use := by
    cases counts d n subj with
    | intro found got paid =>
      rw [el.found] at found
      cases found
      rw [tag] at got
      cases got
      exact paid
  have idx := List.getElem?_eq_some_iff.mp tag
  have ja : j < bs.length := by rw [el.arms]; exact idx.choose
  have jr : j < p.length := by rw [el.routes]; exact idx.choose
  have arm := List.getElem?_eq_getElem ja
  have route := List.getElem?_eq_getElem jr
  have z : f.rows.zipIdx[j]? = some (row,j) := by simp [tag]
  have mem := List.mem_of_getElem? (zipAt z (zipAt route arm))
  obtain ⟨_,scope,_⟩ := selected el.methods mem
  obtain ⟨_,len⟩ := built scope
  rw [dispatch arm route (len.trans (by simpa using (instLength args).symm))] at red
  cases red
  exact payBranch sc el tag args src arms bill arm route

theorem inferPayment (sc : RowScopes d) {n x a u}
    (ok : infer d n true g (.elim key p m bs x) = .ok a)
    (red : step (.elim key p m bs x) = some u) : ∃ v, Spends d g u v ∧ Within v a.use := by
  cases x with
  | intro k j xs =>
    by_cases eq : key = k
    · subst k
      cases n with
      | zero => rw [infer] at ok; contradiction
      | succ n =>
        simp only [infer,bindOK] at ok
        obtain ⟨_,found,h⟩ := ok
        split at h
        · rename_i coverage
          simp at coverage
          simp only [bindOK] at h
          obtain ⟨_,mot,_,land,_,conv,_,subj,_,ty,h⟩ := h
          split at h
          · split at h
            · rename_i r
              have e := eq_of_beq r
              subst_vars
              rw [bindOK] at h
              obtain ⟨_,arms,h⟩ := h
              cases h
              exact payStep sc ⟨found,coverage.1,coverage.2,
                ⟨_,convert (.conv (sound d n mot) (.computed land)) conv⟩,methods (sound d n) arms⟩ subj (countMethods (counts d n) arms) (chargeBill _) red
            · contradiction
          · contradiction
        · contradiction
    · simp [step,eq,guard] at red; contradiction
  | _ => simp [step] at red

theorem iotaSafety {q : Request} {x u} (ok : q.check d (.elim key p m bs x) = .ok ())
    (red : step (.elim key p m bs x) = some u) :
    Judges d q.ctx u q.expected ∧ ∃ before after,
      q.measure d (.elim key p m bs x) true = .ok before ∧
      Spends d q.ctx u after ∧ Within after before ∧ InBudget (resources d q.ctx) after := by
  obtain ⟨pre,measured,budget⟩ := inventory ok
  refine ⟨iotaPreservation ok red,pre,?_⟩
  have original := measured
  unfold Request.measure Request.measureAt at measured
  simp only [bindOK,pureOK] at measured
  obtain ⟨_,_,_,chk,_,_,rfl⟩ := measured
  obtain ⟨v,use,bound⟩ := inferPayment (rowScopes (checkedEnv ok)) chk red
  exact ⟨v,original,use,bound,bound.budget budget⟩

#print axioms iotaSafety
end UK3
