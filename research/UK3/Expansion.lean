import research.UK3.Signature
import research.UK3.Meaning
namespace UK3
open UK2
namespace Delta

-- Free local indices can occur only in the checking context.
theorem bound {d g t a} (j : Judges d g t a) (s : Sub) :
    run (raises s g.length) t = t := by
  induction j using Judges.rec
    (motive_2 := fun g _ _ xs _ => xs.map (run (raises s g.length)) = xs)
    (motive_3 := fun g _ _ cs _ => (cs.map (fun x => x.2.2)).map (run (raises s g.length)) =
      cs.map (fun x => x.2.2)) with
  | var e =>
    rw [runUnder]
    simp [mapVars,List.getElem?_eq_some_iff.mp e |>.choose]
  | elim f routes arms _ _ _ _ l r w =>
    have cut : ∀ (rs : List (Row × Nat)) (p : Routes) (bs : List Expr),
        rs.length = bs.length → p.length = bs.length →
        ((rs.zip (p.zip bs)).map (fun x => x.2.2)) = bs := by
      intro rs
      induction rs with
      | nil => intros p bs h _; cases bs <;> simp_all
      | cons x xs ih =>
        intro p bs h k
        cases p <;> cases bs <;> simp_all
    rw [cut _ _ _ (by simpa using arms.symm)
      (routes.trans arms.symm)] at w
    rw [runElim,l,r,w]
  | _ => simp_all only [List.length_cons,raises,runUniv,runGlobal,runPi,runLam,runSigma,
       runApp,runPack,runSplit,runFam,runIntro,List.map_cons,List.map_nil,List.cons.injEq]

abbrev Table := List (String × Expr)
def Closed (ds : Table) := ∀ key e, ds.lookup key = some e → ∀ s, run s e = e

theorem natural {ds : Table} (closed : Closed ds) (s r : Sub)
    (stable : ∀ n i, expand ds (lift n (s i)) = lift n (r i)) (t : Expr) :
    expand ds (run s t) = run r (expand ds t) := by
  suffices ∀ d, expand ds (mapVars (atDepth s) d t) =
      mapVars (atDepth r) d (expand ds t) from this 0
  induction t using Expr.rec
    (motive_2 := fun xs => ∀ d,
     (xs.map (mapVars (atDepth s) d)).map (expand ds) =
     (xs.map (expand ds)).map (mapVars (atDepth r) d)) with
  | var => intro d; simp only [mapVars,expand]; split <;> simp [expand,atDepth,stable]
  | global key =>
    intro d
    simp only [mapVars,expand]
    cases e : ds.lookup key with
    | none => simp [mapVars]
    | some v => rw [← runUnder]; exact (closed key v e _).symm
  | _ => intros; simp only [mapVars,expand,List.map_nil,List.map_cons, *]

theorem expandLift {ds : Table} (closed : Closed ds) (n t) :
    expand ds (lift n t) = lift n (expand ds t) := by
  rw [← runShift]
  apply natural closed
  intros; simp [lift,mapVars,expand]

theorem expandRun {ds : Table} (closed : Closed ds) (s t) :
    expand ds (run s t) = run (expand ds ∘ s) (expand ds t) :=
  natural closed _ _ (fun n i => expandLift closed n (s i)) _

theorem expandSub {ds : Table} (closed : Closed ds) (xs t) :
    expand ds (UK2.subst xs t) = UK2.subst (xs.map (expand ds)) (expand ds t) := by
  rw [← runPlug,← runPlug,expandRun closed]
  congr 1
  funext i
  simp only [Function.comp_apply,plug,List.getElem?_map,List.length_map]
  cases xs[i]? <;> simp [expand]


theorem extendBody {d e out body} (h : Env.extend d e = .ok out)
    (src : e.source = .definition body) : Judges d [] body e.binding.ty := by
  unfold Env.extend at h
  simp only [src] at h
  split at h
  · contradiction
  · simp only [bindOK] at h
    obtain ⟨_,_,_,_,_,_,_,a,_,b,_⟩ := h
    exact convert (sound d 512 a) b

def add (ds : Table) (e : Entry) : Table :=
  match e.source with
  | .definition body => (e.name,expand ds body)::ds
  | _ => ds

theorem addClosed {ds : Table} (cl : Closed ds) {d e out} (h : Env.extend d e = .ok out) :
    Closed (add ds e) := by
  unfold add
  split
  · rename_i body src
    intro key t eq s
    simp only [List.lookup_cons] at eq
    split at eq
    · cases eq
      let z : Sub := fun _ => .univ 0
      have z0 : run z body = body := bound (extendBody h src) z
      have z1 : run z (expand ds body) = expand ds body := by
        rw [← natural cl z z (by intros; simp [lift,z,mapVars,expand]),z0]
      rw [← z1,runRun]
      have id : run s ∘ z = z := funext fun _ => runUniv _ _
      rw [id]
    · exact cl _ _ eq _
  · exact cl

def extendOne (e : Entry) (d : Env) : E (ForInStep Env) := do
  if !(e.source matches .definition _) then throw "unresolved input"
  let next ← d.extend e
  return .yield next

theorem loop {ds : Table} (cl : Closed ds) {es : List Entry} {d out}
    (h : forIn es d extendOne = .ok out) : Closed (es.foldl add ds) := by
  induction es generalizing ds d with
  | nil => exact cl
  | cons e es ih =>
    rw [List.forIn_cons,bindOK] at h
    obtain ⟨_,x,tail⟩ := h
    unfold extendOne at x
    split at x
    · simp only [Bool.not_true,Bool.false_eq_true,ite_false,bindOK] at x
      obtain ⟨_,ok,eq⟩ := x
      cases eq
      exact ih (addClosed cl ok) tail
    · simp only [Bool.not_false,ite_true] at x; contradiction

theorem audit {d : Env} (ok : d.audit true = .ok ()) : Closed (definitions d) := by
  unfold Env.audit at ok
  rw [bindOK] at ok
  obtain ⟨_,h,_⟩ := ok
  unfold Env.rebuild at h
  split at h
  · rw [bindOK] at h
    obtain ⟨_,_,h⟩ := h
    simp only at h
    split at h
    · rw [bindOK] at h
      obtain ⟨_,h,_⟩ := h
      exact loop (es := d.globals.reverse) (ds := []) (by simp [Closed]) h
    · contradiction
  · contradiction

theorem checkedClosed {q : Request} {d t} (ok : q.check d t = .ok ()) :
    Closed (definitions d) := by
  have h := (accepted ok).1
  unfold Request.form at h
  rw [bindOK] at h
  obtain ⟨_,a,_⟩ := h
  exact audit a

theorem expandApps (ds : Table) (t : Expr) (xs : List Expr) :
    expand ds (apps t xs) = apps (expand ds t) (xs.map (expand ds)) := by
  induction xs generalizing t <;> simp_all [apps,expand]

theorem expandInputs (ds : Table) (key p m bs xs bits) :
    (inputs key p m bs xs bits).map (expand ds) =
      inputs key p (expand ds m) (bs.map (expand ds)) (xs.map (expand ds)) bits := by
  induction xs generalizing bits with
  | nil => simp [inputs]
  | cons x xs ih =>
    cases bits with
    | nil => simp [inputs]
    | cons bit bits => unfold inputs at *; cases bit <;> simp [ih,expand]

-- Parallel contraction remains valid after global expansion. In particular
-- newly exposed head redexes need not be contracted by the same step.
theorem expandPar {ds : Table} (cl : Closed ds) {t u} (p : Par t u) :
    Par (expand ds t) (expand ds u) := by
  induction p using Par.rec
      (motive_2 := fun xs ys _ => Pars (xs.map (expand ds)) (ys.map (expand ds))) with
  | global => exact .same _
  | beta _ _ h k =>
    rw [expand,expand,expandSub cl]; exact .beta h k
  | pair _ _ _ h k l =>
    rw [expand,expand,expandSub cl]; exact .pair h k l
  | iota _ _ _ arm route len a b c =>
    rw [expand,expand,expandApps,expandInputs]
    exact .iota a b c (by simp [arm]) route (by simpa using len)
  | _ => simp only [expand,List.map_cons,List.map_nil]; constructor <;> assumption

theorem expandStar {ds : Table} (cl : Closed ds) {t u} (p : Star t u) :
    Star (expand ds t) (expand ds u) := p.map _ (expandPar cl)

theorem expandJoin {ds : Table} (cl : Closed ds) {t u} (p : Join t u) :
    Join (expand ds t) (expand ds u) := p.map _ (expandPar cl)

theorem expandedSteps {q : Request} {d t u} (ok : q.check d t = .ok ()) (p : Star t u) :
    Star (expanded d t) (expanded d u) :=
  expandStar (checkedClosed ok) p

theorem expandedConversion {q : Request} {d t a b}
    (ok : q.check d t = .ok ()) (p : Converts a b) :
    Converts (expanded d a) (expanded d b) :=
  .joined (expandJoin (checkedClosed ok) p.meaning)

theorem commuting {d q t u} (r : Result d q t) (p : Star t u) :
    Join (expanded d u) r.term :=
  confluence (expandedSteps r.input p) (normStar r.computed)

#print axioms checkedClosed
#print axioms expandedConversion
#print axioms commuting
end Delta
end UK3
