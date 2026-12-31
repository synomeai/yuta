import Yuta.Kernel.Conservation
import research.BudgetEndpoints

open Yuta.Typing (TypesWith Listed)
open Yuta.Typing.Ordered (asSig)

namespace Yuta.Metatheory
open Yuta.Term Expr
open YutaUsage (D Grant Q rank Rig Fits)
variable {d : Env} {g : Ctx} {key : String} {p : Routes} {m : Expr} {bs : List Expr}

theorem checkedIota {q : Request} (sc : RowScopes d) {x u}
    (ok : q.check d (.elim key p m bs x) = .ok ())
    (red : step (.elim key p m bs x) = some u) : Yuta.Typing.Types (asSig d) q.ctx u q.expected := by
  rw [← auditTyping (checkedAudit ok)]
  obtain ⟨_,_,_,typed,a,b,_⟩ := accepted ok
  exact .conv (inferIota sc typed red) (.both a b)
#print axioms checkedIota

theorem iotaPreservation {q : Request} {d key p m bs x u}
    (ok : q.check d (.elim key p m bs x) = .ok ())
    (red : step (.elim key p m bs x) = some u) : Yuta.Typing.Types (asSig d) q.ctx u q.expected :=
  checkedIota (rowScopes (checkedEnv ok)) ok red

#print axioms iotaPreservation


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
    (a : Expr) (fn : TypesWith Listed (asSig d) g f (Yuta.Term.subst seen (tele .once modes a))) (paid : Spends d g f u) :
    Spends d g (apps f xs) (plus u v) := by
  induction modes generalizing seen xs f u v with
  | nil => cases args; cases use; rw [plusZero]; exact paid
  | cons b ms ih =>
    cases args with
    | @cons _ x _ _ _ _ _ head tail =>
      cases use with
      | @cons _ _ w _ _ _ _ paidX rest =>
        obtain ⟨next,fn⟩ := stepTele head fn
        have call := Spends.app fn (.refl _) paid (Actuals.cons (x := x) (u := w) (b := b.mode) paidX .nil)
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
  have init : BranchPrefix (Inst d g) {} [] [] := ⟨rfl,rfl,.nil⟩
  have typed := (argumentsGrow el (seen := []) growOK
    (sc _ _ el.found row (List.mem_of_getElem? tag)).1 args init).typed
  rw [List.append_nil,List.reverse_reverse] at typed
  have use := growCosts el arms bill (v := zero) (vs := []) growOK src (by rw [zeroPlus]; exact .nil)
  rw [List.nil_append,zeroPlus] at use
  refine ⟨_,spendList typed use (s.goal key j row m) ?_ pay,withinCharge cap w⟩
  simpa [expectedTele] using fn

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
  rw [dispatch arm route (len.trans (by simpa using (Yuta.Typing.instLength args).symm))] at red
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
    Yuta.Typing.Types (asSig d) q.ctx u q.expected ∧ ∃ before after,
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
end Yuta.Metatheory
