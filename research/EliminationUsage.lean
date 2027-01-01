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
theorem payBranch (sc : RowScopes d) {j : Nat} {xs f w ps k bits fn} {row : Row}
    (el : Elimination d g key p m bs f)
    (tag : f.rows[j]? = some row)
    (args : Inst d g [] (row.fields.map (Field.binding key)) xs)
    (src : Actuals d g ((row.fields.map (Field.binding key)).map Binder.mode) xs w)
    (arms : Alternatives d g key (f.rows.zipIdx.zip (p.zip bs)) ps) (bill : Bill ps k)
    (arm : bs[j]? = some fn) (route : p[j]? = some bits) :
    ∃ v, Spends d g (apps fn (inputs key p m bs xs bits)) v ∧ Within v (plus w k) := by
  have mem := caseMember tag arm route
  obtain ⟨s,scope,fn⟩ := selected el.methods mem
  obtain ⟨_,pay,cap⟩ := Yuta.Typing.branchPaid arms (fun _ => bill.pays) mem (Yuta.Typing.Ordered.scopeZero.mp scope)
  obtain ⟨growOK,_⟩ := built scope
  have init : BranchPrefix (Inst d g) {} [] [] := ⟨rfl,rfl,.nil⟩
  have typed := (argumentsGrow el (seen := []) growOK
    (sc _ _ el.found row (List.mem_of_getElem? tag)).1 args init).typed
  rw [List.append_nil,List.reverse_reverse] at typed
  have use := Yuta.Typing.growCosts (k := k) (p := p) (bs := bs)
    (fun x => .elim (Yuta.Typing.Ordered.found el.found) el.routes el.arms x arms bill)
    (v := zero) (vs := []) growOK src (by rw [zeroPlus]; exact .nil)
  rw [List.nil_append,zeroPlus] at use
  refine ⟨_,Yuta.Typing.spendList (d := asSig d) (fun _ => rfl) typed use (s.goal key j row m) ?_ pay,withinCharge cap w⟩
  simpa [expectedTele] using fn

theorem armCosts {d g key p m bs j xs u bits arm A} (sc : RowScopes d)
    (ty : TypesWith Listed (asSig d) g (.elim key p m bs (.intro key j xs)) A)
    (use : Spends d g (.elim key p m bs (.intro key j xs)) u)
    (a : bs[j]? = some arm) (r : p[j]? = some bits) :
    ∃ v, Spends d g (apps arm (inputs key p m bs xs bits)) v ∧ Within v u := by
  obtain ⟨_,_,el,subj⟩ := ty.elimInfo
  obtain ⟨_,_,found,tag,args,_⟩ := subj.shape
  rw [el.found] at found; cases found
  cases use with
  | elim f _ _ h arms bill =>
    have lookup := Yuta.Typing.Ordered.found el.found
    cases lookup.symm.trans f
    cases h with
    | intro fi t src =>
      cases lookup.symm.trans fi
      cases tag.symm.trans t
      exact payBranch sc el tag args src arms bill a r
#print axioms armCosts

theorem inferPayment (sc : RowScopes d) {n x a u}
    (ok : infer d n true g (.elim key p m bs x) = .ok a)
    (red : step (.elim key p m bs x) = some u) : ∃ v, Spends d g u v ∧ Within v a.use := by
  obtain ⟨_,_,_,_,rfl,arm,route,_,rfl⟩ := stepElim red
  exact armCosts sc (sound d n ok) (counts d n ok) arm route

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
