import research.EliminationPreservation
import research.RegistryAudit
import Yuta.Kernel.Inversion
namespace Yuta.Metatheory
open Yuta.Term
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
    rw [caseBodies routes arms] at w
    rw [runElim,l,r,w]
  | _ => simp_all only [List.length_cons,raises,runUniv,runGlobal,runPi,runLam,runSigma,
       runApp,runPack,runSplit,runFam,runIntro,List.map_cons,List.map_nil,List.cons.injEq]

def Closed (ds : Table) := ∀ key e, ds.lookup key = some e → ∀ s, run s e = e

/-! A table of definitions is an action, so its laws are those of `SigMap`. -/

theorem closedTable {ds : Table} (cl : Closed ds) : (SigMap.table ds).Closed := by
  intro key s
  simp only [SigMap.table]
  cases e : ds.lookup key with
  | none => exact runGlobal _ _
  | some v => exact cl key v e s

theorem expandSub {ds : Table} (cl : Closed ds) (xs t) :
    expand ds (Yuta.Term.subst xs t) = Yuta.Term.subst (xs.map (expand ds)) (expand ds t) := by
  simpa only [SigMap.table_eq] using SigMap.actSub (closedTable cl) xs t

theorem extendBody {d e out body} (h : Env.extend d e = .ok out)
    (src : e.source = .definition body) : Judges d [] body e.binding.ty := by
  unfold Env.extend at h
  simp only [src] at h
  split at h
  · contradiction
  · simp only [bindOK] at h
    obtain ⟨_,_,_,_,_,_,_,a,_,b,_⟩ := h
    exact convert (sound d _ a) b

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
        have k := SigMap.natural (closedTable cl) z z (by intros; simp [lift,z,mapVars,SigMap.act]) body
        rw [z0,SigMap.table_eq] at k
        exact k.symm
      rw [← z1,runRun]
      have id : run s ∘ z = z := funext fun _ => runUniv _ _
      rw [id]
    · exact cl _ _ eq _
  · exact cl

def extendOne (e : Entry) (d : Env) : E (ForInStep Env) := do
  if !(e.source matches .definition _) then throw "unresolved input"
  let next ← d.extend e
  return .yield next

-- A fresh declaration cannot change the meaning of a previously checked term.
def Fresh (es : List Entry) (key : String) := ∀ e ∈ es, e.name ≠ key

theorem extendInfo {d e out body} (h : Env.extend d e = .ok out)
    (src : e.source = .definition body) : Fresh d.globals e.name ∧
    (∃ a, Judges d [] e.binding.ty a) ∧ out = {d with globals := e::d.globals} := by
  unfold Env.extend at h
  simp only [src] at h
  split at h
  · contradiction
  · rename_i no
    simp only [bindOK,pureOK] at h
    obtain ⟨_,a,_,_,_,_,_,_,_,_,_,_,eq⟩ := h
    exact ⟨by simpa [Fresh,List.any_eq_true] using no,⟨_,sound d _ a⟩,eq.symm⟩

-- Induction on the declarations that the checker actually accepted. The
-- environment and the expansion table grow together, oldest entry first.
theorem foldFrom {d : Env} {rest es : List Entry} {ds : Table} {out : Env}
    (run : forIn rest {d with globals := es} extendOne = .ok out)
    (P : List Entry → Table → Prop) (base : P es ds)
    (step : ∀ {xs table} {e : Entry} {body}, P xs table → e.source = .definition body →
      Env.extend {d with globals := xs} e = .ok {d with globals := e::xs} →
      Fresh xs e.name → (∃ a, Judges {d with globals := xs} [] e.binding.ty a) →
      P (e::xs) ((e.name,expand table body)::table)) :
    P (rest.reverse ++ es) (rest.foldl add ds) := by
  induction rest generalizing es ds with
  | nil => exact base
  | cons e rest ih =>
    rw [List.forIn_cons,bindOK] at run
    obtain ⟨_,x,tail⟩ := run
    unfold extendOne at x
    cases src : e.source with
    | moduleInput | external => rw [src] at x; contradiction
    | definition body =>
      simp only [src,Bool.not_true,Bool.false_eq_true,ite_false,bindOK,pureOK] at x
      obtain ⟨_,check,rfl⟩ := x
      obtain ⟨fresh,ty,rfl⟩ := extendInfo check src
      simp only [List.reverse_cons,List.append_assoc,List.singleton_append,List.foldl_cons]
      apply ih tail
      rw [add,src]
      exact step base src check fresh ty

theorem loop {ds : Table} (cl : Closed ds) {es : List Entry} {d out}
    (h : forIn es d extendOne = .ok out) : Closed (es.foldl add ds) := by
  refine foldFrom (d := d) (es := d.globals) (ds := ds) h (fun _ => Closed) cl ?_
  intro xs table e body prev src check _ _
  simpa only [add,src] using addClosed prev check

theorem familyPrefix {d : Env} (ok : d.audit true = .ok ()) :
    ∃ out, forIn d.globals.reverse {d with globals := []} extendOne = .ok out := by
  have run := (auditFold ok (fun _ => True) trivial (by intros; trivial)).2.2
  unfold Env.audit at ok
  obtain ⟨_,h,_⟩ := bindOK.mp ok
  unfold Env.rebuild at h
  split at h
  · obtain ⟨p,f,h⟩ := bindOK.mp h
    have eq : p = {d with globals := []} := Except.ok.inj (f.symm.trans run)
    subst p
    simp only at h
    split at h
    · obtain ⟨out,g,_⟩ := bindOK.mp h
      exact ⟨out,g⟩
    · contradiction
  · contradiction

theorem audit {d : Env} (ok : d.audit true = .ok ()) : Closed (definitions d) := by
  obtain ⟨_,h⟩ := familyPrefix ok
  exact loop (ds := []) (by simp [Closed]) h

#print axioms familyPrefix

theorem checkedClosed {q : Request} {d t} (ok : q.check d t = .ok ()) :
    Closed (definitions d) := audit (checkedAudit ok)

theorem expandApps (ds : Table) (t : Expr) (xs : List Expr) :
    expand ds (apps t xs) = apps (expand ds t) (xs.map (expand ds)) := by
  simpa only [SigMap.table_eq] using SigMap.actApps (θ := .table ds) t xs

theorem expandInputs (ds : Table) (key p m bs xs bits) :
    (inputs key p m bs xs bits).map (expand ds) =
      inputs key p (expand ds m) (bs.map (expand ds)) (xs.map (expand ds)) bits := by
  have k := SigMap.actInputs (θ := .table ds) key p m bs xs bits
  rwa [SigMap.table_eq] at k

theorem expandPar {ds : Table} (cl : Closed ds) {t u} (p : Par t u) :
    Par (expand ds t) (expand ds u) := by
  simpa only [SigMap.table_eq] using SigMap.par (closedTable cl) p

theorem expandStar {ds : Table} (cl : Closed ds) {t u} (p : Star t u) :
    Star (expand ds t) (expand ds u) := p.map _ (expandPar cl)

theorem expandJoin {ds : Table} (cl : Closed ds) {t u} (p : Join t u) :
    Join (expand ds t) (expand ds u) := p.map _ (expandPar cl)

theorem expandedSteps {q : Request} {d t u} (ok : q.check d t = .ok ()) (p : Star t u) :
    Star (expanded d t) (expanded d u) :=
  expandStar (checkedClosed ok) p

theorem expandedConversion {q : Request} {d t a b}
    (ok : q.check d t = .ok ()) (p : Join a b) :
    Join (expanded d a) (expanded d b) :=
  (expandJoin (checkedClosed ok) p)

theorem commuting {d q t u} (r : Result d q t) (p : Star t u) :
    Join (expanded d u) r.term :=
  confluence (expandedSteps r.input p) r.reached

#print axioms checkedClosed
#print axioms expandedConversion
#print axioms commuting
end Delta
end Yuta.Metatheory
