import Yuta.Surface.Observation
import Tests.SourceProof.Approval
import Yuta.Surface.Witness
import Tests.SourceProof.Translation
import Yuta.Kernel.Runs

/-! A sufficient fragment for semantic evidence, separate from operational
approval. Constructor identity comes from the checked table, not its tag alone. -/
namespace Surface
open Yuta.Term Yuta.Metatheory Yuta.Observation

namespace Meaning
open Translation

variable (own all : List Spec) (n : Nat) (w : World)

/-- Simple evidence for closed nullary data constructors, products and
equations on data and functions acting as the identity on a data type. No rereading hypothesis. -/
inductive Witness : Ty → Val → Expr → Prop
  | leaf {md d c t}
      (mine : md ∈ own) (home : own.find? (·.name == md.name) = some md)
      (decl : md.items.findSome? (dataItem d.name) = some d) (known : d.ctors.isSome = true)
      (place : all.find? (·.name == md.name) = some md)
      (ctor : (d.ctors.getD []).find? (·.name == c.name) = some c)
      (empty : c.fields = []) (plain : c.result = none)
      (made : (target w).builds t md.name d.name c.name []) :
      Witness (.data md.name d.name [] []) (.con c.name []) t
  | pair {a b x y t u v}
      (left : Witness a x u) (right : Witness (b fun _ => some x) y v)
      (made : (target w).pairs t u v) :
      Witness (.sigma a b) (.pair x y) t
  | equation {m x args ix lhs rhs v u proof}
      (left : Comp.gives lhs v) (right : Comp.gives rhs v)
      (value : Witness (.data m x args ix) v u) :
      Witness (.eq (.data m x args ix) lhs rhs) .proof proof
  | identity {m x args ix f t}
      (src : ∀ v, Comp.gives (applyAt all · f [v]) v)
      (dst : ∀ u, Star (.app t u) u) :
      Witness (.pi (.data m x args ix) (fun _ => .data m x args ix)) f t

theorem Witness.sound {a v t} (h : Witness own all w a v t)
    (D : Declared) (R : (target w).Data) (read : Reads all n D)
    (render : (target w).Renders own all n D R) :
    (target w).Stands all D R a v t := by
  induction h with
  | @leaf md d c t mine home decl known place ctor empty plain made =>
    simp only [Target.Stands]
    apply (render.2.2.2 md d mine home decl known ..).mpr
    constructor
    · apply (read ..).mpr
      refine ⟨md,d,c,[],[],place,decl,ctor,rfl,rfl,?_⟩
      rw [empty,Fields,plain]
    · refine ⟨c,[],[],ctor,rfl,made,?_⟩
      rw [empty,Target.Renders.fields]
      trivial
  | pair _ _ made l r =>
    simp only [Target.Stands]
    exact ⟨_,_,_,_,rfl,made,l,r⟩
  | equation l r _ ih =>
    simp only [Target.Stands] at ih ⊢
    exact ⟨_,_,l,r,by rw [Same]; exact render.1 _ _ _ _ _ _ ih⟩
  | identity src dst =>
    simp only [Target.Stands]
    intro v u hu
    exact ⟨v,src v,render.2.1 _ _ _ _ _ _ _ (Join.symm (dst u).join) hu⟩

/-- The per-declaration evidence is independent of the logical relation
chosen to interpret the data declarations. -/
def Supported (m : Spec) (d : FnDecl) (args : List Ty) (t : Expr) :=
  ∃ v, Runs all m.name [] (.name d.pos d.name []) v ∧ Witness own all w (stated all n m d args) v t

theorem faithful_of_supported (more : List Spec) (made : Spec → FnDecl → List Ty → Expr → Prop)
    (cover : ∀ m ∈ own, ∀ d, .fn d ∈ m.items → d.body.isSome = true →
      ∀ args t, made m d args t → Supported own (own ++ more) n w m d args t) :
    (target w).Faithful own more n made := by
  intro D R read render _ m hm d hd body args t h
  obtain ⟨v,runs,e⟩ := cover m hm d hd body args t h
  exact ⟨v,e.sound own _ n w D R read render,fun _ => runs⟩

open YutaUsage

/-- Quantifying over the spelling and position also covers local shadowing. -/
theorem apply_identity (all : List Spec) (home name : String) (p : Pos) (v : Val) :
    applyAt all 2 (.fn home [] [name] (.name p name [])) [v] = some v := by
  simp [applyAt,evalAt,local_,List.lookup]

theorem identity_witness (home name m x : String)
    (args : List Ty) (ix : List Comp) (p : Pos) (k : Calls) (mode : Grant) (a : Expr) :
    Witness own all w (.pi (.data m x args ix) (fun _ => .data m x args ix))
      (.fn home [] [name] (.name p name [])) (.lam k mode a (.var 0)) := by
  apply Witness.identity
  · exact fun v => ⟨2,apply_identity all home name p v⟩
  · intro u
    have h : Star (.app (.lam k mode a (.var 0)) u) (Yuta.Term.subst [u] (.var 0)) :=
      .cons (.beta (.same _) (.same _)) .refl
    simpa [Yuta.Term.subst,Yuta.Term.mapVars,lift_zero] using h

theorem dead_fields {k : String} : ∀ {fs : List Field} {xs : List Expr}, (∀ f ∈ fs, (f.binding k).mode.live = false) →
    Yuta.Observation.retained ((fs.zip xs).map fun (b,x) => ((b.binding k).mode,x)) = []
  | [],_,_ => by simp [Yuta.Observation.retained]
  | _::_,[],_ => by simp [Yuta.Observation.retained]
  | f::fs,x::xs,h => by
    have ih := dead_fields (xs := xs) fun g m => h g (List.mem_cons_of_mem _ m)
    have a := h f (List.mem_cons_self ..)
    simp only [Yuta.Observation.retained,List.zip_cons_cons,List.map_cons,List.flatMap_cons] at ih ⊢
    rw [ih]
    simp [Yuta.Observation.visible,a]

/-- A nullary constructor certified from the source has the same family
and tag in the actual machine observation. The table must contain the
corresponding row, with nothing in it that is there at run time. No claim
about the printed spelling. -/
theorem leaf_to_machine {m x : String} {src r : Expr} {v : Val}
    (e : Witness own all w (.data m x [] []) v (w.env.kernel.module.scope.at_ (w.env.kernel.entry src)))
    (obs : w.env.kernel.Observed src r)
    (rows : ∀ c k j ps, v = .con c [] → ctorAt w k j m x c ps →
      ∃ f row, family w.env.kernel.families k = .ok f ∧ f.rows[j]? = some row ∧ row.fields.length = ps ∧
        ∀ a ∈ row.fields, (a.binding k).mode.live = false) :
    ∃ c k j ps z, v = .con c [] ∧ ctorAt w k j m x c ps ∧
      w.env.kernel.load src = .ok z ∧ Machine.view w.env.kernel.families z = .ok (.node k j []) := by
  generalize ty : Ty.data m x [] [] = a at e
  cases e with
  | leaf _ _ _ _ _ _ _ _ made =>
    cases ty
    obtain ⟨k,j,ps,at_,path⟩ := made
    obtain ⟨f,row,hf,hr,len,dead⟩ := rows _ k j _ rfl at_
    obtain ⟨answer,z,b,load,view,proj⟩ := obs
    obtain ⟨p,settled⟩ := Compute.correct answer
    obtain ⟨u,a,q⟩ := path
    obtain ⟨xs,eq,parts⟩ := Yuta.Metatheory.Star.introFields (q.trans (Machine.meets a p settled))
    subst r
    refine ⟨_,k,j,_,z,rfl,at_,load,?_⟩
    have size : xs.length = ps.length := parts.size.symm.trans (congrArg List.length (List.append_nil (α := Expr) ps))
    have shown : Yuta.Observation.payload w.env.kernel.families limit (.intro k j xs) = .ok (.node k j []) := by
      have next : limit = (limit - 1) + 1 := by decide
      rw [next,Yuta.Observation.payload]
      have bindOK {α β : Type} (a : α) (k : α → E β) : (Except.ok a >>= k) = k a := rfl
      have same : row.fields.length = xs.length := len.trans size.symm
      simp [hf,hr,same,dead_fields dead,bindOK]
      rfl
    exact view.trans (congrArg Except.ok (Except.ok.inj (proj.symm.trans shown)))
  | _ => cases ty

end Meaning

/-- Two aliases of the same family differ only in their open parameter.
Reading them back must also distinguish those parameters under a binder. -/
private def readOpenAliases : Option Bool := do
  let d ← (default : Kernel).push (.const "A" ⟨.index,.univ 0⟩ none)
  let d ← d.push (.const "B" ⟨.index,.univ 0⟩ none)
  let shape : String → Family := fun k => ⟨[],[⟨[.stored ⟨.index,.global k⟩],[]⟩]⟩
  let d ← d.push (.data "P" false false (shape "A") none)
  let f ← d.needs.get? "P"
  let d ← d.alias "Q" false (shape "B") ⟨f.name,[.global "B"],⟨d.fams,d.log⟩⟩
  let t := Expr.pi .many .index (.fam "P" []) (.fam "Q" [])
  let u ← (d.answer t).toOption
  return (d.read u).toOption == some t
#guard readOpenAliases == some true

end Surface

#print axioms Surface.Meaning.faithful_of_supported
#print axioms Surface.Meaning.leaf_to_machine
