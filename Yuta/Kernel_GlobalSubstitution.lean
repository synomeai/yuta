import Yuta.Kernel_ExpansionCommutation

open Yuta.Typing (TypesWith Listed)
open Yuta.Typing.Ordered (asSig)

namespace Yuta.Typing
open Yuta.Term Yuta.Metatheory

/-- A typed term depends only on the images of names in its signature.
The resolution policy determines which global declarations are visible. -/
theorem TypesWith.agreeNames {R : Resolution} {d : Sig} {g t a} {θ η : SigMap}
    (j : TypesWith R d g t a)
    (families : ∀ k f, d.find k = some f → θ.fam k = η.fam k)
    (globals : ∀ k c, R d k c → θ.glob k = η.glob k) : θ.act t = η.act t := by
  induction j using Types.induct
    (motive_2 := fun _ _ _ xs _ => xs.map θ.act = xs.map η.act)
    (motive_3 := fun _ _ _ _ _ _ cs _ => (cs.map (fun x => x.2.2)).map θ.act =
      (cs.map (fun x => x.2.2)).map η.act) with
  | global h => rw [SigMap.act,SigMap.act,globals _ _ h]
  | fam f _ ih | intro f _ _ ih => rw [SigMap.act,SigMap.act,families _ _ f,ih]
  | elim f routes arms _ _ _ _ _ _ r l w =>
    rw [caseBodies routes arms] at w
    rw [SigMap.act,SigMap.act,families _ _ f,l,r,w]
  | _ => simp_all only [SigMap.act,List.map_cons,List.map_nil,List.cons.injEq]

end Yuta.Typing

namespace Yuta.Metatheory.Delta
open Yuta.Term

def Images (d : Env) (ds : Table) :=
  ∀ e ∈ d.globals, TypesWith Listed (asSig {d with globals := []}) [] (expand ds (.global e.name)) (expand ds e.binding.ty)

/-- A name that was not declared cannot occur. -/
theorem _root_.Yuta.Metatheory.SigMap.unaffected {t a : Expr} {key : String} {d g} (j : TypesWith Listed (asSig d) g t a)
    (fresh : Delta.Fresh d.globals key) (θ : SigMap) (x : Expr) :
    SigMap.act ⟨θ.fam,fun k => if k = key then x else θ.glob k⟩ t = θ.act t := by
  refine Yuta.Typing.TypesWith.agreeNames j (fun _ _ _ => rfl) ?_
  intro k c h
  obtain ⟨_,_,mem,eq,rfl⟩ := Yuta.Typing.Ordered.sourceEntry h
  have neq := fresh _ (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp mem))
  subst k
  exact ite_eq_right neq

theorem unaffected {d g t a} (j : TypesWith Listed (asSig d) g t a) {key} (h : Fresh d.globals key)
    (ds : Table) (u : Expr) : expand ((key,u)::ds) t = expand ds t := by
  rw [← SigMap.actTable,← SigMap.actTable,SigMap.tableCons]
  exact SigMap.unaffected j h _ u

-- A fresh name changes neither the types nor the bodies of older entries.
private def Stable (es : List Entry) :=
  ∀ e ∈ es, ∀ key, Fresh es key → ∀ ds u,
    expand ((key,u)::ds) e.binding.ty = expand ds e.binding.ty ∧
    ∀ body, e.source = .definition body → expand ((key,u)::ds) body = expand ds body

theorem fold {d : Env}
    (start : ∃ out, forIn d.globals.reverse {d with globals := []} extendOne = .ok out)
    (P : List Entry → Table → Prop) (base : P [] [])
    (step : ∀ {xs table} {e : Entry} {body}, P xs table → e.source = .definition body →
      Env.extend {d with globals := xs} e = .ok {d with globals := e::xs} →
      Fresh xs e.name → (∃ a, TypesWith Listed (asSig {d with globals := xs}) [] e.binding.ty a) →
      Closed table → (∀ z ∈ xs, ∀ u,
        expand ((e.name,u)::table) z.binding.ty = expand table z.binding.ty ∧
        ∀ b, z.source = .definition b → expand ((e.name,u)::table) b = expand table b) →
      P (e::xs) ((e.name,expand table body)::table)) :
    P d.globals (definitions d) := by
  obtain ⟨_,run⟩ := start
  suffices P (d.globals.reverse.reverse ++ []) (d.globals.reverse.foldl add []) ∧
      Closed (d.globals.reverse.foldl add []) ∧ Stable (d.globals.reverse.reverse ++ []) by
    rw [List.reverse_reverse,List.append_nil] at this
    exact this.1
  refine foldFrom (d := d) (es := []) (ds := []) run
    (fun es ds => P es ds ∧ Closed ds ∧ Stable es) ⟨base,by simp [Closed],by simp [Stable]⟩ ?_
  rintro xs table e body ⟨prev,cl,safe⟩ src check fresh ty
  refine ⟨step prev src check fresh ty cl (fun z m => safe z m _ fresh table),?_,?_⟩
  · simpa only [add,src] using addClosed cl check
  · intro z mem key hk ds u
    have tail : Fresh xs key := fun a m => hk a (List.mem_cons_of_mem _ m)
    rcases List.mem_cons.mp mem with rfl | old
    · exact ⟨unaffected ty.choose_spec tail ds u,fun b h => unaffected (extendBody check h) tail ds u⟩
    · exact safe z old key tail ds u

theorem Images.cons {d : Env} {ds : Table} {e : Entry} {body : Expr}
    (im : Images d ds) (fresh : Fresh d.globals e.name)
    (ty : ∃ a, TypesWith Listed (asSig d) [] e.binding.ty a)
    (keep : ∀ z ∈ d.globals, expand ((e.name,expand ds body)::ds) z.binding.ty = expand ds z.binding.ty)
    (typed : TypesWith Listed (asSig {d with globals := []}) [] (expand ds body) (expand ds e.binding.ty)) :
    Images {d with globals := e::d.globals} ((e.name,expand ds body)::ds) := by
  intro z mem
  rcases List.mem_cons.mp mem with rfl | old
  · rw [unaffected ty.choose_spec fresh]
    simp only [expand,List.lookup_cons,beq_self_eq_true,Option.getD_some]
    exact typed
  · rw [keep z old]
    simpa [expand,List.lookup_cons,beq_eq_false_iff_ne.mpr (fresh z old)] using im z old

theorem globalImages {d : Env}
    (start : ∃ out, forIn d.globals.reverse {d with globals := []} extendOne = .ok out)
    (translate : ∀ (es : List Entry) (ds : Table), Closed ds → Images {d with globals := es} ds →
      ∀ {t a}, TypesWith Listed (asSig {d with globals := es}) [] t a →
      TypesWith Listed (asSig {d with globals := []}) [] (expand ds t) (expand ds a)) :
    Images d (definitions d) := by
  refine fold (d := d) start (fun es ds => Images {d with globals := es} ds) (by simp [Images]) ?_
  intro es ds e body im src check fresh ty cl keep
  exact Images.cons (d := {d with globals := es}) im fresh ty (fun z m => (keep z m _).1)
    (translate es ds cl im (extendBody check src))

#print axioms globalImages
end Yuta.Metatheory.Delta


namespace Yuta.Metatheory
open Yuta.Term

theorem UniqueNames.cons {es : List Entry} {e : Entry} (old : UniqueNames es)
    (fresh : Delta.Fresh es e.name) : UniqueNames (e::es) := by
  intro a x b y z
  rcases List.mem_cons.mp x with rfl|ha <;> rcases List.mem_cons.mp y with rfl|hb
  · rfl
  · exact (fresh _ hb z.symm).elim
  · exact (fresh _ ha z).elim
  · exact old _ ha _ hb z

theorem auditNames {d : Env} (ok : d.audit true = .ok ()) : UniqueNames d.globals := by
  refine Delta.fold (d := d) (Delta.familyPrefix ok) (fun es _ => UniqueNames es)
    (by simp [UniqueNames]) ?_
  exact fun prev _ _ fresh _ _ _ => prev.cons fresh

/-- On an audited environment, replace the whole judgment at once.
No expansion of the subject, context or type is needed. -/
theorem auditTyping {d : Env} (ok : d.audit true = .ok ()) :
    TypesWith Listed (asSig d) = Yuta.Typing.Types (Yuta.Typing.Ordered.asSig d) :=
  Yuta.Typing.Ordered.judges_eq_iff.mpr (Yuta.Typing.Ordered.agreeOfUnique (auditNames ok))

theorem checkedType {d : Env} {q : Request} {t : Expr} (h : q.check d t = .ok ()) :
    Yuta.Typing.Types (asSig d) q.ctx t q.expected := by
  rw [← auditTyping (checkedAudit h)]
  obtain ⟨_,_,_,i,l,r,_⟩ := accepted h
  exact .conv (sound d _ i) (.both l r)
#print axioms checkedType

theorem checkedSubstitution {d : Env} {q : Request} {t s h} (ok : q.check d t = .ok ())
    (w : Maps d s q.ctx h) : Yuta.Typing.Types (asSig d) h (run s t) (run s q.expected) := by
  rw [← auditTyping (checkedAudit ok)]
  exact substitution (signature (checkedEnv ok)) (Yuta.Typing.Ordered.listed (checkedType ok)) w

#print axioms checkedSubstitution

theorem typeUnique {d g t a b} (ok : d.audit true = .ok ())
    (j : TypesWith Listed (asSig d) g t a) (k : TypesWith Listed (asSig d) g t b) : Join a b := by
  rw [auditTyping ok] at j k
  exact Yuta.Typing.typeUnique j k

#print axioms typeUnique
end Yuta.Metatheory
