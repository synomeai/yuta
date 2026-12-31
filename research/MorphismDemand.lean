import Yuta.Kernel.MorphismLaws
import research.DeclarationMorphismLaws

open Yuta.Typing (TypesWith Listed)
open Yuta.Typing.Ordered (asSig)

/-! Unfolding definitions as a filled telescope, and normalization of programs
whose holes were filled after checking. -/
namespace Yuta.Metatheory
open Yuta.Term
open YutaUsage (D Q Grant Fits Rig rank)

variable {d e : Env}

/-- A term that no table changes mentions no global. -/
theorem SigMap.actClean {t : Expr} (clean : ∀ ds, expand ds t = t) (φ : String → String)
    (g g' : String → Expr) : SigMap.act ⟨φ,g⟩ t = SigMap.act ⟨φ,g'⟩ t := by
  induction t using Expr.rec
    (motive_2 := fun xs => (∀ ds, xs.map (expand ds) = xs) →
      xs.map (SigMap.act ⟨φ,g⟩) = xs.map (SigMap.act ⟨φ,g'⟩)) with
  | global key =>
    have h := clean [(key,.univ 0)]
    simp [expand] at h
  | _ => simp_all [SigMap.act,expand,forall_and]

theorem auditClean (ok : d.audit true = .ok ()) {key f} (found : family d key = .ok f)
    (φ : String → String) (g g' : String → Expr) :
    f.indices.map (SigMap.act ⟨φ,g⟩) = f.indices.map (SigMap.act ⟨φ,g'⟩) ∧
      f.rows.map (SigMap.row ⟨φ,g⟩) = f.rows.map (SigMap.row ⟨φ,g'⟩) := by
  have h := Delta.familyClean ok found
  have all : ∀ {xs : List Expr}, (∀ ds, xs.map (expand ds) = xs) →
      xs.map (SigMap.act ⟨φ,g⟩) = xs.map (SigMap.act ⟨φ,g'⟩) := by
    intro xs clean
    apply List.map_congr_left
    intro t mem
    refine SigMap.actClean (fun ds => ?_) φ g g'
    have eq := clean ds
    rw [List.map_eq_iff] at eq
    obtain ⟨i,lt,rfl⟩ := List.getElem_of_mem mem
    simpa [lt] using (eq i).symm
  refine ⟨all fun ds => (h ds).1,?_⟩
  apply List.map_congr_left
  intro r mem
  simp only [SigMap.row,Row.mk.injEq]
  refine ⟨?_,all fun ds => ((h ds).2 r mem).2⟩
  apply List.map_congr_left
  intro x hx
  have ty := fun ds => ((h ds).2 r mem).1 x hx
  cases x with
  | stored b =>
    simp only [SigMap.field,SigMap.binder]
    rw [SigMap.actClean (t := b.ty) (fun ds => ty ds) φ g g']
  | child m ix =>
    simp only [SigMap.field]
    rw [all (xs := ix) fun ds => by simpa [Field.binding,expand] using ty ds]

/-- Families need to be compared only once, whatever fills the globals. -/
theorem familiesOf {A : String → Bool} {φ : String → String} (ok : d.audit true = .ok ())
    (h : ∀ key f, family d key = .ok f → ∃ f', family e (φ key) = .ok f' ∧
      f'.indices = f.indices.map (SigMap.act ⟨φ,.global⟩) ∧
      (if A key then f.rows = [] else f'.rows = f.rows.map (SigMap.row ⟨φ,.global⟩))) :
    Families d e A φ := by
  intro g key f found
  obtain ⟨f',found',ix,rows⟩ := h key f found
  obtain ⟨a,b⟩ := auditClean ok found φ .global g
  exact ⟨f',found',ix.trans a,by split at rows <;> simp_all⟩

theorem sameFamilies (ok : d.audit true = .ok ()) :
    Families d {d with globals := []} (fun _ => false) id := by
  apply familiesOf ok
  intro key f found
  have act : SigMap.act ⟨id,.global⟩ = id := funext SigMap.actId
  have fld : SigMap.field ⟨id,.global⟩ = id := by
    funext x; cases x <;> simp [SigMap.field,SigMap.binder,act]
  have row : SigMap.row ⟨id,.global⟩ = id := by funext r; simp [SigMap.row,act,fld]
  exact ⟨f,found,by simp [act],by simp [row]⟩

theorem wireZeros (n : Nat) (u : Uses) : wire (List.replicate n zero) u = zero := by
  induction n generalizing u with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ,wire,ih,scaleZero,zeroPlus]

theorem extendUse {a out body} (h : Env.extend d a = .ok out) (src : a.source = .definition body) :
    ∃ p, infer d limit true [] body = .ok p ∧ same p.ty a.binding.ty = .ok () ∧
      Capture (resources d []) p.use ∧ Ghost (resources d []) p.use := by
  obtain ⟨p,run,eq,cap⟩ := (Delta.extendRead h).2.2.2.2 body src
  have each : ∀ i b, (resources d [])[i]? = some b →
      (b.mode.weight.get 0 = .many ∨ (p.use i).get 0 = 0) ∧ (b.mode.weight.get 1 = 0 → (p.use i).get 1 = 0) := by
    intro i b found
    simp only [resources,List.nil_append,List.getElem?_map,Option.map_eq_some_iff] at found
    obtain ⟨x,found,rfl⟩ := found
    have fits := Yuta.Decision.Total.CapturesOnlyReusable.iff_zipIdx.mp cap (x,i)
      (List.mem_zipIdx_iff_getElem?.mpr found)
    exact (capture_iff.mp fits).imp_right And.left
  exact ⟨p,run,eq,fun i b f => (Usage.absorb_iff ..).mpr (each i b f).1,fun i b f => (each i b f).2⟩

/-- Definitions of an audited environment form a filled telescope over its
families, and their images use nothing. -/
theorem unfolding (ok : d.audit true = .ok ()) :
    Filled d {d with globals := []} (fun _ => false) d.globals (SigMap.table (definitions d))
      (List.replicate d.globals.length zero) := by
  have sig := signature (scopedWithoutGlobals (Env.auditScoped ok))
  refine Delta.fold (d := d) (Delta.familyPrefix ok)
    (fun es ds => Filled d {d with globals := []} (fun _ => false) es (SigMap.table ds)
      (List.replicate es.length zero)) (.nil (sameFamilies ok)) ?_
  intro es ds a body w src check fresh ty _ _
  obtain ⟨p,run,same,cap,_⟩ := extendUse check src
  rw [SigMap.tableCons,List.length_cons,List.replicate_succ,← SigMap.actTable]
  have image := w.morphism.spends sig (counts _ _ run) (avoidsNone _) w.closedFlow (captureUpper cap)
  rw [wireZeros] at image
  exact .cons w fresh ty (w.morphism.typed sig (convert (sound _ _ run) same) (avoidsNone _))
    (fun _ => image) (fun _ _ _ _ => YutaUsage.Rig.az _)

/-- Unfolding definitions keeps the usage of every variable. Typing alone was
`Delta.checkedExpansion`; both are now the same instance of one theorem. -/
theorem expandedUse {q : Request} {t} (h : q.check d t = .ok ()) :
    let g := q.ctx.map (Delta.onBinding (definitions d))
    TypesWith Listed (asSig {d with globals := []}) g (expanded d t) (expanded d q.expected) ∧
    ∃ p, infer d limit true q.ctx t = .ok p ∧
      Spends {d with globals := []} g (expanded d t) (fun i => if i < g.length then p.use i else 0) ∧
      InBudget (resources {d with globals := []} g) (fun i => if i < g.length then p.use i else 0) := by
  obtain ⟨form,p,a,run,na,ne,budget⟩ := accepted h
  have ok := checkedAudit h
  have sig := signature (scopedWithoutGlobals (Env.auditScoped ok))
  have w := unfolding ok
  have typed := (Yuta.Typing.Ordered.listed (checkedType h))
  obtain ⟨x,y⟩ := w.preserves sig typed (counts d _ run) (avoidsNone t) (Usage.upperBudget budget)
  have z := besidesBudget (e := {d with globals := []}) (θ := SigMap.table (definitions d))
    (vs := List.replicate d.globals.length zero) (by intro _ _ i; exact i.elim0) budget
  have g : q.ctx.map (SigMap.table (definitions d)).binder = q.ctx.map (Delta.onBinding (definitions d)) :=
    List.map_congr_left fun b _ => by simp [SigMap.binder,Delta.onBinding,SigMap.actTable]
  have u : besides (wire (List.replicate d.globals.length zero)) q.ctx.length p.use =
      fun i => if i < q.ctx.length then p.use i else 0 := by
    funext i; rw [besidesAt,wireZeros]; rfl
  rw [g,SigMap.actTable] at y
  rw [g,SigMap.actTable,SigMap.actTable] at x
  rw [u] at y z
  rw [g] at z
  simp only [List.length_map]
  exact ⟨x,p,run,y,z⟩

/-! Programs filled after checking -/

/-- `e` has been audited, but the filled term has not been checked. Only the
morphism is needed: it terminates and computes to a value of its type. -/
theorem Morphism.canonical {A : String → Bool} {θ : SigMap} (ok : e.audit true = .ok ())
    (w : Morphism d {e with globals := []} A θ) {t a} (j : TypesWith Listed (asSig d) [] t a)
    (av : avoids A t = true) :
    ∃ b u, Canonical.Value {e with globals := []} (θ.act a) u ∧
      ∀ n ≥ b, computeAt n (θ.act t) = .ok u := by
  have sc := scopedWithoutGlobals (Env.auditScoped ok)
  have k := w.typed (signature sc) j av
  obtain ⟨b,u,all⟩ := Compute.ends (strongNormalization ok .nil k)
  have p := all b (Nat.le_refl _)
  have r := multiType sc k (Compute.star p)
  have n : normal u = true := completeForm p (Delta.noGlobals r rfl)
  exact ⟨b,u,Canonical.value r n,all⟩

#print axioms unfolding
#print axioms expandedUse
#print axioms Morphism.canonical
end Yuta.Metatheory
