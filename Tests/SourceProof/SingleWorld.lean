import Tests.SourceProof.Reread
import Tests.SourceProof.Halts

/-! The correspondence needed at a single-world entry is about names.
The source treatment of erased laws is discharged here. -/
namespace Surface.Reread
open Yuta.Term Yuta.Metatheory

/-- Conditions independent of the hint table and of reading the source.
The last field compares the two name lookups, before and after the
rewriting of unobserved law bodies. -/
structure SingleWorld (ms : List Spec) (w : World) : Prop where
  ground : Here w.env.kernel.fams.sig (marksOf [wholePiece ms w]) Plain
    (wholePiece ms w).map (actualView ms w default [] false "") (startOf w)
  names : ∀ x ∈ fnNames ms, (x == "refl") = false ∧ isUpper x = false
  params : ∀ m ∈ ms, ∀ d : FnDecl, .fn d ∈ m.items → "refl" ∉ d.params.map Param.name
  keys : ∀ k e f, (k,e) ∈ w.fns → e.state = .done f → f.key = k
  defined : ∀ m ∈ ms, ∀ d : FnDecl, .fn d ∈ m.items → d.law = false → d.body.isSome = true →
    ∀ k e f, (k,e) ∈ w.fns → e.state = .done f →
    (k == m.name ++ "." ++ d.name || k.startsWith (m.name ++ "." ++ d.name ++ "[")) = true →
    ∃ t, (running w).lookup k = some t
  lookup : ∀ m ∈ ms, ∀ x owner d home g,
    let v := actualView ms w m [] false ""
    ownerOf v x = some (owner,d) →
    Meaning.body (Placing.sources ms (wholeOf ms w)) m.name x = some (home,g) →
    baseOf v owner d = home ++ "." ++ g.name

variable {ms : List Spec} {w : World}

private theorem sourceDecl {m : Spec} {θ : SigMap} {eqs} {g : FnDecl} {b}
    (mem : m ∈ sources ms (comparedWorld w) θ eqs) (item : .fn g ∈ m.items)
    (body : g.body = some b) :
    ∃ n ∈ ms, n.name = m.name ∧ ∃ d : FnDecl, .fn d ∈ n.items ∧ d.name = g.name ∧
      d.params = g.params ∧ d.body.isSome = true ∧
      let made := w.fns.filterMap fun (k,(e : FnEntry)) =>
        let base := n.name ++ "." ++ d.name
        if k == base || k.startsWith (base ++ "[") then
          (match e.state with | .done f => some f | _ => none) else none
      (d.body = some b ∧ (d.law = false ∨ ∀ f ∈ made, ((running w).lookup f.key).isSome = true)) ∨
      (b = .name d.pos "refl" [] ∧ ∀ f ∈ made, proofB eqs d.params.length (θ.act f.ty) = true) := by
  obtain ⟨n,i,rfl⟩ := List.mem_map.mp mem
  obtain ⟨j,a,e⟩ := List.mem_map.mp item
  cases j with
  | use | data => cases e
  | fn d =>
    refine ⟨n,i,rfl,d,a,?_⟩
    dsimp only at e
    split at e
    · rename_i h
      cases e
      exact ⟨rfl,rfl,by simp [body],.inl ⟨body,(Bool.or_eq_true _ _).mp h |>.imp
        (by simp) List.all_eq_true.mp⟩⟩
    · split at e
      · rename_i proof
        cases e
        dsimp only at body
        obtain ⟨_,a,rfl⟩ := Option.map_eq_some_iff.mp body
        exact ⟨rfl,rfl,by simp [a],.inr ⟨rfl,fun f i => (proofAt_eq ..).symm.trans (List.all_eq_true.mp proof f i)⟩⟩
      · cases e; cases body


theorem SingleWorld.prepared (h : SingleWorld ms w) :
    Prepared w.env.kernel.fams.sig (marksOf [wholePiece ms w]) ms
      (Placing.sources ms (wholeOf ms w)) w (wholePiece ms w).map where
  ground := h.ground
  names := h.names
  keys := h.keys
  resolve := by
    rintro home v x f m' g b ⟨_,_,mod,i,rfl,tps,law,owner,rfl⟩
      ⟨o,decl,k,e,own,entry,st,test⟩ hb body
    have same := h.lookup mod i x o decl m' g own hb
    obtain ⟨m,mem,rfl,item⟩ := bodyMem hb
    obtain ⟨n,mem',eq,d,raw,name,ps,present,how⟩ :=
      sourceDecl (w := w) (ms := ms) (θ := (wholePiece ms w).map)
        (eqs := eqsOf [wholePiece ms w]) mem item body
    have key := h.keys _ _ _ entry st
    subst k
    have matchKey : (f.key == n.name ++ "." ++ d.name ||
        f.key.startsWith (n.name ++ "." ++ d.name ++ "[")) = true := by
      rw [eq,name,← same]
      split at test
      · exact Bool.or_eq_true _ _ |>.mpr (.inl (beq_iff_eq.mpr test))
      · exact Bool.or_eq_true _ _ |>.mpr (.inr test)
    have incl : f ∈ w.fns.filterMap (fun (k,(e : FnEntry)) =>
        let base := n.name ++ "." ++ d.name
        if k == base || k.startsWith (base ++ "[") then
          (match e.state with | .done f => some f | _ => none) else none) := by
      refine List.mem_filterMap.mpr ⟨(_,e),entry,?_⟩
      dsimp only
      rw [ite_eq_left matchKey,st]
    rcases how with ⟨db,either⟩ | ⟨rfl,proof⟩
    · refine .inr ⟨n,mem',eq,d,raw,db,by rw [ps],matchKey,?_⟩
      rcases either with data | defs
      · exact h.defined n mem' d raw data present _ _ _ entry st matchKey
      · exact Option.isSome_iff_exists.mp (defs _ incl)
    · refine .inl ⟨_,rfl,?_,?_⟩
      · rw [← ps]; exact h.params _ mem' _ raw
      · rw [← ps]; exact endsOf eqsMark (proof _ incl)

/-- Direct entry for a completed single world. No additional execution
of the reader, certificate or kernel is required by this implication. -/
theorem SingleWorld.answer (H : Tables) {all : List Spec} {b : World}
    (single : b.substitutions = []) (written : b.core.written all = .ok ms)
    (ok : everythingWith H all b = .ok ()) (h : SingleWorld ms b.core) :
    let pieces := [wholePiece ms b.core]
    let srcs := Placing.sources ms (wholeOf ms b.core)
    ∀ {m x r p ts N val}, meant? pieces m x = some r →
      Meaning.evalAt srcs N m [] (.name p x ts) = some val →
      ∀ K, At b.core.env.kernel.fams.sig (marksOf pieces) srcs K val
        (r.val.1.map.glob r.val.2.key) (r.val.1.map.act r.val.2.ty) :=
  answerOfEverything H single written ok h.prepared

/-- The original single-world conclusion at the checked entry. The
completion check replaces the six static hypotheses of SingleWorld. -/
theorem acceptedSingle (H : Tables) {all : List Spec} {b : World}
    (single : b.substitutions = []) (written : b.core.written all = .ok ms)
    (ok : everythingWith H all b = .ok ()) (whole : Whole b.core) :
    let pieces := [wholePiece ms b.core]
    let srcs := Placing.sources ms (wholeOf ms b.core)
    ∀ {m x r p ts N val}, meant? pieces m x = some r →
      Meaning.evalAt srcs N m [] (.name p x ts) = some val →
      ∀ K, At b.core.env.kernel.fams.sig (marksOf pieces) srcs K val
        (r.val.1.map.glob r.val.2.key) (r.val.1.map.act r.val.2.ty) := by
  have h : Preserves ms b := acceptedWith H written ok whole
  unfold Preserves sites at h
  rw [single] at h
  exact @h

#print axioms acceptedSingle
#print axioms SingleWorld.prepared
#print axioms SingleWorld.answer
end Surface.Reread
