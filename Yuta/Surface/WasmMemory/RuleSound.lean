import Yuta.Surface.WasmMemory.Rules
namespace Surface.Wasm.Memory.Path.LinearIR
open Pool

variable {D : Layout} {rs : List (Nat × Root)} {s t : State} {ns : Bank}
    {u : View} {r v d : Nat} {k : Kind} {c : Context} {api : Interface} {tail : List Task}
    {ts : Types} {a b : Facts} {m n : Mode} {abi : Targets}

theorem holds_shape (align : Align rs a m) (h : Holds D ts.info u ns rs m)
    (defs : D.defs = ts.defs) :
    Forest ts.defs u a ns ∧
    ∀ v r off kind, a.fields.lookup v = some (r,off,kind) → Field ts.info u ns v r off := by
  rw [← defs,align.2]
  cases m with
  | localAt r k prior =>
    refine ⟨h.1.forest align.1,?_⟩
    cases prior with
    | none => simp [Mode.fields]
    | some q =>
      intro v root off kind eq
      by_cases e : v = r
      · subst v
        simp [Mode.fields] at eq
        obtain ⟨rfl,rfl,_⟩ := eq
        exact h.2 _ rfl
      · simp [Mode.fields,List.lookup_cons,beq_eq_false_iff_ne.mpr e] at eq
  | pending =>
    obtain ⟨_,_,_,_,b,_⟩ := h
    exact ⟨b.forest a align.1,by simp [Mode.fields]⟩
  | reading r v d j k =>
    obtain ⟨⟨_,_,_,_,b,_,loan⟩,decl⟩ := h
    refine ⟨b.forest a align.1,?_⟩
    intro dest root off kind eq
    by_cases e : dest = d
    · subst dest
      simp [Mode.fields] at eq
      obtain ⟨rfl,rfl,_⟩ := eq
      exact loan.field decl
    · simp [Mode.fields,List.lookup_cons,beq_eq_false_iff_ne.mpr e] at eq

theorem Code.align (code : Code D ts abi rs a m tail) : Align rs a m := by
  cases code <;> assumption

theorem mark_shape (defs : D.defs = ts.defs) (pr : Calls D abi api c.invoke)
    (h : mark D ts abi rs a tail u ns) : Shape ts api a tail u ns := by
  obtain ⟨nd,m,code,real⟩ := h
  obtain ⟨f,fields⟩ := holds_shape code.align real defs
  refine ⟨f,fields,?_⟩
  cases code with
  | atom al rule ok _ =>
    cases rule with
    | pack => exact ⟨by simp,by simp [limit]⟩
    | bin => trivial
    | tag | imm =>
      intro scalar
      simp [Facts.scalar,al.1,Mode.roots,names,Kind.root,Kind.field] at scalar
    | scalar | sharedField => exact fun _ => real.1.scalar
    | load => trivial
    | direct target =>
      obtain ⟨_,input⟩ := real.1.datum
      exact (pr.direct _ _ _ target).domain input
    | ptr target => exact ptr_domain (pr.unpacked _ _ target) real.1 nd
  | split | cases | choose | branch | join | copy | give | again | call => trivial

theorem Instruction.sound {i : Ins} {ys : List Value} {l : List Task}
    (info : c.info = ts.info) (pr : Calls D abi api c.invoke)
    (defs : D.defs = ts.defs) (observed : Recorded c.plan b) (align : Align rs a m) (ok : scan ts a i = .ok b)
    (rule : Instruction D abi rs ts.info m i n)
    (real : Holds D ts.info (view s) ns rs m)
    (safe : Safe c s) (back : Backed s.heap ns)
    (step : Step c s (.ins i::tail) t l) (ans : Answer c s ys (.ins i::tail)) :
    l = tail ∧ Holds D ts.info (view t)
      (update c.plan api (view s) ns (view t) ys (.ins i::tail)) rs n := by
  cases rule with
  | pack p fresh =>
    obtain ⟨e,h⟩ := pack_step (api := api) (ys := ys) p fresh real.1 safe.1 back step
    exact ⟨e,h,by simp⟩
  | @tag r key j k v fresh ne =>
    have root : a.roots.lookup r = some (.cell key) := by
      simp [align.1,Mode.roots,names,Kind.root,Kind.field]
    have hit : (widths c.plan v r)[j.val]? = some 2 := by
      obtain ⟨_,_,_,value,_⟩ := real.1
      generalize (view s).val r = p at value
      cases value with
      | box decl slot =>
        rw [defs] at decl
        simp [observed.cell ok root decl,rowWidths,slot]
    exact tag_step hit fresh ne real.1 safe.1 back step
  | imm fresh =>
    obtain ⟨e,h⟩ := imm_step (api := api) (ys := ys) real.1 fresh safe.1 step
    exact ⟨e,h,by simp⟩
  | bin fresh ne =>
    cases step with
    | set e =>
      simp only [setExp] at e
      split at e <;> cases e
      refine ⟨rfl,relocate real.1 rfl rfl ?_ (put_ne ne _ _) (put_ne ne _ _),by simp⟩
      intro a i h; exact ⟨put_ne (fresh a i h) _ _,put_ne (fresh a i h) _ _⟩
  | scalar notRoot fresh ne =>
    have hit := observed.scalar ok (by rw [align.1]; exact notRoot)
    obtain ⟨e,h⟩ := scalar_step (api := api) (ys := ys) real.1 fresh ne hit step
    exact ⟨e,h,by simp⟩
  | sharedField notRoot fresh ne protect =>
    have hit := observed.scalar ok (by rw [align.1]; exact notRoot)
    obtain ⟨e,h⟩ := scalar_step (api := api) (ys := ys) real.1 fresh ne hit step
    refine ⟨e,?_,?_⟩
    · simpa only [update,hit,ne_eq,not_true_eq_false,and_false,↓reduceIte] using h
    · intro q eq; cases eq
      simp only [update,hit,ne_eq,not_true_eq_false,and_false,↓reduceIte]
      exact scalar_field (real.2 _ rfl) protect hit step
  | load decl fresh ne =>
    obtain ⟨e,h,f⟩ := load_step real.1 decl fresh ne safe.1 (info ▸ safe.2) back step
    exact ⟨e,h,by intro q eq; cases eq; exact f⟩
  | direct target fresh =>
    obtain ⟨e,h⟩ := direct_step (pr.direct _ _ _ target) pr.toCallEffects safe.1 back real.1 fresh step ans
    exact ⟨e,h,by simp⟩
  | @ptr r j k _ d _ target fresh ne =>
    have hit := observed.ptr (row := [k.field]) ok (by
      simp [align.1,Mode.roots,names,Kind.root])
    obtain ⟨e,h⟩ := ptr_step (ys := ys) (pr.unpacked _ _ target) pr.toCallEffects fresh ne hit real.1 safe.1 back step
    exact ⟨e,h,by simp⟩

end Surface.Wasm.Memory.Path.LinearIR
