import research.C3.Fields

/-! Checking equation proofs without rewriting the source. A match or
rewrite may compute arbitrarily before it returns. A successful evaluation
must return proof, including under locally bound pattern variables. -/
namespace Yuta.Computation.Original
open Surface Reread Yuta.Metatheory
open Yuta.Term hiding Val cost
open Meaning (Val evalAt applyAt fits choose)
open Yuta.Admission.Moves (Ev)
open _root_.Yuta.Typing (Sig Declared)

variable {s : Sig} {M : Marks} {all : List Surface.Spec}
/-- A result can be discharged without comparing a body if all its
successful evaluations are proof values at proof types. For an empty
elimination no success is possible. The auxiliary marks are only used
to traverse the argument telescope. The conclusion always uses M. -/
def Terminal (s : Sig) (M aux : Marks) (b : Syn) (reserved : String) :=
  ∀ {all m n ρ v A}, local_ ρ reserved [] = none → evalAt all n m ρ b = some v →
    Proofs s aux A → v = .proof ∧ Proofs s M A

def Rule (s : Sig) (M : Marks) (b : Syn) (params : List (Surface.Param)) (A : Expr) :=
  ∃ aux x, Terminal s M aux b x ∧ x ∉ params.map Param.name ∧ Ends s aux params.length A

theorem pureRule {b} (h : pureProof b = true) : Terminal s M M b "refl" :=
  fun l e p => ⟨proofValue h l e,p⟩

theorem voidRule {aux p x e} : Terminal s M aux (.cases p x e []) "refl" := by
  intro all m n ρ v A _ ev _
  cases n with
  | zero => cases ev
  | succ n =>
    rw [evalAt.eq_def] at ev
    obtain ⟨_,_,ev⟩ := boundOption ev
    obtain ⟨_,h,_⟩ := boundOption ev
    cases h

def headKeys : Expr → List String
  | .pi _ _ _ t => headKeys t
  | .fam k _ => [k]
  | _ => []

def rule? (s : Sig) (ps : List Piece) (params : List (Surface.Param)) (A : Expr)
    (b : Syn) : Option (Shown (Rule s (marksOf ps) b params A)) := do
  let ⟨ne⟩ ← sure ("refl" ∉ params.map Param.name)
  match pat : b with
  | .cases _ _ _ [] =>
    let ⟨h⟩ ← sure (proofB (headKeys A) params.length A = true)
    some ⟨by rw [pat]; exact ⟨{marksOf ps with eq := fun _ => True},_,voidRule,ne,endsOf (fun _ _ => trivial) h⟩⟩
  | _ =>
    let ⟨h⟩ ← sure (proofB (eqsOf ps) params.length A = true)
    let ⟨pb⟩ ← sure (pureProof b = true)
    some ⟨⟨_,_,pureRule pb,ne,endsOf eqsMark h⟩⟩

theorem pureAt {m b aux reserved} (pb : Terminal s M aux b reserved) : ∀ {xs ρ A t K}, xs ≠ [] → Ends s aux xs.length A → reserved ∉ xs → local_ ρ reserved [] = none → At s M all K (.fn m ρ xs b) t A
  | [],_,_,_,_,n,_,_,_ => (n rfl).elim
  | x::xs,ρ,A,t,K,_,⟨k,m',X,B,e,f⟩,ne,l => by
    refine At.conv ?_ (.refl _) e
    rw [At.eq]
    refine .fn (.refl _) fun {k' m'' X' B'} e' J N lt w u r sh i a ap => ?_
    obtain ⟨eX,eB⟩ := e'.ofPi
    have l' : local_ ((x,w)::ρ) reserved [] = none := by
      have : (reserved == x) = false := by simp only [beq_eq_false_iff_ne]; intro h; subst h; exact ne (.head _)
      simpa [local_,List.lookup,this] using l
    have f' := (f u sh (i.conv eX.symm)).conv (eB.inst (.refl _)).symm
    cases N with
    | zero => simp [applyAt] at ap
    | succ N =>
      rw [applyAt.eq_def] at ap
      dsimp only at ap
      split at ap
      · rename_i e; cases e
      · rename_i e; cases e
        obtain ⟨g,p,q⟩ := Option.bind_eq_some_iff.mp ap
        rw [applyNil] at q; cases q
        obtain ⟨rfl,pr⟩ := pb l' p f'
        exact .proof pr
      · rename_i no e; cases e
        rw [applyNil] at ap; cases ap
        exact pureAt pb no f' (fun h => ne (.tail _ h)) l'


-- Discharge the table obligations with the existing checker. The empty
-- list in tables is only used for its Here and names projections.
structure Basis (s : Sig) (all : List Surface.Spec) (ps : List Piece) : Prop where
  tables : Certified s [] ps
  bodies : ∀ p ∈ ps, ∀ m v x f m' d b, Views p.mods p.world m v → Names v x f →
    Meaning.body all m x = some (m',d) → d.body = some b →
    Direct.Valid s (marksOf ps) all m' (d.params.map Param.name) b (p.map.glob f.key) (p.map.act f.ty) ∨
    Rule s (marksOf ps) b d.params (p.map.act f.ty) ∨ Told s ps p f m' d b

-- Induction on observation depth, following Program.knows. Reuse entered
-- for the complete comparison branch, including mutual recursion.
variable {ps : List Piece}
theorem Basis.knows (P : Basis s all ps) : ∀ K {θ c m v}, Joined ps θ c m v → Knows s (marksOf ps) all m K θ v := by
  intro K
  induction K using Nat.strongRecOn with
  | ind K ih =>
    intro θ c m v vw x f nm
    refine ⟨(P.tables.program.names vw nm).1,fun p ts N J w le ev => ?_⟩
    cases N with
    | zero => simp [evalAt] at ev
    | succ N =>
    have lt : cost N + 1 < cost (N+1) := by have := costStep N; have := Nat.zero_le (N*(cost N+1)); omega
    obtain ⟨n₁,n₂⟩ := P.tables.program.names vw nm
    have l : local_ ([] : List (String × Meaning.Val)) x ts = none := by unfold local_; split <;> rfl
    rw [evalAt.eq_def] at ev
    dsimp only at ev
    rw [l] at ev
    dsimp only at ev
    rw [ite_eq_right (by simp [n₁]),ite_eq_right (by simp [n₂])] at ev
    obtain ⟨⟨m',d⟩,hb,ev⟩ := boundOption ev
    obtain ⟨b,db,ev⟩ := boundOption ev
    obtain ⟨p₀,mp,rfl,rfl,vp⟩ := vw
    have pure : Rule s (marksOf ps) b d.params (p₀.map.act f.ty) →
        At s (marksOf ps) all J w (p₀.map.act (.global f.key)) (p₀.map.act f.ty) := by
      rintro ⟨aux,x,pb,ne,ends⟩
      split at ev
      · rename_i e
        rw [List.isEmpty_iff.mp e] at ends
        obtain ⟨rfl,pr⟩ := pb rfl ev ends
        exact .proof pr
      · rename_i e
        cases ev
        exact pureAt pb (fun h => e (by simpa using h)) (by simpa using ends) ne rfl
    rcases P.bodies p₀ mp _ _ _ _ _ _ _ vp nm hb db with
      ⟨nonempty,direct⟩ | rule | ⟨_,rfl,ne,ends⟩ | ⟨q,hq,f',⟨k,e,mem,st⟩,⟨hs,pos,name,own,whole,r,vo,df,en⟩,eg,et⟩
    · split at ev
      · rename_i e
        exact (nonempty (by rw [List.isEmpty_iff.mp e]; rfl)).elim
      · cases ev
        rw [Reread.SigMap.act]
        exact direct J
    · exact pure rule
    · exact pure ⟨_,_,pureRule rfl,ne,ends⟩
    have V : Joined ps q.map (startOf q.world) m' own := ⟨q,hq,rfl,rfl,vo⟩
    obtain ⟨none_,H⟩ := P.tables.program.here V
    have wq : own.w = q.world := by obtain ⟨mod,_,_,tps,law,owner,e⟩ := vo; rw [e]; rfl
    have mem : (k,e) ∈ own.w.fns := wq ▸ mem
    have df : own.w.defs.lookup f'.key = some whole := wq ▸ df
    have kf : IsTy s (One q.map) Plain f'.ty :=
      ⟨(H.made.known.fns _ _ _ mem st).2,fun θ h => by cases h; exact (H.good.right.fns _ _ _ mem st).ty⟩
    have ag := (show Ev (p₀.map.act (.global f.key)) (q.map.act (.global f'.key)) from by rw [Reread.SigMap.act,Reread.SigMap.act]; exact eg).trans
      (H.good.right.defs _ _ df)
    have H₁ : Here s (marksOf ps) Plain q.map {own with vars := []} (startOf q.world) := by
      have : {own with vars := []} = own := by rw [← none_]
      rw [this]; exact H
    have go := fun {K'} (le : K' ≤ K) => entered P.tables.declared P.tables.closed H
      (K := K') (ρ := [])
      (fun I l => ih I (by omega) V) (.refl _ _) H H₁ kf (H.made.known.defs _ _ df).2 en .nil
    refine At.conv ?_ ag et
    split at ev
    · rename_i e
      exact (go (K' := J+cost N+1) (by omega)).1 (by rw [List.isEmpty_iff.mp e]; rfl) (by omega) ev
    · rename_i e
      cases ev
      exact (go (K' := J) (by omega)).2 fun e' => e (by simpa using e')

theorem Basis.right (P : Basis s all ps) {θ c m v x f p ts w}
    (vw : Joined ps θ c m v) (nm : Names v x f)
    (ev : Meaning.Runs all m [] (.name p x ts) w) (K) :
    At s (marksOf ps) all K w (θ.act (.global f.key)) (θ.act f.ty) := by
  obtain ⟨n,h⟩ := ev
  exact (P.knows (K+cost n) vw x f nm).2 p ts n K w (Nat.le_refl _) h

def basis? (l : Kernel) (ps : List Placing) (srcs : List Surface.Spec) :
    Option (Shown (Basis l.fams.sig srcs (ps.map (·.piece)))) := do
  let pieces := ps.map (·.piece)
  let L := l.fams.sig
  let ⟨tables⟩ ← Reread.certify l ps []
  let eqs := eqsOf pieces
  let ⟨told⟩ ← every (P := fun p : Piece => ∀ mod ∈ p.mods, ∀ x ∈ fnNames p.mods, ∀ q ∈ p.world.fns, ∀ f, q.2.state = .done f → named (viewOf p.mods p.world mod [] false) x q.1 = true →
      ∀ m' g b, Meaning.body srcs mod.name x = some (m',g) → g.body = some b →
        Direct.Valid L (marksOf pieces) srcs m' (g.params.map Param.name) b (p.map.glob f.key) (p.map.act f.ty) ∨
        Rule L (marksOf pieces) b g.params (p.map.act f.ty) ∨
        Told L pieces p f m' g b) pieces fun p mp => every _ fun mod _ =>
    every _ fun x _ => every _ fun (key,e) mem => if n : named (viewOf p.mods p.world mod [] false) x key = true then match st : e.state with
      | .pending | .busy => some ⟨fun _ h => by cases h⟩
      | .done f => match Meaning.body srcs mod.name x with
        | none => some ⟨fun _ _ _ _ _ _ h => by cases h⟩
        | some (m',g) => match r : g.body with
          | none => some ⟨fun _ _ _ _ _ _ h k => by cases h; rw [r] at k; cases k⟩
          | some b => do
            match rule? L pieces g.params (p.map.act f.ty) b with
            | some ⟨rule⟩ =>
              some ⟨fun _ a _ _ _ _ k l => by cases a; cases k; rw [r] at l; cases l; exact .inr (.inl rule)⟩
            | none => do
              match told? (fun q => q.world.hints) L pieces eqs eqsMark p mp key e mem f st m' g b with
              | some ⟨t⟩ =>
                some ⟨fun _ h _ _ _ _ k l => by cases h; cases k; rw [r] at l; cases l; exact .inr (.inr t)⟩
              | none => do
                let ⟨direct⟩ ← Direct.fields? L pieces srcs m' (g.params.map Param.name) b (p.map.glob f.key) (p.map.act f.ty) <|>
                  Direct.identityBody? L pieces srcs m' (g.params.map Param.name) b (p.map.glob f.key) (p.map.act f.ty)
                some ⟨fun _ h _ _ _ _ k l => by cases h; cases k; rw [r] at l; cases l; exact .inl direct⟩
      else some ⟨fun _ _ h => (n h).elim⟩
  some ⟨tables,
    (fun p mp m v x f m' g b ⟨mod,h,n,tps,law,owner,e⟩ nm hb db => by
      subst e; subst n
      have nm' : Names (viewOf p.mods p.world mod [] false) _ _ := nm
      obtain ⟨_,_,key,e,o,mem,st,k⟩ := nm'
      obtain ⟨n,h',i,r⟩ := ownerMem o
      refine told p mp mod h _ (fnNamed h' i r) (key,e) mem _ st ?_ _ _ _ hb db
      unfold named
      rw [o]
      dsimp only
      split at k <;> rename_i z
      · rw [ite_eq_left z]; exact beq_iff_eq.mpr k
      · rw [ite_eq_right z]; exact k)⟩

/-- Supply the definitions actually checked in the kernel, including laws.
The kernel is unchanged. ground? checks the body/entry correspondence. -/
def complete (p : Placing) : Placing :=
  let w := p.world
  let defs := w.env.globals.foldr (fun g defs => match g.source with
    | .definition t => if (defs.lookup g.name).isSome then defs else (g.name,Yuta.Term.expand defs t)::defs
    | _ => defs) w.defs
  {p with world := {w with defs}}

def parts (w : World) (full : List Surface.Spec) := (wholeOf full w).map complete
def pieces (w : World) (full : List Surface.Spec) := (parts w full).map (·.piece)

/-- Only the acceptance boundary supplies the world and the source. No
altered law, re-built world or external certificate is accepted as input. -/
def original? {prepare input} (c : CheckedWorld prepare input) :
    Option (Shown (∃ full, c.world.written input = .ok full ∧
      Basis c.world.env.kernel.fams.sig full (pieces c.world full))) :=
  match c.world.written input with
  | .error _ => none
  | .ok full => do
    let ⟨proof⟩ ← basis? c.world.env.kernel (parts c.world full) full
    some ⟨full,rfl,proof⟩

/-- Arbitrary arity and depth. For every successful source application,
the same type works for every index and the machine realizes the result.
The caller has to connect the actual kernel call and its result type. -/
theorem Basis.calls {d : Kernel} {θ c m v x f ws us t ty}
    (P : Basis d.fams.sig all ps) (vw : Joined ps θ c m v) (nm : Names v x f)
    (args : Suits d.fams.sig (marksOf ps) all ws us (θ.act f.ty))
    (entry : Ev (placed d t) (us.foldl .app (θ.act (.global f.key))))
    (whole : Yuta.Admission.Whole d.module.items) (ok : d.accepts t ty = true) :
    ∃ B, Executes d t (result ok).val ∧ ∀ p o, source all m x p ws o →
      (∀ K, At d.fams.sig (marksOf ps) all K o (result ok).val B) ∧
      (Ev (placed d ty) B →
        Machine.Runs (fun n => d.loadAt n t)
          (Realizes d (marksOf ps) all (placed d ty) o (placed d t))) := by
  obtain ⟨B,go⟩ := uniform args
  have exec := executes whole ok
  refine ⟨B,exec,?_⟩
  rintro p o ⟨h,n,l,ev,ap⟩
  have first := P.right (p := p) (ts := []) (w := h) vw nm ⟨n,ev⟩
  have rel := fun K => (go first ap K).conv entry (.refl _)
  have step : Ev (result ok).val (placed d t) :=
    Yuta.Admission.Moves.Even.of (Yuta.Admission.Many.eraseJoin exec.normal.1.join.symm)
  exact ⟨fun K => (rel K).conv step (.refl _),
    fun same => realize_load whole ok fun K => (rel K).conv (.refl _) same⟩
end Yuta.Computation.Original
