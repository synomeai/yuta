import Yuta.Surface.Beta

/-! Forget registrations during a split. The observable part of the state
for shapes consists of the families, the next field and the equations.
The branch relation below is independent of the examined program and of
the interpretation used to select a branch. -/
namespace Surface.Reread.Derivation
open UK2 UK3
open _root_.Param (Sig Declared)
open OneContext.Moves (El)

abbrev Facts := List (Expr × Expr)

/-- Evidence for a successful leaf, independent of the execution state. -/
def Leaf (δ : UK3.Names.Bodies) (defs : List (String × Expr)) (next : Nat)
    (output : Facts → Expr → Prop) (a t : Expr) (fs : Facts) :=
  ∃ r i, output fs r ∧ next ≤ i ∧ Comparison δ defs fs i a t r

structure ContextOfSplit where
  families : Fams
  parts : Nat
  facts : Facts

def atSplit (c : Case) : ContextOfSplit := ⟨c.env.families,c.parts,c.facts⟩

variable {α β : Type} {v : View} {c d : Case} {t a : Expr}

/-- Transport successes and stops in either direction. -/
private def Uniform (x : R α) : Prop :=
  ∀ v c d, atSplit c = atSplit d →
    (∀ r e, x v c = .ok (r,e) → ∃ f, x v d = .ok (r,f) ∧ atSplit e = atSplit f) ∧
    ∀ z, x v c = .error z → x v d = .error z

private theorem Uniform.pure (a : α) : Uniform (pure a) := by
  intro v c d e
  exact ⟨fun _ _ q => by cases q; exact ⟨_,rfl,e⟩, fun _ q => by cases q⟩

private theorem Uniform.stop {z} : Uniform (α := α) (throw z) := by
  intro v c d e
  exact ⟨fun _ _ q => (by cases q),fun _ q => q⟩

private theorem Uniform.bind {x : R α} {k : α → R β} (h : Uniform x)
    (next : ∀ i, Uniform (k i)) : Uniform (x >>= k) := by
  intro v c d eq
  constructor
  · intro r e q
    obtain ⟨i,mid,left,right⟩ := runBind.mp q
    obtain ⟨f,step,same⟩ := (h v c d eq).1 _ _ left
    obtain ⟨g,last,obs⟩ := (next i v mid f same).1 _ _ right
    exact ⟨g,runBind.mpr ⟨i,f,step,last⟩,obs⟩
  · intro z q
    change Except.bind (x v d) (fun p => k p.1 v p.2) = _
    rcases runError q with err | ⟨i,mid,left,right⟩
    · rw [(h v c d eq).2 _ err]; rfl
    obtain ⟨f,step,same⟩ := (h v c d eq).1 _ _ left
    rw [step]
    exact (next i v mid f same).2 _ right

private theorem Uniform.settle (t) : Uniform (settle t) := by
  intro v c d eq
  have facts : c.facts = d.facts := congrArg ContextOfSplit.facts eq
  have showRun (e : Case) : Reread.settle t v e = ofE (settleIn v.w.defs e.facts t) v e := rfl
  rw [showRun,showRun,facts]
  cases settleIn v.w.defs d.facts t with
  | ok x => exact Uniform.pure x v c d eq
  | error msg => exact Uniform.stop (z := .wrong msg) v c d eq

private theorem Uniform.learn (a b) : Uniform (learn a b) := by
  intro v c d eq
  simp only [atSplit,ContextOfSplit.mk.injEq] at eq
  refine ⟨fun r e q => ?_,fun _ q => by cases q⟩
  cases q
  exact ⟨_,rfl,by simp [atSplit,eq.1,eq.2.1,eq.2.2]⟩

private theorem Uniform.part (a) : Uniform (part a) := by
  intro v c d eq
  simp only [atSplit,ContextOfSplit.mk.injEq] at eq
  refine ⟨fun r e q => ?_,fun _ q => by cases q⟩
  cases q
  rw [eq.2.1]
  exact ⟨_,rfl,by simp [atSplit,eq.1,eq.2.2]⟩

private theorem Uniform.allM {f : α → R Bool} (h : ∀ x, Uniform (f x)) :
    ∀ xs : List α, Uniform (xs.allM f)
  | [] => .pure _
  | x::xs => by
    rw [List.allM]
    exact (h x).bind fun b => by cases b; exact .pure _; exact Uniform.allM h xs

private theorem Uniform.agree : ∀ n a b, Uniform (agree n a b)
  | 0,_,_ => .stop
  | n+1,a,b => by
    unfold Reread.agree
    refine (Uniform.settle _).bind fun a => (Uniform.settle _).bind fun b => ?_
    split
    · exact .pure _
    · split
      · split
        · exact .pure _
        · exact .allM (fun x => Uniform.agree n _ _) _
      · exact Uniform.bind (.learn _ _) fun _ => .pure _
      · exact Uniform.bind (.learn _ _) fun _ => .pure _

private theorem Uniform.partsOf (k) : ∀ fs seen, Uniform (partsOf k fs seen)
  | [],_ => .pure _
  | _::fs,_ => (Uniform.part _).bind fun _ => Uniform.partsOf k fs _

private theorem Uniform.shapeOf (t k ix row j) : Uniform (shapeOf t k ix row j) :=
  (Uniform.partsOf _ _ _).bind fun _ =>
    (Uniform.allM (fun _ => .agree _ _ _) _).bind fun b => by
      split
      · exact .learn _ _
      · exact .stop

private theorem uniformShapes {r} (q : shapes t a v c = .ok r) :
    ∀ x ∈ r.1, Uniform x :=
  shapesSatisfy (P := Uniform)
    (fun _ _ _ _ => (Uniform.part _).bind fun _ => (Uniform.part _).bind fun _ => .learn _ _)
    (fun _ _ _ _ => .shapeOf _ _ _ _ _) q

theorem shapesAtSplit {ss e} (eq : atSplit c = atSplit d) (q : shapes t a v c = .ok (ss,e)) :
    shapes t a v d = .ok (ss,d) := by
  have fam : c.env.families = d.env.families := congrArg ContextOfSplit.families eq
  unfold shapes at q ⊢
  split at q
  · cases q; rfl
  · rename_i k ix
    have same : family c.env k = family d.env k := by unfold family; rw [fam]
    obtain ⟨_,_,p,q₁⟩ := runBind.mp q; cases p
    obtain ⟨f,_,p,q₂⟩ := runBind.mp q₁
    obtain ⟨found,rfl⟩ := runOfE p
    obtain ⟨_,_,p,q₃⟩ := runBind.mp q₂; cases p
    refine runBind.mpr ⟨_,_,rfl,runBind.mpr ⟨f,d,?_,runBind.mpr ⟨_,_,rfl,?_⟩⟩⟩
    · change ofE (family d.env k) v d = _
      rw [← same,found]; rfl
    · cases hi : v.w.instOf k ix with
      | none => rw [show (World.instOf v.w k ix) = none from hi] at q₃; cases q₃
      | some i =>
        rw [show (World.instOf v.w k ix) = some i from hi] at q₃
        dsimp only at q₃ ⊢
        split at q₃
        · cases q₃
        · rename_i op
          rw [ite_eq_right op]
          cases q₃; rfl
  · cases q

/-- A complete family of extensions of the equations. There is no
registration in the index of a child. Any representative computes
the same possible extensions. -/
def Plan (v : View) (b : ContextOfSplit) (t a : Expr) (next : ContextOfSplit → Prop) :=
  ∀ c, atSplit c = b → ∃ ss, shapes t a v c = .ok (ss,c) ∧
    (∀ y ∈ ss, y v c = .error .impossible ∨ ∃ e, y v c = .ok ((),e)) ∧
    ∀ y ∈ ss, ∀ e, y v c = .ok ((),e) → next (atSplit e)

def Children (v : View) (c : Case) (ss : List (R Unit)) (b : ContextOfSplit) :=
  ∃ y ∈ ss, ∃ e, y v c = .ok ((),e) ∧ atSplit e = b

theorem planOfShapes {ss} (q : shapes t a v c = .ok (ss,d))
    (ok : ∀ y ∈ ss, y v c = .error .impossible ∨ ∃ e, y v c = .ok ((),e)) :
    Plan v (atSplit c) t a (Children v c ss) := by
  intro e eq
  refine ⟨ss,shapesAtSplit eq.symm q,?_,?_⟩
  · intro y i
    have h := uniformShapes q y i v c e eq.symm
    rcases ok y i with bad | ⟨u,run⟩
    · exact .inl (h.2 _ bad)
    obtain ⟨f,j,_⟩ := h.1 _ _ run
    exact .inr ⟨_,j⟩
  · intro y i f run
    obtain ⟨g,j,same⟩ := (uniformShapes q y i v e c eq).1 _ _ run
    exact ⟨y,i,g,j,same.symm⟩

abbrev Subjects := ContextOfSplit → Expr → Expr → Prop
abbrev Conclusions := ContextOfSplit → Prop

inductive Paths (v : View) (subject : Subjects) (leaf : Conclusions) :
    ContextOfSplit → Prop where
  | done {b : ContextOfSplit} : leaf b → Paths v subject leaf b
  | split {b : ContextOfSplit} {t a : Expr} {next : Conclusions} : subject b t a → Plan v b t a next →
      (∀ child, next child → Paths v subject leaf child) → Paths v subject leaf b

/-- Operational origin, used only on the extraction side. -/
inductive Visit (x : R Unit) (v : View) (start : Case) : Case → Prop where
  | root : Visit x v start start
  | child {c d e : Case} {t a : Expr} {ws : List Waiting} {ss : List (R Unit)} {y : R Unit} : Visit x v start c → x v c = .error (.open_ t a ws) →
      shapes t a v (c.keep ws) = .ok (ss,d) → y ∈ ss → y v (c.keep ws) = .ok ((),e) →
      Visit x v start {e with next := c.next}

section
variable {u : Expr}
def tagShape (u : Expr) (k : String) (i : Nat) := shapeOf u k [] ⟨[],[]⟩ i

attribute [local irreducible] deep

/-- The source check at a leaf may itself have allocated more entries. -/
theorem leafOfCheck {p name e r}
    (tree : Covered (sameBody p name e a t) v c)
    (checkOk : check deep e a v c = .ok (r,d)) (unused : Unused d r) :
    Comparison v.bodies v.w.defs d.facts d.next a t r := by
  cases tree with
  | holds ok =>
    unfold sameBody at ok
    obtain ⟨_,_,read,tail⟩ := runBind.mp ok
    cases read.symm.trans checkOk
    obtain ⟨_,_,cmp,last⟩ := runBind.mp tail
    split at last
    · rename_i yes; subst yes; exact unused.comparison cmp
    · exact (((Quiet.bind (B := fun _ _ _ => False) .read fun _ => (Quiet.settle _).bind fun _ =>
        Quiet.bind .read fun _ => (Quiet.settle _).bind fun _ => .wrong) _ _).1 _ _ last).2.elim
  | opened bad | never bad =>
    unfold sameBody at bad
    rcases runError bad with q | ⟨_,_,read,tail⟩
    · rw [checkOk] at q; cases q
    cases read.symm.trans checkOk
    rcases runError tail with q | ⟨_,_,_,last⟩
    · obtain ⟨_,eq⟩ := unused.looksAt q; cases eq
    split at last
    · cases last
    · obtain ⟨_,eq⟩ := ((Quiet.bind (B := fun _ _ _ => False) .read fun _ => (Quiet.settle _).bind fun _ =>
        Quiet.bind .read fun _ => (Quiet.settle _).bind fun _ => .wrong) _ _).2 _ last
      cases eq

#print axioms leafOfCheck
end

variable {x : R Unit} {start : Case} {subject : Subjects} {leaf : Conclusions}

theorem pathsOfCovered (tree : Covered x v c) (visited : Visit x v start c)
    (ok : ∀ e, Visit x v start e → ∀ r, x v e = .ok r → leaf (atSplit e))
    (no : ∀ e, Visit x v start e → ∀ ws, x v e = .error (.never ws) → leaf (atSplit e))
    (ask : ∀ e, Visit x v start e → ∀ t a ws, x v e = .error (.open_ t a ws) →
      subject (atSplit e) t a) : Paths v subject leaf (atSplit c) := by
  induction tree with
  | holds q => exact .done (ok _ visited _ q)
  | never q => exact .done (no _ visited _ q)
  | opened q plan fine _ ih =>
    have splitPlan := planOfShapes plan fine
    refine .split (ask _ visited _ _ _ q) splitPlan ?_
    rintro _ ⟨y,i,e,h,rfl⟩
    exact ih y i e h (.child visited q plan i h)

/-- Project the complete execution. Both successful and contradictory
leaves are retained until the reading rules justify them. -/
theorem pathsOfRun {n r} (ok : everywhere n x v c = .ok r) :
    Paths v (fun b t a => ∃ e ws, Visit x v c e ∧ atSplit e = b ∧
      x v e = .error (.open_ t a ws))
      (fun b => ∃ e, Visit x v c e ∧ atSplit e = b ∧
        ((∃ r, x v e = .ok r) ∨ ∃ ws, x v e = .error (.never ws))) (atSplit c) :=
  pathsOfCovered (everywhereCovers ok) .root
    (fun e i r q => ⟨e,i,rfl,.inl ⟨r,q⟩⟩)
    (fun e i ws q => ⟨e,i,rfl,.inr ⟨ws,q⟩⟩)
    (fun e i _ _ ws q => ⟨e,ws,i,rfl,q⟩)

variable {s : Sig} {L : String → Prop} {θ : SigMap}

/-- Choose an actual branch on the original environment. No interpretation
of a registration is needed to make the choice. -/
theorem Paths.select (D : Declared s) (full : s.holes = [])
    (tree : Paths v subject leaf (atSplit c)) (m : Made L v c) (g : Good L θ s v c)
    (read : ∀ {d L' η x A}, subject (atSplit d) x A → Made L' v d → Good L' η s v d →
      In L' 0 x ∧ In L' 0 A ∧ El s.fams (η.act x) (η.act A)) :
    ∃ d L' η, leaf (atSplit d) ∧ (∀ k, L k → L' k) ∧ Ext L θ η ∧
      Made L' v d ∧ Good L' η s v d ∧ d.waiting = c.waiting ∧ d.next = c.next ∧
      d.env.families = c.env.families := by
  generalize eq : atSplit c = b at tree
  induction tree generalizing c L θ with
  | done end_ => exact ⟨c,L,θ,eq.symm ▸ end_,fun _ h => h,.refl _ _,m,g,rfl,rfl,rfl⟩
  | split j p _ ih =>
    subst_vars
    obtain ⟨kt,ka,typed⟩ := read j m g
    obtain ⟨ss,plan,fine,sub⟩ := p c rfl
    obtain ⟨y,i,e,L₁,θ₁,run,w,z,m₁,g₁,same⟩ :=
      shapesCover D full m g kt ka typed plan fine
    obtain ⟨d,L₂,θ₂,h,w',z',md,gd,wait,index,fam⟩ := ih _ (sub _ i _ run) m₁ g₁ rfl
    have steady := shapesSteady plan y i v c _ _ run
    exact ⟨d,L₂,θ₂,h,fun k i => w' k (w k i),z.trans z' w,md,gd,
      wait.trans steady.1,index.trans same,fam.trans steady.2⟩

#print axioms shapesAtSplit
#print axioms planOfShapes
#print axioms pathsOfRun
#print axioms Paths.select

def ReadSubject (v : View) : Subjects := fun b x A =>
  In Plain 0 A ∧ ∃ src, Reading ⟨v.w.defs,b.facts⟩ v.vars src x A

def ResultAt (v : View) (i : Nat) (a t : Expr) (out : Facts → Expr → Prop) :
    Conclusions := fun b => Leaf v.bodies v.w.defs i out a t b.facts

theorem Paths.meets {out : Facts → Expr → Prop} (D : Declared s) (full : s.holes = [])
    (tree : Paths v (ReadSubject v) (ResultAt v c.next a t out) (atSplit c))
    (m : Made L v c) (g : Good L θ s v c) (kt : In L 0 t) (ka : In L 0 a)
    (ty : OneContext.Moves.Ty s.fams (θ.act a))
    (scope : ∀ {d L' r}, Made L' v d → out d.facts r → In L' 0 r) :
    ∃ d L' η r, out d.facts r ∧ Ext L θ η ∧ Made L' v d ∧ Good L' η s v d ∧
      d.waiting = c.waiting ∧ Meets s (θ.act a) (θ.act t) (η.act r) := by
  have read : ∀ {d L' η x A}, ReadSubject v (atSplit d) x A → Made L' v d →
      Good L' η s v d → In L' 0 x ∧ In L' 0 A ∧ El s.fams (η.act x) (η.act A) := by
    rintro d L' η x A ⟨sc,e,j⟩ md gd
    exact ⟨j.scoped (fun _ _ _ i => (md.vars _ (lookupMem i)).1),sc.mono md.plain,
      (j.member (valid gd) (members md gd)).el⟩
  obtain ⟨d,L',η,⟨r,i,o,le,cmp⟩,sub,ext,md,gd,st,same,_⟩ := tree.select D full m g read
  have later : Later d {d with next := i} :=
    ⟨⟨[],rfl⟩,fun _ h => h,same ▸ le,rfl,rfl,rfl,fun _ h => .inl h,fun h => ⟨h.live,h.entries,h.table⟩⟩
  refine ⟨d,L',η,r,o,ext,md,gd,st,?_⟩
  rw [←ext.act ka,←ext.act kt]
  exact cmp.sound (c := {d with next := i}) rfl rfl (md.back later rfl) (gd.back md later rfl)
    (kt.mono sub) (scope md o) (ka.mono sub) (by rw [ext.act ka]; exact ty)

/-- A derivation for a complete body, including case splits and the final
comparison. No denotation of the registered names occurs in this type. -/
def BodyTree (v : View) (e : Syn) (a t : Expr) (i : Nat) :=
  Paths v (ReadSubject v)
    (ResultAt v i a t (fun fs r => Body ⟨v.w.defs,fs⟩ v.vars e r a))

theorem BodyTree.sound {M : Marks} {all : List Module} {home : String} {e : Syn}
    {K N : Nat} {ρ : List (String × Meaning.Val)} {w : Meaning.Val}
    (D : Declared s) (full : s.holes = []) (tree : BodyTree v e a t c.next (atSplit c))
    (m : Made L v c) (g : Good L θ s v c) (kt : In L 0 t) (ka : In L 0 a)
    (ty : OneContext.Moves.Ty s.fams (θ.act a))
    (env : Reread.Env s M all (K+cost N) θ ρ v.vars) (ev : Meaning.evalAt all N home ρ e = some w) :
    At s M all K w (θ.act t) (θ.act a) := by
  have scope : ∀ {d L' r}, Made L' v d → Body (equations v d) v.vars e r a → In L' 0 r := by
    intro d L' r md j
    have vars : Scoped L' v.vars := fun _ _ _ i => (md.vars _ (lookupMem i)).1
    clear tree ev ty ka
    generalize v.vars = Γ at j vars
    induction j with
    | localTerm h | inspect _ h => exact h.scoped vars
    | conv _ _ ih => exact ih
  obtain ⟨d,L',η,r,j,ext,md,gd,_,cmp⟩ := Paths.meets D full tree m g kt ka ty scope
  have h := j.sound (valid gd) (members md gd) (env.on ext m.vars) ev
  rw [ext.act ka] at h
  exact At.meets cmp h

#print axioms Paths.meets
#print axioms BodyTree.sound

/-- The extraction step for an arbitrary family of shapes, including
those which add fields or reject inconsistent indices. -/
theorem Paths.opened {ws ss} (tree : Covered x v c)
    (ask : x v c = .error (.open_ t a ws))
    (plan : shapes t a v (c.keep ws) = .ok (ss,d))
    (typed : subject (atSplit c) t a)
    (below : ∀ y ∈ ss, ∀ e, y v (c.keep ws) = .ok ((),e) →
      Covered x v {e with next := c.next} → Paths v subject leaf (atSplit e)) :
    Paths v subject leaf (atSplit c) := by
  cases tree with
  | holds h | never h => rw [h] at ask; cases ask
  | opened h q fine branches =>
    cases h.symm.trans ask
    cases q.symm.trans plan
    have p := planOfShapes q fine
    refine .split typed p ?_
    rintro _ ⟨y,i,e,run,rfl⟩
    exact below y i e run (branches y i e run)

#print axioms Paths.opened

attribute [local irreducible] deep

theorem BodyTree.checked {p name src r}
    (h : BodySyntax (v.vars.map Prod.fst) src)
    (tree : Covered (sameBody p name src a t) v c)
    (checkOk : check deep src a v c = .ok (r,d)) (unused : Unused d r) :
    BodyTree v src a t c.next (atSplit c) := by
  have grow := (keep deep).check _ _ _ _ _ _ checkOk
  have cmp := leafOfCheck tree checkOk unused
  rw [grow.facts] at cmp
  exact .done ⟨r,d.next,bodyCheck h checkOk,grow.next,cmp⟩

theorem BodyTree.ofLocal {p name src r}
    (h : Local (v.vars.map Prod.fst) src)
    (ok : everywhere 256 (sameBody p name src a t) v c = .ok r) (empty : c.waiting = []) :
    BodyTree v src a t c.next (atSplit c) := by
  obtain ⟨u,_,_,read,_⟩ := leaf h ok empty
  exact .checked (.localTerm h) (everywhereCovers ok) read (.empty empty)

#print axioms BodyTree.checked
#print axioms BodyTree.ofLocal

end Surface.Reread.Derivation
