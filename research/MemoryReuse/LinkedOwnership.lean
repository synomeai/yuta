import Fundamental

namespace Yuta.Memory.Link
open UK2 UK3 OneContext Model Fundamental

variable {D : Fams} {S S' : Scope} {t A : Expr} {u : Uses} {is : List Item}

/-- Intermediate evidence only. A new, unrelated name need not be used.
    No execution is justified until all holes have been filled. -/
structure Entry (D : Fams) (S : Scope) (t A : Expr) (u : Uses) : Prop where
  typed : Param.Types D.sig S.ctx (S.at_ t) (S.at_ A)
  admit : Admit D S true t u
  upper : Usage.Upper S.frame u

theorem start (ok : TermOK D S t A u) : Entry D S t A u :=
  ⟨ok.typed,ok.admit,Usage.upperBudget (Param.budget_iff.mpr ok.budget)⟩

theorem Entry.transport {r} (j : Entry D S t A u) (tab : Tabled D)
    (e : OneContext.Extends D r S S') :
    Entry D S' (UK3.run r.sub t) (UK3.run r.sub A) (r.pull u) := by
  obtain ⟨T,f,w⟩ := e
  have ok := tab.table.2.ready
  cases f with
  | mk m =>
    refine ⟨?_,(j.admit.move ok ⟨_,j.typed⟩ m).rename w,?_⟩
    · rw [w.at_,w.at_,w.ctx,atMap,atMap]
      exact Param.substitution ok.tidy j.typed m.typed
    · intro i b get
      cases h : r.back i with
      | some k => rw [r.pullAt h]; exact j.upper k b (w.frame h get)
      | none => rw [r.pullNo h]; exact Nat.zero_le _

theorem Entry.finish (tab : Tabled D) (built : Built D is) (full : Whole is)
    (j : Entry D (scope is) t A u) :
    AllResults D.sig ((scope is).at_ t) (Closed D ((scope is).at_ t) ((scope is).at_ A)) := by
  have T := tab.table.2
  obtain ⟨F,f⟩ := built.bounds T
  have emptyFrame : Param.frame D.sig (scope is).ctx = [] := by
    simp [Param.frame,Param.resources,Param.flat,T.closed,wholeCtx full]
  have hi : Usage.Upper (Param.frame D.sig (scope is).ctx) (F u) := by
    rw [emptyFrame]; intro i b h; simp at h
  obtain ⟨w,sp,_⟩ := j.admit.pays T.ready rfl ⟨_,j.typed⟩ f.toPays j.upper hi
  have sh := j.admit.shown T.ready (built.stands T) ⟨_,j.typed⟩
  have jt := j.typed
  rw [wholeCtx full] at jt sh sp
  obtain ⟨tree,paid⟩ := erasePaid (by simp [Param.flat,T.closed]) sp
  have sn := T.ready.strong .nil jt
  let b : Book := ⟨[],Expr.var,Expr.var⟩
  have ck : Checked D ((scope is).at_ t) := ⟨⟨_,jt⟩,sh⟩
  have task : Task D ((scope is).at_ t) := (fullEval tab sn).1
  obtain ⟨c,v,z,_,sound,red,pt,ev⟩ := task
    (σ := Expr.var) (b := b) (r := []) (by simp [idRun]) paid
    (by intro i x h; simp at h)
    ⟨rfl,fun i hit => by rw [paid.scoped i (Nat.zero_le _)] at hit; contradiction⟩
    (by simp [SoundBook,b]) ck
  have rel := value tab sound (Param.multiType T.ready.tidy jt red) (ck.star tab red).shown pt
  have gen : Compiles D.sig ((scope is).at_ t) tree.lower.program := ⟨_,paid.tree.lower,rfl⟩
  let program := tree.lower.program
  have win : Window program [] (tree.lower.code [] []).2 := fun _ _ _ => rfl
  have eval : Eval (shareAt D.sig c.ty) [] [] tree c.objs [] v := ev _ _ (.refl _)
  obtain ⟨hist,ys,corr,_,fix,_,path⟩ := eval.simulate program [] [] win [] [] []
    ⟨rfl,by simp [Records]⟩ ⟨.nil,by simp⟩ (by simp [SlotsOK])
  have eq := List.length_eq_zero_iff.mp fix.size
  subst ys
  rw [List.append_nil] at path
  have fin : Finishes program hist v := path.trace
  have links := fun n => path.atStep corr.records n (by simp [SlotsOK]) (ps := []) empty
  obtain ⟨fuel,h,done,ledger⟩ := fin.terminates
  refine ⟨⟨_,gen⟩,?_⟩
  intro p compiled
  rw [compiled_unique T.ready.tidy compiled gen]
  have plan := fin.scheduled
  refine ⟨⟨Model.safe plan,fun _ _ _ stop => Model.noLeaks plan stop,?_,plan,c.terms,c.ty,
    ⟨tree,c.objs,v,paid.tree,rfl,eval,sound.typed,fun n => (links n).1⟩,?_⟩,
    c,v,z,hist,fuel,h,red,rel,done,ledger,fin,corr,fun n =>
    ⟨(links n).1,(links n).2,fun _ _ hit no =>
      uniqueReference plan n (fun m _ => (links m).2) hit no⟩⟩
  · obtain ⟨k,nf,g⟩ := Compute.ends sn
    obtain ⟨step,settled⟩ := Compute.correct (g k (Nat.le_refl _))
    obtain ⟨_,q,m⟩ := confluence red step
    have link : Yuta.Memory.Linked program c.objs (heapOf (run fuel (init program))) := (links fuel).1
    rw [done] at link
    exact ⟨fuel,h,v,z,nf,done,⟨c.terms,c.ty,⟨c.objs,sound.typed,link⟩,pt.1,
      fun _ e => ledger.target e⟩,red,(m.stable settled).symm ▸ q,k,g⟩
  · intro n
    exact ⟨⟨c.objs,sound.typed,(links n).1⟩,(links n).2,fun _ _ hit =>
      uniqueReference plan n (fun m _ => (links m).2) hit⟩

open Surface (Kernel)

def Ticket (p : Kernel) (t A : Expr) (u : Uses) :=
  Entry p.fams (scope p.module.items) t A u

def Runs (p : Kernel) (t A : Expr) :=
  AllResults p.fams.sig ((scope p.module.items).at_ t)
    (Closed p.fams ((scope p.module.items).at_ t) ((scope p.module.items).at_ A))

variable {d p out : Kernel} {fills : List (Option String)} {rename : String → String}
  {act : Expr → Expr}

theorem checked (ok : p.accepts t A = true) :
    ∃ u, Ticket p (p.entry t) (p.entry A) u := by
  unfold Surface.Kernel.accepts at ok
  have h := (Bool.and_eq_true _ _ |>.mp ok).2
  split at h
  · rename_i checked _
    obtain ⟨_,term⟩ := checked.2.2
    rw [p.module.eq] at term
    exact ⟨_,start term⟩
  · contradiction

/-- Retain the actual union, hole assignment and renaming computed by link. -/
def Route (d p out : Kernel) (fills : List (Option String)) (r : Ren) :=
  ∃ (a : OneContext.Union p.fams d.fams) (l : OneContext.Linked a.fams p.module.items),
    OneContext.union d.log p.log = some a ∧
    linkAll a.log.tabled.table.2
      (d.module.larger a.right d.log.tabled.table.1.known a.log.tabled.table.1.tidy)
      p.module.items (p.module.built.grow a.left p.log.tabled.table.1.known a.log.tabled.table.1.tidy)
      (fills.map fun k => k.bind (d.level.get? ·)) = some l ∧
    r = l.ren ∧ out.module.items = l.out.items ∧ out.fams = a.fams

theorem route (made : d.link p fills rename act = some out) :
    ∃ r, Route d p out fills r := by
  unfold Surface.Kernel.link at made
  obtain ⟨a,ua,made⟩ := Option.bind_eq_some_iff.mp made
  obtain ⟨l,la,made⟩ := Option.bind_eq_some_iff.mp made
  refine ⟨l.ren,a,l,ua,la,rfl,?_⟩
  cases made
  apply List.foldlRecOn (motive := fun k : Kernel =>
    k.module.items = l.out.items ∧ k.fams = a.fams)
  · exact ⟨rfl,rfl⟩
  · rintro k h ⟨key,i⟩ _
    dsimp only
    by_cases b : k.level.contains (rename key) = true
    · rw [ite_eq_left b]; exact h
    · rw [ite_eq_right b]; exact h

theorem Route.carry {r} (path : Route d p out fills r) (j : Ticket p t A u) :
    Ticket out (UK3.run r.sub t) (UK3.run r.sub A) (r.pull u) := by
  obtain ⟨a,l,_,_,rfl,items,fams⟩ := path
  unfold Ticket at *
  rw [items,fams,← l.out.eq]
  have K := p.log.tabled.table.1.known
  have T := a.log.tabled.table.1.tidy
  have grown : Entry a.fams (scope p.module.items) t A u :=
    ⟨typesGrow a.left K T j.typed,j.admit.grow a.left K T,j.upper⟩
  exact grown.transport a.log.tabled l.ext

/-- A single computed renaming works for all independently checked clients.
    Intermediate stages need not be closed. -/
theorem linked (made : d.link p fills rename act = some out)
    (whole : Whole out.module.items) :
    ∃ r, Route d p out fills r ∧ ∀ t A, p.accepts t A = true →
      Runs out (UK3.run r.sub (p.entry t)) (UK3.run r.sub (p.entry A)) := by
  obtain ⟨r,path⟩ := route made
  refine ⟨r,path,?_⟩
  intro t A ok
  obtain ⟨_,j⟩ := checked ok
  exact Entry.finish out.log.tabled out.module.built whole (path.carry j)

#print axioms linked
end Yuta.Memory.Link

namespace Yuta.Memory.Link
open UK2 UK3 OneContext
open Surface (Kernel)

/-- A consuming import cannot be filled from a linear binding, even once. -/
theorem noLinearFill {D : Fams} {is} (T : Table D) (l : OneContext.Linked D is)
    (i : Item) (a : ItemOK D (scope is) i) (hole : i.body = none) (j : Nat)
    (uses : i.mode.consumes = true) (lin : l.out.scope.names[j]? = some linear) :
    l.fill T i a hole j = none := by
  have bad : ¬ (i.mode.consumes = true → Param.Reusable l.out.scope.frame (delta j)) := by
    intro h
    have get : l.out.scope.frame[j]? = some ⟨linear,.univ 0⟩ := by simp [Scope.frame,lin]
    have nonzero : ((delta j) j).get 0 ≠ 0 := by simp [delta]
    have impossible := (h uses j _ get nonzero).1
    contradiction
  unfold OneContext.Linked.fill
  split
  · rfl
  · dsimp only
    split
    · rfl
    · split
      · rfl
      · split
        · rfl
        · exact False.elim (bad (by assumption))
#print axioms noLinearFill
end Yuta.Memory.Link

namespace Yuta.Memory.Link
open UK2 UK3 OneContext
open Surface (Kernel)

/-- Each stage uses the previous output as its client. The destination
    may itself be an independently assembled module with unresolved holes. -/
inductive Chain : Kernel → Kernel → (Expr → Expr) → (Uses → Uses) → Prop where
  | start (p : Kernel) : Chain p p id id
  | more {p mid out d fills rename act f g r} :
      Chain p mid f g → Surface.Kernel.link d mid fills rename act = some out →
      Route d mid out fills r →
      Chain p out (UK3.run r.sub ∘ f) (r.pull ∘ g)

theorem Chain.extend {p mid out d : Kernel} {fills rename act f g}
    (prev : Chain p mid f g) (made : d.link mid fills rename act = some out) :
    ∃ f' g', Chain p out f' g' := by
  obtain ⟨r,path⟩ := route made
  exact ⟨_,_,.more prev made path⟩

theorem Chain.carry {p out : Kernel} {f g t A u}
    (path : Chain p out f g) (j : Ticket p t A u) :
    Ticket out (f t) (f A) (g u) := by
  induction path with
  | start => exact j
  | more _ _ step ih => exact step.carry ih

theorem Chain.finish {p out : Kernel} {f g t A}
    (path : Chain p out f g) (whole : Whole out.module.items) (ok : p.accepts t A = true) :
    Runs out (f (p.entry t)) (f (p.entry A)) := by
  obtain ⟨_,j⟩ := checked ok
  exact Entry.finish out.log.tabled out.module.built whole (path.carry j)
#print axioms Chain.finish
end Yuta.Memory.Link
