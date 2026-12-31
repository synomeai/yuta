import research.Memory.Acceptance

namespace Yuta.Memory.Fundamental
open Yuta.Term Yuta.Metatheory Yuta.Admission Model

variable {D : Fams} {b : Book} {v : Value} {t A : Expr}

theorem simulateCall {s h f args w y} (a : Apply s h f args w y) :
    Invoke s h f args w y := by
  cases a with
  | call get len safe ex allow ev clear => exact simApply get len safe ex allow ev.simulate clear

theorem underSN {D : Fams} {T : Expr} (tab : Tabled D) (sn : SN T) : Under D T := by
  intro u h
  apply fullEval tab
  induction h with
  | single step => exact step.elim sn.red sn.child
  | tail _ step ih => exact ih (step.elim sn.red sn.child)

/-- Worlds track allocated objects, not authority to reuse a physical pointer. -/
def Base (D : Fams) (b : Book) (v : Value) (t A : Expr) :=
  SoundBook D.sig b ∧ _root_.Yuta.Typing.Types D.sig [] t A ∧ Shown D [] t ∧ Points b v t ∧
  (Copyable D.sig (marks []) A →
    Future b (fun ty => ∀ i, v = .ptr i → shareAt D.sig ty i))

/-- Depth counts observations along dependent function results, not machine fuel.
    Even higher-order arguments need only the existing source and stock evidence. -/
def Rel (D : Fams) : Nat → Book → Value → Expr → Expr → Prop
  | 0, b,v,t,T => Base D b v t T
  | n+1,b,v,t,T => Base D b v t T ∧
    ∀ ⦃k m A B⦄, Join T (.pi k m A B) →
    ∀ ⦃d x vs⦄, Ext b d → SoundBook D.sig d →
      _root_.Yuta.Typing.Types D.sig [] x A → Shown D [] x → Gives D.sig [] m x →
      Argument d m x vs →
      ∃ c z w, Ext d c ∧ Star (.app t x) w ∧
        Future c (fun ty => Invoke (shareAt D.sig ty) d.objs v vs c.objs z) ∧
        Rel D n c z w (Yuta.Term.subst [x] B)

theorem value (tab : Tabled D) (sound : SoundBook D.sig b)
    (j : _root_.Yuta.Typing.Types D.sig [] t A) (sh : Shown D [] t) (pt : Points b v t) :
    ∀ n, Rel D n b v t A := by
  intro n
  induction n generalizing b v t A with
  | zero => exact ⟨sound,j,sh,pt,fun cp _ _ eq => pt.copy sound j cp eq⟩
  | succ n ih =>
    refine ⟨⟨sound,j,sh,pt,fun cp _ _ eq => pt.copy sound j cp eq⟩,?_⟩
    intro k m X B view d x vs ext ok arg sx give supply
    have app : _root_.Yuta.Typing.Types D.sig [] (.app t x) (Yuta.Term.subst [x] B) :=
      .app j view (.cons (by rw [Yuta.Metatheory.runEmpty]; exact arg) .nil)
    have ck : Checked D (.app t x) := ⟨⟨_,app⟩,.app j view sh sx give⟩
    have sn := tab.table.2.ready.strong .nil app
    obtain ⟨c,z,w,e,s,r,p,f⟩ :=
      evalApply tab (underSN tab sn).small (pt.ext ext) supply (j.conv view) ok ck
    exact ⟨c,z,w,e,r,fun _ _ eq => simulateCall (f _ _ eq),
      ih s (_root_.Yuta.Typing.multiType tab.table.2.ready.tidy app r) (ck.star tab r).shown p⟩

/-- A single erasure and usage witness works for all closing environments.
    The same result realizes all finite observation depths. -/
def OpenTerm (D : Fams) (g : Ctx) (t A : Expr) :=
  ∃ u tree, _root_.Yuta.Typing.Budget (_root_.Yuta.Typing.frame D.sig g) u ∧
    Paid (_root_.Yuta.Typing.flat D.sig) g t tree u ∧ Mask u tree.reads ∧
    ∀ ⦃σ b r⦄, Moved D σ g [] → SoundBook D.sig b →
      Stock D.sig b g σ r u tree.reads →
      ∃ c v w, Ext b c ∧ Star (Yuta.Metatheory.run σ t) w ∧
        Future c (fun ty => Eval (shareAt D.sig ty) b.objs r tree c.objs (burn tree.reads r) v) ∧
        ∀ n, Rel D n c v w (Yuta.Metatheory.run σ A)

variable {is : List Item} {u : Uses}

theorem fundamental (tab : Tabled D) (built : Built D is)
    (ok : TermOK D (scope is) t A u) :
    OpenTerm D (scope is).ctx ((scope is).at_ t) ((scope is).at_ A) := by
  obtain ⟨j,sh,w,sp,budget⟩ := built.safe tab.table.2 ok .refl
  obtain ⟨tree,paid⟩ := erasePaid (by simp [_root_.Yuta.Typing.flat,tab.table.2.closed]) sp
  refine ⟨w,tree,budget,paid,paid.tracks,?_⟩
  intro σ b r mv sound st
  have jt := _root_.Yuta.Typing.substitution tab.table.2.ready.tidy j mv.typed
  have ck : Checked D (Yuta.Metatheory.run σ ((scope is).at_ t)) :=
    ⟨⟨_,jt⟩,sh.sub tab.table.2.ready ⟨_,j⟩ mv⟩
  have sn := tab.table.2.ready.strong .nil jt
  obtain ⟨c,v,z,e,s,red,pt,ev⟩ := (fullEval tab sn).1 rfl paid mv.typed st sound ck
  exact ⟨c,v,z,e,red,ev,value tab s (_root_.Yuta.Typing.multiType tab.table.2.ready.tidy jt red)
    (ck.star tab red).shown pt⟩

def Closed (D : Fams) (t A : Expr) (p : Program) :=
  Guarantees D.sig t p ∧
  ∃ c v w hist fuel h, Star t w ∧ (∀ n, Rel D n c v w A) ∧
    run fuel (init p) = .done h v ∧ Ledger hist h [v] ∧ Finishes p hist v ∧
    Corresponds (shareAt D.sig c.ty) p c.objs hist ∧
    ∀ n, Linked p c.objs (heapOf (run n (init p))) ∧
      Permitted (shareAt D.sig c.ty) (run n (init p)) ∧
      ∀ i box, cell (heapOf (run n (init p))) i = some box →
        ¬ shareAt D.sig c.ty i → box.refs = none ∧
          incoming (heapOf (run n (init p))) (roots (run n (init p))) i = 1

theorem closed (tab : Tabled D) (built : Built D is) (full : Whole is)
    (ok : TermOK D (scope is) t A u) :
    AllResults D.sig ((scope is).at_ t) (Closed D ((scope is).at_ t) ((scope is).at_ A)) := by
  have op := fundamental tab built ok
  rw [wholeCtx full] at op
  obtain ⟨_,tree,_,paid,_,go⟩ := op
  let b : Book := ⟨[],Expr.var,Expr.var⟩
  have mv : Moved D Expr.var [] [] :=
    ⟨by intro i x h; simp at h, .nil, by simp [Images,marks], by simp⟩
  obtain ⟨c,v,w,_,red,ev,rel⟩ := go (b := b) (r := []) mv (by simp [SoundBook,b])
    ⟨rfl,fun i hit => by rw [paid.scoped i (Nat.zero_le _)] at hit; contradiction⟩
  rw [idRun] at red rel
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
  refine ⟨⟨_,gen⟩,fun p compiled => ⟨(guarantees tab built full ok).2 p compiled,?_⟩⟩
  rw [compiled_unique tab.table.2.ready.tidy compiled gen]
  refine ⟨c,v,w,hist,fuel,h,red,rel,done,ledger,fin,corr,fun n =>
    ⟨(links n).1,(links n).2,?_⟩⟩
  exact fun _ _ hit no => uniqueReference fin.scheduled n (fun m _ => (links m).2) hit no

theorem accepted {d : Surface.Kernel} {ty : Expr} (ok : d.accepts t ty = true)
    (whole : Whole d.module.items) :
    AllResults d.fams.sig ((scope d.module.items).at_ (d.entry t))
      (Closed d.fams ((scope d.module.items).at_ (d.entry t))
        ((scope d.module.items).at_ (d.entry ty))) := by
  obtain ⟨_,term⟩ := d.acceptedTerm ok
  rw [d.module.eq] at term
  exact closed d.log.tabled d.module.built whole term

#print axioms fundamental
#print axioms accepted
end Yuta.Memory.Fundamental

namespace Yuta.Memory.Fundamental
open Yuta.Term Yuta.Metatheory Yuta.Admission Model
variable {D : Fams} {b c : Book} {v : Value} {t T : Expr}

theorem fieldBound {ms fs ts} (q : FieldsAt b ms fs ts) :
    ∀ x ∈ fs, ∀ i, x.val = .ptr i → i < b.objs.length := by
  induction q with
  | nil => simp
  | skip _ _ ih => exact ih
  | keep _ pt _ ih =>
    intro x mem i e
    rcases List.mem_cons.mp mem with rfl | m
    · exact pt.2 i e
    · exact ih _ m _ e

theorem slotBound {s o} (q : Source s b o t) :
    ∀ x ∈ o.slots, ∀ i, x.val = .ptr i → i < b.objs.length := by
  cases q with
  | pair _ f | node _ _ f => exact fieldBound f
  | fn _ _ _ st _ used =>
    intro x mem i e
    simp only [Object.slots,List.mem_filterMap,id_eq,exists_eq_right] at mem
    obtain ⟨j,get⟩ := List.mem_iff_getElem?.mp mem
    obtain ⟨y,_,hy,_,_,_,pt,_⟩ := st.read j (used j x get)
    have eq : y = x := by simpa using hy.symm.trans get
    exact pt.2 _ (eq ▸ e)

theorem extendHistory {s p a} (ok : SoundBook s b) (ext : Ext b c)
    (r : Corresponds (shareAt s b.ty) p b.objs a) :
    Corresponds (shareAt s c.ty) p b.objs a := by
  refine ⟨r.size,?_⟩
  intro i k fs get
  obtain ⟨o,found,shape,fields,g⟩ := r.records _ _ _ get
  refine ⟨o,found,shape,fields,?_⟩
  intro x mem cp j e
  have hi := (List.getElem?_eq_some_iff.mp found).choose
  have hj := slotBound (ok _ _ found).1 x mem j e
  unfold shareAt at cp ⊢
  rw [(ext.2 i hi).2] at cp
  rw [(ext.2 j hj).2]
  exact g x mem cp j e

theorem drainPrivate {share : Nat → Prop} (bs : List (List Op)) (c : Config) (h : Heap) (ps : List Value)
    (l : Ledger c.history h (ps ++ vals c.stack)) :
    ∃ n t, run n (.active (frame bs c h ps)) = .active (frame bs c t) ∧
      Ledger c.history t (vals c.stack) ∧ (Private share h → Private share t) := by
  cases hps : ps with
  | nil => rw [hps] at l; exact ⟨0,h,rfl,l,id⟩
  | cons v xs =>
    rw [hps] at l
    cases v with
    | unit | moved =>
      obtain ⟨n,t,p,q⟩ := drainPrivate (share := share) bs c h xs (l.change (by simp))
      exact ⟨n+1,t,p,q⟩
    | ptr i =>
      obtain ⟨b,e⟩ := l.live (List.mem_cons_self ..)
      obtain ⟨t,last,f,g,_⟩ := l.remove e
      have z : step (.active (frame bs c h (.ptr i::xs))) =
          .active (frame bs c t ((if last then vals b.fields else []) ++ xs)) := by
        cases last <;> simp [frame,step,advance,advanceWith,f,read,getCell e,bind,Except.bind,
          pure,Except.pure,vals] <;> rfl
      have lt := release_less f
      obtain ⟨n,t',p,q⟩ := drainPrivate (share := share) bs c t ((if last then vals b.fields else []) ++ xs)
        (by rw [List.append_assoc]; exact g)
      exact ⟨n+1,t',by rw [run,z,p],q.1,fun priv => q.2 (priv.release f).1⟩
termination_by (mass h,ps.length)
decreasing_by
  all_goals first | exact Prod.Lex.left _ _ lt | apply Prod.Lex.right; simp_all

theorem pathPrivate {share p world h} {a d : Config}
    (corr : Corresponds share p world d.history)
    (path : Path share p.blocks a d) (ok : SlotsOK share a.stack)
    (l : Ledger a.history h (vals a.stack)) :
    ∃ n t, run n (.active (frame p.blocks a h)) = .active (frame p.blocks d t) ∧
      Ledger d.history t (vals d.stack) ∧ (Private share h → Private share t) := by
  induction path generalizing h with
  | nil => exact ⟨0,_,rfl,l,id⟩
  | @cons a mid d r valid rest ih =>
    have children := (corr.records.live (Path.cons r valid rest).grows l).2
    obtain ⟨⟨blocks,code,stack,h',ps⟩,pstep,eq,z,w,k⟩ := r.run l
    dsimp only at eq z w k
    subst blocks code stack
    obtain ⟨m,t',j,q,keep⟩ := drainPrivate (share := share) p.blocks mid h' ps k
    obtain ⟨n,t'',f,v,last⟩ := ih corr valid q
    refine ⟨m+n+1,t'',by rw [run,pstep,run_add]; unfold frame at j; rw [j]; exact f,v,?_⟩
    intro priv
    have next := Private.step (s := .active (frame p.blocks a h)) priv ⟨ok,children⟩
    rw [pstep] at next
    exact last (keep next)

/-- The caller supplies a balanced stack including the callee, arguments and
    unrelated frame. The result replaces exactly the call segment. -/
theorem call {k m A B d x vs p a xs tail h}
    (tab : Tabled D) (fn : Rel D 1 b v t T) (view : Join T (.pi k m A B))
    (ext : Ext b d) (ok : SoundBook D.sig d)
    (arg : _root_.Yuta.Typing.Types D.sig [] x A) (shown : Shown D [] x)
    (give : Gives D.sig [] m x) (supply : Argument d m x vs)
    (corr : Corresponds (shareAt D.sig d.ty) p d.objs a)
    (slots : SlotsOK (shareAt D.sig d.ty) xs)
    (own : Ledger a h (vals (⟨linear,v⟩ :: (temps vs ++ xs)))) :
    ∃ c z w a' h' fuel, Ext d c ∧ Star (.app t x) w ∧
      (∀ n, Rel D n c z w (Yuta.Term.subst [x] B)) ∧
      Corresponds (shareAt D.sig c.ty) p c.objs a' ∧
      run fuel (.active (frame p.blocks ⟨a,⟨linear,v⟩ :: (temps vs ++ xs),.app :: tail⟩ h)) =
        .active (frame p.blocks ⟨a',⟨linear,z⟩ :: xs,tail⟩ h') ∧
      Ledger a' h' (vals (⟨linear,z⟩ :: xs)) ∧ SlotsOK (shareAt D.sig c.ty) xs ∧
      (Private (shareAt D.sig d.ty) h → Private (shareAt D.sig c.ty) h') := by
  obtain ⟨c,z,w,e,red,inv,base⟩ := fn.2 view ext ok arg shown give supply
  have keep : SlotsOK (shareAt D.sig c.ty) xs := by
    intro y mem mode j eq
    have hit : Value.ptr j ∈ vals (⟨linear,v⟩ :: (temps vs ++ xs)) := by
      exact List.mem_map.mpr ⟨y,by simp [mem],eq⟩
    obtain ⟨box,get⟩ := own.live hit
    have lt := (List.getElem?_eq_some_iff.mp (own.matchBox _ _ get).1).choose
    rw [corr.size] at lt
    unfold shareAt
    rw [(e.2 j lt).2]
    exact slots y mem mode j eq
  obtain ⟨a',corr',path⟩ := inv _ _ (.refl _) p a xs tail (extendHistory ok e corr) keep
  obtain ⟨fuel,h',eq,ledger,preserve⟩ := pathPrivate corr' path ((keep.temps vs).temp v) own
  change Base D c z w _ at base
  refine ⟨c,z,w,a',h',fuel,e,red,value tab base.1 base.2.1 base.2.2.1 base.2.2.2.1,
    corr',eq,ledger,keep,?_⟩
  intro priv
  apply preserve
  intro i box get no
  have lt := (List.getElem?_eq_some_iff.mp (own.matchBox _ _ get).1).choose
  rw [corr.size] at lt
  unfold shareAt at no
  rw [(e.2 i lt).2] at no
  exact priv i box get no
#print axioms call
end Yuta.Memory.Fundamental
