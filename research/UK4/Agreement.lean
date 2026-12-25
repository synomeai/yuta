import research.UK4.Driver
import research.UK3.Execution
import research.UK3.Normalization

-- Machine evaluation against the kernel's reduction, for every input.
-- Termination of the machine is proved here without termination of kernel evaluation,
-- which comes from UK3.Normalization and is used only in `settles`.
namespace UK4.Agreement
open UK2 UK25 UK3

/-! ### More fuel never changes an answer -/

theorem mapMore {α β : Type} {f g : α → E β} (ih : ∀ {x y}, f x = .ok y → g x = .ok y)
    {xs ys} (h : List.mapM f xs = .ok ys) : List.mapM g xs = .ok ys := by
  induction xs generalizing ys with
  | nil => exact h
  | cons x xs rec =>
    simp only [List.mapM_cons,bindOK,pureOK] at h ⊢
    obtain ⟨_,a,_,b,rfl⟩ := h
    exact ⟨_,ih a,_,rec b,rfl⟩

theorem pushMore {f g : View → E View} (ih : ∀ {x y}, f x = .ok y → g x = .ok y)
    {rs xs env out} (h : pushFields f rs xs env = .ok out) : pushFields g rs xs env = .ok out := by
  induction rs generalizing xs env with
  | nil => cases xs <;> exact h
  | cons r rs rec =>
    cases r <;> cases xs <;> try contradiction
    case recurse.cons =>
      simp only [pushFields,bindOK] at h ⊢
      obtain ⟨_,a,b⟩ := h
      exact ⟨_,ih a,rec b⟩
    all_goals
      simp only [pushFields] at h ⊢
      exact rec h

theorem runMore {n} :
    (∀ {g c v m}, eval n g c = .ok v → n ≤ m → eval m g c = .ok v) ∧
    (∀ {g k rs bs x v m}, dispatch n g k rs bs x = .ok v → n ≤ m → dispatch m g k rs bs x = .ok v) := by
  induction n with
  | zero =>
    constructor
    · intro g c v m h; rw [eval.eq_def] at h; contradiction
    · intro g k rs bs x v m h; rw [dispatch.eq_def] at h; contradiction
  | succ n ih =>
    constructor
    · rintro g c v (_|m) h le
      · omega
      have go : ∀ {g c v}, eval n g c = .ok v → eval m g c = .ok v := fun h => ih.1 h (by omega)
      cases c with
      | slot i => exact h
      | node k j xs =>
        simp only [eval,bindOK,pureOK] at h ⊢
        obtain ⟨_,a,b⟩ := h
        exact ⟨_,mapMore go a,b⟩
      | bind x b =>
        simp only [eval,bindOK] at h ⊢
        obtain ⟨_,a,b⟩ := h
        exact ⟨_,go a,go b⟩
      | skip b => simp only [eval] at h ⊢; exact go h
      | elim k rs bs x =>
        simp only [eval,bindOK] at h ⊢
        obtain ⟨_,a,b⟩ := h
        exact ⟨_,go a,ih.2 b (by omega)⟩
    · rintro g k rs bs x v (_|m) h le
      · omega
      cases x with
      | pair => contradiction
      | node key j xs =>
        rw [dispatch.eq_def] at h ⊢
        simp only at h ⊢
        split at h
        · rename_i e
          simp only [e,ite_true] at h ⊢
          split at h
          · split at h
            · simp only [bindOK] at h ⊢
              obtain ⟨_,a,b⟩ := h
              exact ⟨_,pushMore (fun q => ih.2 q (by omega)) a,ih.1 b (by omega)⟩
            · contradiction
          · contradiction
        · contradiction

theorem evalUnique {n m g c v w} (h : eval n g c = .ok v) (k : eval m g c = .ok w) : v = w :=
  Except.ok.inj ((runMore.1 h (Nat.le_max_left n m)).symm.trans (runMore.1 k (Nat.le_max_right n m)))

/-! ### A term denotes a view when it reduces to data projecting to it -/

variable {d e : Env}

def Denotes (d : Env) (t : Expr) (v : View) := ∃ u m, Star t u ∧ payload d m u = .ok v

private theorem retainedPar {key : String} {fs : List Field} {xs ys} (p : Pars xs ys) :
    Pars (Observation.args key fs xs) (Observation.args key fs ys) := by
  induction fs generalizing xs ys with
  | nil => exact .nil
  | cons f fs ih =>
    cases p with
    | nil => exact .nil
    | cons a b =>
      change Pars (visible (f.binding key).mode _ ++ Observation.args key fs _)
        (visible (f.binding key).mode _ ++ Observation.args key fs _)
      cases h : (f.binding key).mode.live
      · simpa [visible,h] using ih b
      · simpa [visible,h] using Pars.cons a (ih b)

private theorem fieldsPar {n} (ih : ∀ {t u v}, Par t u → payload d n t = .ok v → payload d n u = .ok v)
    {xs ys vs} (p : Pars xs ys) (h : List.mapM (payload d n) xs = .ok vs) :
    List.mapM (payload d n) ys = .ok vs := by
  induction xs generalizing ys vs with
  | nil => cases p; exact h
  | cons x xs rec =>
    cases p with
    | cons a b =>
      simp only [List.mapM_cons,bindOK,pureOK] at h ⊢
      obtain ⟨_,l,_,r,rfl⟩ := h
      exact ⟨_,ih a l,_,rec b r,rfl⟩

-- Reduction below a constructor cannot change the projected data.
theorem payloadPar {n t u v} (p : Par t u) (h : payload d n t = .ok v) : payload d n u = .ok v := by
  induction n generalizing t u v with
  | zero => contradiction
  | succ n ih =>
    cases t <;> try contradiction
    case pack s x y =>
      cases s <;> try contradiction
      rename_i b c _ _
      cases p with
      | pack s x y =>
        cases s
        simp only [payload,bindOK,pureOK] at h ⊢
        obtain ⟨_,a,rfl⟩ := h
        refine ⟨_,fieldsPar ih ?_ a,rfl⟩
        cases hb : b.live <;> cases hc : c.live <;> simp [visible,hb,hc] <;>
          repeat (first | exact .nil | assumption | constructor)
    case intro key j xs =>
      cases p with
      | intro p =>
        simp only [payload,bindOK] at h ⊢
        obtain ⟨f,found,h⟩ := h
        refine ⟨f,found,?_⟩
        split at h
        · simp only [p.size] at h ⊢
          split at h
          · rename_i len
            simp only [len,ite_true,bindOK,pureOK] at h ⊢
            obtain ⟨_,a,rfl⟩ := h
            exact ⟨_,fieldsPar ih (retainedPar p) a,rfl⟩
          · contradiction
        · contradiction

theorem payloadStar {n t u v} (p : Star t u) (h : payload d n t = .ok v) : payload d n u = .ok v := by
  induction p with
  | refl => exact h
  | cons a _ ih => exact ih (payloadPar a h)

-- Once a term denotes a view, any completed normalization projects to it.
theorem Denotes.project {t u v} (p : Denotes d t v) (h : Star t u) (nf : normal u = true) :
    ∃ k, ∀ m ≥ k, payload d m u = .ok v := by
  obtain ⟨w,k,s,q⟩ := p
  obtain ⟨z,a,b⟩ := confluence s h
  cases b.stable nf
  exact ⟨k,fun m le => Execution.payloadMore (payloadStar a q) le⟩

/-! ### Typing facts about the immediate subterms of a closed term -/

def Parts (d : Env) (g : Ctx) : Expr → Prop
  | .app f x => (∃ a, Judges d g f a) ∧ ∃ a, Judges d g x a
  | .elim key _ _ _ x => ∃ ty ix, Judges d g x ty ∧ Join ty (.fam key ix)
  | _ => True

theorem parts {g t a} (j : Judges d g t a) : Parts d g t := by
  induction j using Judges.rec (motive_2 := fun _ _ _ _ _ => True)
      (motive_3 := fun _ _ _ _ _ => True) with
  | app f _ x _ _ => cases x with | cons x _ => exact ⟨⟨_,f⟩,_,x⟩
  | elim _ _ _ _ x v _ _ _ _ => exact ⟨_,_,x,v.meaning⟩
  | conv _ _ ih => exact ih
  | _ => trivial

theorem instTyped {g seen bs xs} (h : Inst d g seen bs xs) : ∀ x ∈ xs, ∃ a, Judges d g x a := by
  induction xs generalizing seen bs with
  | nil => simp
  | cons x xs ih => cases h with | cons a b => exact List.forall_mem_cons.mpr ⟨⟨_,a⟩,ih b⟩

theorem appsTyped {g f xs a} (h : Judges d g (apps f xs) a) :
    (∃ b, Judges d g f b) ∧ ∀ x ∈ xs, ∃ b, Judges d g x b := by
  induction xs generalizing f a with
  | nil => exact ⟨⟨_,h⟩,by simp⟩
  | cons x xs ih =>
    obtain ⟨⟨_,l⟩,r⟩ := ih (f := .app f x) h
    exact ⟨(parts l).1,List.forall_mem_cons.mpr ⟨(parts l).2,r⟩⟩

theorem famKey {k l xs ys} (h : Join (.fam k xs) (.fam l ys)) : k = l := by
  have keep : ∀ {t u}, Star t u → ∀ k xs, t = .fam k xs → ∃ ys, u = .fam k ys := by
    intro t u p
    induction p with
    | refl => intro k xs e; exact ⟨_,e⟩
    | cons a _ ih => intro k xs e; subst e; cases a; exact ih _ _ rfl
  obtain ⟨_,a,b⟩ := h
  obtain ⟨_,rfl⟩ := keep a _ _ rfl
  obtain ⟨_,e⟩ := keep b _ _ rfl
  cases e; rfl

/-! ### Opening a branch -/

theorem openPeel {bs : List Binder} {b body : Expr} (h : peel bs b = .ok body)
    (s args : List Expr) (len : args.length = bs.length) :
    Star (apps (UK2.subst s b) args) (UK2.subst (args.reverse ++ s) body) := by
  induction bs generalizing b s args with
  | nil => cases List.length_eq_zero_iff.mp len; cases h; exact .refl
  | cons a bs ih =>
    cases args with
    | nil => simp at len
    | cons x xs =>
      cases b <;> try (simp [peel,throw] at h; done)
      case lam k m ty t =>
        cases k <;> try (simp [peel,throw] at h; done)
        simp only [peel] at h
        split at h
        · have tail := ih h (x::s) xs (by simpa using len)
          rw [List.reverse_cons,List.append_assoc]
          refine .cons ?_ tail
          rw [← openOne s x t]
          have head : Par (.app (UK2.subst s (.lam .once m ty t)) x)
              (UK2.subst [x] (UK3.run (up (plug s)) t)) := by
            rw [← runPlug,runLam]; exact .beta (.same _) (.same _)
          exact head.spine (.same xs)
        · contradiction

/-! ### Frames -/

inductive Frames (d : Env) : Frame → List Expr → Prop where
  | nil : Frames d [] []
  | cons : (∀ v, o = some v → Denotes d x v) → Frames d g xs → Frames d (o::g) (x::xs)

theorem Frames.get {g xs} (h : Frames d g xs) {i : Nat} {v} (e : g[i]? = some (some v)) :
    ∃ x, xs[i]? = some x ∧ Denotes d x v := by
  induction h generalizing i with
  | nil => simp at e
  | cons a _ ih =>
    cases i with
    | zero => exact ⟨_,rfl,a _ (by simpa using e)⟩
    | succ i => exact ih (by simpa using e)

theorem growLength {key m s fs bits out} (h : grow key m s fs bits = .ok out) :
    bits.length = fs.length ∧ out.ctx.length = s.ctx.length + Termination.width bits := by
  induction fs generalizing s bits with
  | nil =>
    cases bits with
    | nil => cases h; exact ⟨rfl,rfl⟩
    | cons => simp [grow,throw] at h
  | cons f fs ih =>
    cases bits with
    | nil => simp [grow,throw] at h
    | cons b bits =>
      cases b with
      | false =>
        rw [grow] at h
        obtain ⟨a,b⟩ := ih h
        exact ⟨by simp [a],by simp [b,Branch.push,Termination.width]; omega⟩
      | true =>
        cases f with
        | stored => simp [grow,throw] at h
        | child =>
          rw [grow] at h
          obtain ⟨a,b⟩ := ih h
          exact ⟨by simp [a],by simp [b,Branch.push,Binder.descend,Termination.width]; omega⟩

theorem scopeLength {key m row bits s} (h : branchScope key row bits m = .ok s) :
    bits.length = row.fields.length ∧ s.ctx.length = Termination.width bits := by
  unfold branchScope buildScope at h
  rw [bindOK] at h
  obtain ⟨_,a,b⟩ := h
  simp only at b
  split at b
  · cases b; simpa using growLength a
  · contradiction

theorem inputsLength (key p m bs) {xs bits} (len : bits.length = xs.length) :
    (inputs key p m bs xs bits).length = Termination.width bits := by
  induction xs generalizing bits with
  | nil => cases bits <;> simp_all [inputs,Termination.width]
  | cons x xs ih =>
    cases bits with
    | nil => simp at len
    | cons b bits =>
      have h := ih (bits := bits) (by simpa using len)
      unfold inputs at *
      cases b <;> simp [Termination.width,h]

-- What a recursive call must provide on each live child.
def Calls (d : Env) (key : String) (p : Routes) (m : Expr) (bs : List Expr)
    (go : Nat → View → E View) (x : Expr) (v : View) :=
  ∃ w N, (∀ n ≥ N, go n v = .ok w) ∧ Denotes d (.elim key p m bs x) w

theorem pushFrames {key p m bs} {go : Nat → View → E View} {k : Nat}
    (calls : ∀ x v, payload d k x = .ok v → (∃ a, Judges e [] (.elim key p m bs x) a) →
      Calls d key p m bs go x v)
    {fs : List Field} {bits xs vs} (l : bits.length = fs.length) (r : fs.length = xs.length)
    (data : (Observation.args key fs xs).mapM (payload d k) = .ok vs)
    (typed : ∀ x ∈ inputs key p m bs xs bits, ∃ a, Judges e [] x a)
    {g s} (fr : Frames d g s) :
    ∃ h N, (∀ n ≥ N, pushFields (go n) (routeList key fs bits) vs g = .ok h) ∧
      Frames d h ((inputs key p m bs xs bits).reverse ++ s) := by
  induction fs generalizing bits xs vs g s with
  | nil =>
    cases List.length_eq_zero_iff.mp l
    cases List.length_eq_zero_iff.mp r.symm
    cases data
    exact ⟨g,0,fun _ _ => rfl,by simpa [inputs] using fr⟩
  | cons f fs ih =>
    cases bits with
    | nil => simp at l
    | cons b bits =>
    cases xs with
    | nil => simp at r
    | cons x xs =>
      have l' : bits.length = fs.length := by simpa using l
      have r' : fs.length = xs.length := by simpa using r
      change (visible (f.binding key).mode x ++ Observation.args key fs xs).mapM (payload d k) = _ at data
      have shape : inputs key p m bs (x::xs) (b::bits) =
          (if b then [x,.elim key p m bs x] else [x]) ++ inputs key p m bs xs bits := by
        simp [inputs]
      rw [shape] at typed ⊢
      have rest := fun y hy => typed y (List.mem_append_right _ hy)
      cases live : (f.binding key).mode.live with
      | false =>
        simp only [visible,live,Bool.false_eq_true,ite_false,List.nil_append] at data
        have none : ∀ y v, (Option.none : Option View) = some v → Denotes d y v :=
          fun _ _ h => nomatch h
        cases b with
        | false =>
          obtain ⟨h,N,a,c⟩ := ih l' r' data rest (.cons (none x) fr)
          refine ⟨h,N,fun n le => ?_,by simpa using c⟩
          simpa [routeList,route,live,pushFields] using a n le
        | true =>
          obtain ⟨h,N,a,c⟩ := ih l' r' data rest (.cons (none (.elim key p m bs x)) (.cons (none x) fr))
          refine ⟨h,N,fun n le => ?_,by simpa using c⟩
          simpa [routeList,route,live,pushFields] using a n le
      | true =>
        simp only [visible,live,ite_true,List.singleton_append,List.mapM_cons,bindOK,pureOK] at data
        obtain ⟨v,hv,vs,data,rfl⟩ := data
        have dx : Denotes d x v := ⟨x,k,.refl,hv⟩
        cases b with
        | false =>
          obtain ⟨h,N,a,c⟩ := ih l' r' data rest (.cons (o := some v) (fun _ e => by cases e; exact dx) fr)
          refine ⟨h,N,fun n le => ?_,by simpa using c⟩
          simpa [routeList,route,live,pushFields] using a n le
        | true =>
          obtain ⟨w,M,q,dw⟩ := calls x v hv (typed _ (by simp))
          obtain ⟨h,N,a,c⟩ := ih l' r' data rest
            (.cons (o := some w) (x := .elim key p m bs x) (fun _ e => by cases e; exact dw)
              (.cons (o := none) (x := x) (fun _ e => nomatch e) fr))
          refine ⟨h,max M N,fun n le => ?_,by simpa using c⟩
          have z := a n (by omega)
          simp only [routeList,List.zip_cons_cons,List.map_cons] at z ⊢
          rw [show route key f true = .recurse by simp [route,live],pushFields,q n (by omega)]
          exact z

/-! ### Every compiled, typed term runs to the data it reduces to -/

def Good (d e : Env) (n : Nat) := ∀ {mask t c}, gen d n mask t = .ok c →
  ∀ {g s a}, UK4.live g = mask → Frames d g s → Judges e [] (UK2.subst s t) a →
    ∃ v N, (∀ m ≥ N, eval m g c = .ok v) ∧ Denotes d (UK2.subst s t) v

private theorem goodFields {n mask key} (ih : Good d e n) {fs : List Field} {xs cs}
    (len : fs.length = xs.length)
    (ok : (Observation.args key fs xs).mapM (gen d n mask) = .ok cs)
    {g s} (lv : UK4.live g = mask) (fr : Frames d g s)
    (typed : ∀ x ∈ xs.map (UK2.subst s), ∃ a, Judges e [] x a) :
    ∃ vs us N M, (∀ m ≥ N, cs.mapM (eval m g) = .ok vs) ∧
      UK3.Chain (xs.map (UK2.subst s)) us ∧ fs.length = us.length ∧
      ∀ m ≥ M, (Observation.args key fs us).mapM (payload d m) = .ok vs := by
  induction fs generalizing xs cs with
  | nil =>
    cases List.length_eq_zero_iff.mp len.symm
    cases ok
    exact ⟨[],[],0,0,fun _ _ => rfl,fun _ _ => .refl,rfl,fun _ _ => rfl⟩
  | cons f fs rec =>
    cases xs with
    | nil => simp at len
    | cons x xs =>
      have len' : fs.length = xs.length := by simpa using len
      change (visible (f.binding key).mode x ++ Observation.args key fs xs).mapM (gen d n mask) = _ at ok
      rw [List.map_cons,List.forall_mem_cons] at typed
      cases h : (f.binding key).mode.live with
      | false =>
        simp only [visible,h,Bool.false_eq_true,ite_false,List.nil_append] at ok
        obtain ⟨vs,us,N,M,a,b,c,q⟩ := rec len' ok typed.2
        refine ⟨vs,UK2.subst s x::us,N,M,a,?_,by simp [c],?_⟩
        · intro F k; exact b (fun ws => F (_::ws)) (fun l => k (.cons (.same _) l))
        · intro m le
          change (visible (f.binding key).mode _ ++ Observation.args key fs us).mapM _ = _
          simpa [visible,h] using q m le
      | true =>
        simp only [visible,h,ite_true,List.singleton_append,List.mapM_cons,bindOK,pureOK] at ok
        obtain ⟨y,hy,ys,ok,rfl⟩ := ok
        obtain ⟨vs,us,N,M,a,b,c,q⟩ := rec len' ok typed.2
        obtain ⟨_,ty⟩ := typed.1
        obtain ⟨v,N',ev,u,M',st,pl⟩ := ih hy lv fr ty
        refine ⟨v::vs,u::us,max N N',max M M',?_,?_,by simp [c],?_⟩
        · intro m le
          simp [List.mapM_cons,ev m (by omega),a m (by omega)]; rfl
        · intro F k
          exact (st.map (fun w => F (w::_)) (fun l => k (.cons l (.same _)))).trans
            (b (fun ws => F (u::ws)) (fun l => k (.cons (.same _) l)))
        · intro m le
          change (visible (f.binding key).mode _ ++ Observation.args key fs us).mapM _ = _
          have z := Execution.payloadMore pl (show M' ≤ m by omega)
          simp [visible,h,List.mapM_cons,z,q m (by omega)]; rfl

private theorem index {α β : Type} {xs : List α} {ys : List β} {f : α → E β}
    (h : xs.mapM f = .ok ys) {j : Nat} {x} (e : xs[j]? = some x) :
    ∃ y, ys[j]? = some y ∧ f x = .ok y := by
  induction xs generalizing ys j with
  | nil => simp at e
  | cons a as ih =>
    simp only [List.mapM_cons,bindOK,pureOK] at h
    obtain ⟨b,v,bs,w,rfl⟩ := h
    cases j with
    | zero => simp at e; subst e; exact ⟨_,rfl,v⟩
    | succ i => exact ih w (by simpa using e)

theorem good (sc : e.scoped = true) (n : Nat) : Good d e n := by
  induction n with
  | zero => intro mask t c h; contradiction
  | succ n ih =>
    intro mask t c h g s a lv fr ty
    cases t <;> try contradiction
    case var i =>
      rw [gen] at h
      split at h
      · rename_i on
        cases h
        subst lv
        simp only [UK4.live,List.getElem?_map,Option.map_eq_some_iff] at on
        obtain ⟨o,at_,so⟩ := on
        obtain ⟨v,rfl⟩ := Option.isSome_iff_exists.mp so
        obtain ⟨x,hx,dx⟩ := fr.get at_
        refine ⟨v,1,?_,?_⟩
        · rintro (_|m) le
          · omega
          simp [eval,at_]; rfl
        · have eq : UK2.subst s (.var i) = x := by rw [← runPlug,runVar]; simp [plug,hx]
          rw [eq]; exact dx
      · contradiction
    case intro key j xs =>
      rw [gen] at h
      simp only [bindOK] at h
      obtain ⟨f,found,h⟩ := h
      split at h
      · rename_i row tag
        split at h
        · rename_i arity
          simp only [bindOK,pureOK] at h
          obtain ⟨cs,ok,rfl⟩ := h
          have arity := eq_of_beq arity
          rw [← runPlug,runIntro,runPlug] at ty ⊢
          obtain ⟨_,_,_,_,args,_⟩ := ty.shape
          obtain ⟨vs,us,N,M,ev,ch,len,pl⟩ := goodFields ih arity ok lv fr (instTyped args)
          refine ⟨.node key j vs,N+1,?_,.intro key j us,M+1,ch _ (fun l => .intro l),?_⟩
          · rintro (_|m) le
            · omega
            simp [eval,ev m (by omega)]; rfl
          · have z := pl M (Nat.le_refl _)
            unfold Observation.args at z
            simp only [payload,found,tag,len,beq_self_eq_true,ite_true,Bind.bind,Except.bind,z]
            rfl
        · contradiction
      · contradiction
    case app fn x =>
      cases fn <;> try contradiction
      case lam k b A t =>
        rw [← runPlug,runApp,runLam,runPlug] at ty ⊢
        have red : Par (.app (.lam k b (UK2.subst s A) (UK3.run (up (plug s)) t)) (UK2.subst s x))
            (UK2.subst (UK2.subst s x::s) t) := by
          rw [← openOne]; exact .beta (.same _) (.same _)
        have tb := parallelType sc ty red
        have back : ∀ {v}, Denotes d (UK2.subst (UK2.subst s x::s) t) v →
            Denotes d (.app (.lam k b (UK2.subst s A) (UK3.run (up (plug s)) t)) (UK2.subst s x)) v :=
          fun ⟨u,m,p,q⟩ => ⟨u,m,.cons red p,q⟩
        rw [gen] at h
        split at h
        · simp only [bindOK,pureOK] at h
          obtain ⟨cx,hx,cb,hb,rfl⟩ := h
          obtain ⟨_,_,tx⟩ := parts ty
          obtain ⟨v,N,ev,dv⟩ := ih hx lv fr tx
          obtain ⟨w,M,ew,dw⟩ := ih hb (g := some v::g) (by simp [UK4.live,← lv])
            (.cons (fun _ q => by cases q; exact dv) fr) tb
          refine ⟨w,max N M+1,?_,back dw⟩
          rintro (_|m) le
          · omega
          simp [eval,ev m (by omega),ew m (by omega),Bind.bind,Except.bind]
        · simp only [bindOK,pureOK] at h
          obtain ⟨cb,hb,rfl⟩ := h
          obtain ⟨w,M,ew,dw⟩ := ih hb (g := none::g) (by simp [UK4.live,← lv])
            (.cons (fun _ q => nomatch q) fr) tb
          refine ⟨w,M+1,?_,back dw⟩
          rintro (_|m) le
          · omega
          simp [eval,ew m (by omega)]
    case elim key bits m bs x =>
      rw [gen] at h
      simp only [bindOK] at h
      obtain ⟨f,found,h⟩ := h
      split at h
      · rename_i count
        simp only [Bool.and_eq_true,beq_iff_eq] at count
        simp only [bindOK,pureOK] at h
        obtain ⟨arms,ok,cx,hx,rfl⟩ := h
        rw [← runPlug,runElim,runPlug] at ty ⊢
        obtain ⟨_,ix,tx,_⟩ := parts ty
        obtain ⟨v,N,ev,u,M,st,pl⟩ := ih hx lv fr tx
        -- Structural recursion over the data, by the depth of its projection.
        have fold : ∀ k u v, payload d k u = .ok v →
            (∃ a, Judges e [] (.elim key bits (UK2.subst s m) (bs.map (UK2.subst s)) u) a) →
            Calls d key bits (UK2.subst s m) (bs.map (UK2.subst s))
              (fun n => dispatch n g key (arms.map Prod.fst) (arms.map Prod.snd)) u v := by
          intro k
          induction k with
          | zero => intro u v h; contradiction
          | succ k rec =>
            intro u v pl ⟨_,ty⟩
            obtain ⟨_,_,tu,eq⟩ := parts ty
            cases u <;> try contradiction
            case pack S p q =>
              cases S <;> try contradiction
              obtain ⟨_,_,_,_,_,_,z⟩ := tu.shape
              obtain ⟨_,l,r⟩ := z.trans eq
              exact absurd (show False from by
                have keepS : ∀ {t u}, Star t u → ∀ b c a t', t = .sigma b c a t' → ∃ a t', u = .sigma b c a t' := by
                  intro t u p
                  induction p with
                  | refl => intro _ _ _ _ e; exact ⟨_,_,e⟩
                  | cons a _ ih => intro _ _ _ _ e; subst e; cases a; exact ih _ _ _ _ rfl
                have keepF : ∀ {t u}, Star t u → ∀ k xs, t = .fam k xs → ∃ ys, u = .fam k ys := by
                  intro t u p
                  induction p with
                  | refl => intro _ _ e; exact ⟨_,e⟩
                  | cons a _ ih => intro _ _ e; subst e; cases a; exact ih _ _ rfl
                obtain ⟨_,_,rfl⟩ := keepS l _ _ _ _ rfl
                obtain ⟨_,e⟩ := keepF r _ _ rfl
                cases e) id
            case intro name j ys =>
              obtain ⟨_,_,_,_,_,z⟩ := tu.shape
              cases famKey (z.trans eq)
              simp only [payload,bindOK,found] at pl
              obtain ⟨_,rfl',pl⟩ := pl
              cases rfl'
              split at pl
              · rename_i row tag
                split at pl
                · rename_i arity
                  have arity := eq_of_beq arity
                  simp only [bindOK,pureOK] at pl
                  obtain ⟨vs,pl,rfl⟩ := pl
                  have jl := (List.getElem?_eq_some_iff.mp tag).choose
                  have hr : bits[j]? = some (bits[j]'(by omega)) := List.getElem?_eq_getElem _
                  have hb : bs[j]? = some (bs[j]'(by omega)) := List.getElem?_eq_getElem _
                  generalize bits[j]'(by omega) = r at hr
                  generalize bs[j]'(by omega) = b at hb
                  obtain ⟨arm,ha,made⟩ := index ok (zipAt tag (zipAt hr hb))
                  simp only [bindOK,pureOK] at made
                  obtain ⟨sco,hs,body,hp,code,hc,rfl⟩ := made
                  obtain ⟨l1,l2⟩ := scopeLength hs
                  have len : r.length = ys.length := l1.trans arity
                  have red : Par (.elim key bits (UK2.subst s m) (bs.map (UK2.subst s)) (.intro key j ys))
                      (apps (UK2.subst s b) (inputs key bits (UK2.subst s m) (bs.map (UK2.subst s)) ys r)) :=
                    headPar (UK3.dispatch (by simp [hb]) hr len)
                  have t1 := parallelType sc ty red
                  have opened := openPeel hp s (inputs key bits (UK2.subst s m) (bs.map (UK2.subst s)) ys r)
                    (by rw [inputsLength _ _ _ _ len,List.length_reverse,l2])
                  obtain ⟨h,N,push,fr'⟩ := pushFrames rec l1 arity pl (appsTyped t1).2 fr
                  have lv' := branchLive hs (push N (Nat.le_refl _))
                  rw [lv] at lv'
                  obtain ⟨w,K,run,u,q,p,dw⟩ := ih hc lv' fr' (multiType sc t1 opened)
                  refine ⟨w,max N K+1,?_,u,q,.cons red (opened.trans p),dw⟩
                  rintro (_|n) le
                  · omega
                  exact (dispatchBranch (by simp [ha,routeList]) (by simp [ha]) (push n (by omega))).trans
                    (run n (by omega))
                · contradiction
              · contradiction
        have path : Star (.elim key bits (UK2.subst s m) (bs.map (UK2.subst s)) (UK2.subst s x))
            (.elim key bits (UK2.subst s m) (bs.map (UK2.subst s)) u) :=
          st.map _ (fun l => .elim (.same _) (.same _) l)
        obtain ⟨w,K,run,u',q,p,dw⟩ := fold M u v pl ⟨_,multiType sc ty path⟩
        refine ⟨w,max N K+1,?_,u',q,path.trans p,dw⟩
        rintro (_|n) le
        · omega
        simp only [eval,ev n (by omega),Bind.bind,Except.bind]
        exact run n (by omega)
      · contradiction

#print axioms good
end UK4.Agreement

namespace UK4.Agreement
open UK2 UK25 UK3

/-! ### A public name expands to the body that was compiled -/

private theorem unaffected {d : Env} {g t a} (j : Judges d g t a) {key}
    (h : Delta.Fresh d.globals key) (ds : Delta.Table) (u : Expr) :
    expand ((key,u)::ds) t = expand ds t := by
  induction j using Judges.rec
    (motive_2 := fun _ _ _ xs _ => xs.map (expand ((key,u)::ds)) = xs.map (expand ds))
    (motive_3 := fun _ _ _ cs _ => (cs.map (fun x => x.2.2)).map (expand ((key,u)::ds)) =
      (cs.map (fun x => x.2.2)).map (expand ds)) with
  | global mem e =>
    have neq := h _ (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp mem))
    subst_vars
    simp [expand,List.lookup_cons,beq_eq_false_iff_ne.mpr neq]
  | elim f routes arms _ _ _ _ l r w =>
    have cut : ∀ (rs : List (Row × Nat)) (p : Routes) (bs : List Expr),
        rs.length = bs.length → p.length = bs.length →
        ((rs.zip (p.zip bs)).map (fun x => x.2.2)) = bs := by
      intro rs
      induction rs with
      | nil => intros p bs h _; cases bs <;> simp_all
      | cons x xs ih =>
        intro p bs h k
        cases p <;> cases bs <;> simp_all
    rw [cut _ _ _ (by simpa using arms.symm) (routes.trans arms.symm)] at w
    rw [expand,expand,l,r,w]
  | _ => simp_all only [expand,List.map_cons,List.map_nil,List.cons.injEq]

private def Bodies (es : List Entry) (ds : Delta.Table) :=
  ∀ z ∈ es, ∀ body, z.source = .definition body →
    ds.lookup z.name = some (expand ds body) ∧
    ∀ key, Delta.Fresh es key → ∀ ds' u, expand ((key,u)::ds') body = expand ds' body

private theorem bodies {d : Env} : ∀ (rest es : List Entry) (ds : Delta.Table) (out : Env),
    forIn rest {d with globals := es} Delta.extendOne = .ok out → Bodies es ds →
    Bodies (rest.reverse ++ es) (rest.foldl Delta.add ds) := by
  intro rest
  induction rest with
  | nil => intros; assumption
  | cons e rest ih =>
    intro es ds out h inv
    rw [List.forIn_cons,bindOK] at h
    obtain ⟨_,x,tail⟩ := h
    unfold Delta.extendOne at x
    cases src : e.source with
    | moduleInput | external => rw [src] at x; contradiction
    | definition body =>
      simp only [src,Bool.not_true,Bool.false_eq_true,ite_false,bindOK] at x
      obtain ⟨_,check,eq⟩ := x
      cases eq
      obtain ⟨fresh,_,eq⟩ := Delta.extendInfo check src
      rw [eq] at tail
      have ty := Delta.extendBody check src
      simp only [List.reverse_cons,List.append_assoc,List.singleton_append,List.foldl_cons]
      apply ih (e::es) (Delta.add ds e) out tail
      intro z mem b hz
      rw [Delta.add,src]
      cases List.mem_cons.mp mem with
      | inl same =>
        subst z
        rw [src] at hz; cases hz
        exact ⟨by simp [unaffected ty fresh],
          fun k hk t u => unaffected ty (fun a m => hk a (List.mem_cons_of_mem _ m)) t u⟩
      | inr old =>
        obtain ⟨l,r⟩ := inv z old b hz
        refine ⟨?_,fun k hk => r k (fun a m => hk a (List.mem_cons_of_mem _ m))⟩
        rw [r _ fresh]
        simpa [List.lookup_cons,beq_eq_false_iff_ne.mpr (fresh z old)] using l

theorem expandGlobal {d : Env} (ok : d.audit true = .ok ()) {z : Entry} (mem : z ∈ d.globals)
    {body} (src : z.source = .definition body) :
    expanded d (.global z.name) = expanded d body := by
  obtain ⟨out,h⟩ := Delta.familyPrefix ok
  have b := bodies d.globals.reverse [] [] out h (by simp [Bodies])
  rw [List.reverse_reverse,List.append_nil] at b
  have l := (b z mem body src).1
  change List.lookup z.name (definitions d) = some (expand (definitions d) body) at l
  simp [expanded,expand,l]

theorem expandTree {n : Nat} {x : Expr} (h : UK35.Bridge.inputTree n x = true) (ds) :
    expand ds x = x := by
  induction n generalizing x with
  | zero => simp [UK35.Bridge.inputTree] at h
  | succ n ih =>
    cases x <;> try (simp [UK35.Bridge.inputTree] at h; done)
    case intro k j xs =>
      simp only [UK35.Bridge.inputTree,List.all_eq_true] at h
      rw [expand]
      congr 1
      exact (List.map_congr_left fun a m => ih (h a m)).trans (List.map_id xs)

/-! ### Programs -/

variable {p : UK35.Bridge.Project}

-- The three gates of `execute`. None of them runs the program.
structure Admitted (a : Program p) (x : Expr) (i : View) : Prop where
  tree : UK35.Bridge.inputTree 512 x = true
  typed : Request.check ⟨[],a.target⟩ p.env (a.source x) = .ok ()
  input : payload p.env 256 x = .ok i

theorem executeOK {a : Program p} {x : Expr} {n : Nat} {v : View} :
    a.execute x n = .ok v ↔ ∃ i, Admitted a x i ∧ UK4.run a.code n i = .ok v := by
  unfold Program.execute
  cases t : UK35.Bridge.inputTree 512 x with
  | false =>
    constructor
    · intro h; contradiction
    · rintro ⟨_,h,_⟩; have := h.tree; simp_all
  | true =>
    simp only [ite_true,bindOK]
    constructor
    · rintro ⟨_,c,i,b,r⟩; exact ⟨i,⟨t,c,b⟩,r⟩
    · rintro ⟨i,h,r⟩; exact ⟨_,h.typed,i,h.input,r⟩

-- For every admitted input the machine stops with a value at some budget and
-- the kernel's reduction of the same call reaches data with that value.
theorem complete (a : Program p) {x : Expr} {i : View} (h : Admitted a x i) :
    ∃ v N, (∀ n ≥ N, a.execute x n = .ok v) ∧
      Denotes p.env (expanded p.env (a.source x)) v := by
  have form := (accepted h.typed).1
  unfold Request.form at form
  rw [bindOK] at form
  obtain ⟨_,audit,_⟩ := form
  have found := a.op.installed
  have body := expandGlobal audit (List.mem_of_find?_eq_some found) rfl
  have eq : expanded p.env (a.source x) = .app (expanded p.env a.op.term) x := by
    rw [← body]
    simp only [Program.source,expanded,expand,expandTree h.tree]
  have ty := Delta.checkedExpansion h.typed
  have sc : Env.scoped {p.env with globals := []} = true := by
    simpa only [Env.scoped,List.all_nil,Bool.true_and] using
      (Bool.and_eq_true _ _ |>.mp (Env.auditScoped audit)).2
  rw [eq] at ty ⊢
  have made := a.generated
  unfold compile at made
  split at made
  · rename_i k b A t fn
    rw [fn] at ty ⊢
    split at made
    · have red : Par (.app (.lam k b A t) x) (UK2.subst [x] t) := .beta (.same _) (.same _)
      obtain ⟨v,N,run,u,m,q,d⟩ := good (d := p.env) sc _ made (g := [some i]) (s := [x]) rfl
        (.cons (fun _ e => by cases e; exact ⟨x,256,.refl,h.input⟩) .nil) (parallelType sc ty red)
      exact ⟨v,N,fun n le => executeOK.mpr ⟨i,h,run n le⟩,u,m,.cons red q,d⟩
    · contradiction
  · contradiction

theorem executeDenotes (a : Program p) {x n v} (h : a.execute x n = .ok v) :
    Denotes p.env (expanded p.env (a.source x)) v := by
  obtain ⟨i,adm,r⟩ := executeOK.mp h
  obtain ⟨w,N,all,d⟩ := complete a adm
  obtain ⟨j,adm',r'⟩ := executeOK.mp (all N (Nat.le_refl _))
  cases Except.ok.inj (adm.input.symm.trans adm'.input)
  cases evalUnique r r'
  exact d

-- If both computations finish, the normal form projects to the machine's
-- value. Success of the projection is a conclusion.
theorem agreement (a : Program p) {x n v m u} (h : a.execute x n = .ok v)
    (k : computeAt m (expanded p.env (a.source x)) = .ok u) :
    ∃ b, ∀ j ≥ b, payload p.env j u = .ok v := by
  obtain ⟨_,adm,_⟩ := executeOK.mp h
  exact (executeDenotes a h).project (Compute.star k) (checkedNormal adm.typed k)

-- A completed kernel normalization already guarantees that the machine
-- finishes, with the same value.
theorem converse (a : Program p) {x i m u} (h : Admitted a x i)
    (k : computeAt m (expanded p.env (a.source x)) = .ok u) :
    ∃ v N, (∀ n ≥ N, a.execute x n = .ok v ∧ payload p.env n u = .ok v) := by
  obtain ⟨v,N,run,d⟩ := complete a h
  obtain ⟨M,q⟩ := d.project (Compute.star k) (checkedNormal h.typed k)
  exact ⟨v,max N M,fun n le => ⟨run n (by omega),q n (by omega)⟩⟩

-- Both computations finish on every admitted input, with the same value.
theorem settles (a : Program p) {x i} (h : Admitted a x i) :
    ∃ u v N, ∀ n ≥ N, computeAt n (expanded p.env (a.source x)) = .ok u ∧
      a.execute x n = .ok v ∧ payload p.env n u = .ok v := by
  obtain ⟨b,u,_,k⟩ := checkedHalts h.typed
  obtain ⟨v,N,q⟩ := converse a h (k b (Nat.le_refl _))
  exact ⟨u,v,max b N,fun n le => ⟨k n (by omega),q n (by omega)⟩⟩

theorem observeAgrees (a : Program p) {x n v depth w} (h : a.execute x n = .ok v)
    (k : observe p.env a.target (a.source x) depth = .ok w) : v = w := by
  unfold observe at k
  rw [bindOK] at k
  obtain ⟨r,_,k⟩ := k
  obtain ⟨b,q⟩ := (executeDenotes a h).project r.reached r.stable
  exact Except.ok.inj ((q _ (Nat.le_max_left b depth)).symm.trans
    (Execution.payloadMore k (Nat.le_max_right b depth)))

-- The per-input comparison can never be the reason for a rejection.
def direct (a : Program p) (text : String) (fuel := 2048) : E String := do
  let x ← a.input text
  render 256 a.op.output (← a.execute x fuel)

theorem directAgrees (a : Program p) {text fuel depth r s} (h : direct a text fuel = .ok r)
    (k : a.invoke text fuel depth = .ok s) : r = s := by
  obtain ⟨x,v,hx,hv,_,hr⟩ := a.invoke_success k
  simp only [direct,hx,hv,Bind.bind,Except.bind,hr] at h
  exact (Except.ok.inj h).symm

theorem invokeDirect (a : Program p) {text fuel depth s}
    (k : a.invoke text fuel depth = .ok s) : direct a text fuel = .ok s := by
  obtain ⟨x,v,hx,hv,_,hr⟩ := a.invoke_success k
  simp only [direct,hx,hv,Bind.bind,Except.bind,hr]

theorem directSound (a : Program p) {text fuel r} (h : direct a text fuel = .ok r) :
    ∃ x v, a.input text = .ok x ∧ a.execute x fuel = .ok v ∧ render 256 a.op.output v = .ok r ∧
      Denotes p.env (expanded p.env (a.source x)) v := by
  simp only [direct,bindOK] at h
  obtain ⟨x,hx,v,hv,hr⟩ := h
  exact ⟨x,v,hx,hv,hr,executeDenotes a hv⟩

#print axioms expandGlobal
#print axioms complete
#print axioms agreement
#print axioms converse
#print axioms settles
#print axioms observeAgrees
#print axioms directSound
end UK4.Agreement
