import Yuta.Kernel.Realization
import research.EnvironmentAdmission
import research.ArgumentDecision

/-! One walk over a term finds its type and its demand. Each subterm is typed
once, in a context that is known to be well formed; the demand reads the types
of the heads from there. -/
namespace Yuta.Decision.Total
open Yuta.Term Yuta.Metatheory
open YutaUsage (Mode)
open Real

variable {d : Env} {g : Ctx}

/-- The demand is wanted only for typed terms. It depends on `live`, which the
type of an enclosing head may decide, so it waits for that. -/
structure Walk (d : Env) (g : Ctx) (t : Expr) where
  ans : Answer d g t
  use : Has d g t → (live : Bool) → Real (Allow d g live t)

def Walk.no {t : Expr} (bad : ¬ Has d g t) : Walk d g t := ⟨.no bad,fun h => (bad h).elim⟩

def Walk.sort (ok : Basis d) (w : Formed d g) {a : Expr} (r : Walk d g a) : SortAnswer d g a :=
  asSort ok w r.ans

/-- The normal form of a type that is known to be one. -/
def normalR (ok : Basis d) (w : Formed d g) {a : Expr} (u : TypeOf d g a) : Real (Normal d g a) := by
  have sn := typeSN ok w u
  refine ⟨some (nf a sn),fun y => ?_⟩
  obtain ⟨r,n⟩ := reaches sn
  rw [Option.map_id,id_eq,Option.some.injEq]
  exact ⟨fun e => e ▸ (show Normal d g a (nf a sn) from ⟨w,u,r,stableOfSettled n⟩),
    fun h => stableUnique (r.join.symm.trans h.2.2.1.join) (stableOfSettled n) h.2.2.2⟩

def headR (ok : Basis d) (w : Formed d g) {t : Expr} (r : Answer d g t) : Real (Head d g t) := by
  cases r with
  | no bad => exact impossible fun _ v => bad ⟨_,v.2.1⟩
  | yes a j u =>
    have sn := typeSN ok w u
    refine ⟨some (nf a sn),fun y => ?_⟩
    obtain ⟨r,n⟩ := reaches sn
    have typed := j.conv r.join
    rw [Option.map_id,id_eq,Option.some.injEq]
    exact ⟨fun e => e ▸ (show Head d g t (nf a sn) from ⟨w,typed,stableOfSettled n⟩),
      fun h => stableUnique (uniqueByNames ok.names typed h.2.1) (stableOfSettled n) h.2.2⟩

def shareR (ok : Basis d) (w : Formed d g) (b : Binder) (u : TypeOf d g b.ty) :
    Decidable (MayShare d g b) := by
  unfold MayShare
  split
  · exact satisfies (normalR ok w u) fun x => decidable_of_iff _ (shareShape_iff d.data x)
  · exact .isTrue trivial

def lamR (d : Env) (g : Ctx) (live : Bool) (k : YutaUsage.Calls) (b : Mode) (u : Uses) :
    Decidable (LambdaOK d g live k b u) := by
  unfold LambdaOK FreeCapture
  infer_instance

theorem instHas {seen bs xs} (h : Inst d g seen bs xs) : ∀ x ∈ xs, Has d g x := by
  induction bs generalizing seen xs with
  | nil => cases h; simp
  | cons _ _ ih =>
    cases h with
    | cons j r => exact List.forall_mem_cons.mpr ⟨⟨_,j⟩,ih r⟩

theorem armsHave {k m} {cs : Yuta.Metatheory.Cases} (h : Methods d g k m cs) : ∀ z ∈ cs, Has d g z.2.2 := by
  induction cs with
  | nil => simp
  | cons z cs ih =>
    cases h with
    | branch _ j r => exact List.forall_mem_cons.mpr ⟨⟨_,j⟩,ih r⟩

def actualR (live : Bool) : (ms : List Mode) → {xs : List Expr} → Yuta.Typing.Each (Walk d g) xs →
    (∀ x ∈ xs, Has d g x) → Real (actual live ms xs (fun x _ b => Allow d g b x))
  | [],_,.nil,_ => done _
  | [],_,.cons _ _,_ => fail
  | _::_,_,.nil,_ => fail
  | b::ms,_,.cons x xs,h => by
    rw [actual]
    exact seq (x.use (h _ (by simp)) _) fun _ =>
      seq (actualR live ms xs fun y m => h y (List.mem_cons_of_mem _ m)) fun _ => done _

def armsR (k : String) (m : Expr) (live : Bool) : (rs : List (Row × Nat)) → (p : Routes) →
    {xs : List Expr} → Yuta.Typing.Each (Walk d g) xs → (∀ z ∈ rs.zip (p.zip xs), Has d g z.2.2) →
    Real (arms k m live rs p xs (fun x _ b => Allow d g b x))
  | [],[],_,.nil,_ => done _
  | [],[],_,.cons _ _,_ => fail
  | [],_::_,_,_,_ => fail
  | _::_,[],_,_,_ => fail
  | _::_,_::_,_,.nil,_ => fail
  | (r,_)::rs,bits::p,_,.cons x xs,h => by
    rw [arms]
    exact seq (lookup _) fun _ => seq (x.use (h _ (List.mem_cons_self ..)) _) fun _ =>
      seq (armsR k m live rs p xs fun z e => h z (by simp [e])) fun _ => done _

def walk (ok : Basis d) (sc : Schema d) {g : Ctx} (w : Formed d g) :
    (t : Expr) → Walk d g t
  | .univ i => ⟨.yes (.univ (i+1)) .univ ⟨_,.univ⟩,fun _ _ => by rw [Allow]; exact done _⟩
  | .var i =>
    ⟨match e : g[i]? with
      | some _ => .yes _ (.var e) (lookupType ok w e)
      | none => .no (by
          rintro ⟨_,j⟩
          obtain ⟨_,h,_⟩ := j.shape
          rw [e] at h; contradiction),
     fun _ _ => by rw [Allow]; exact guardR inferInstance fun _ => done _⟩
  | .global k => ⟨globalAnswer sc w k,fun _ _ => by rw [Allow]; exact seq (lookup _) fun _ => done _⟩
  | .app f x =>
    let f' := walk ok sc w f
    let x' := walk ok sc w x
    ⟨applyChecked ok w f'.ans x'.ans,fun h live => by
      have p : Has d g f ∧ Has d g x := by
        obtain ⟨_,j⟩ := h
        obtain ⟨_,_,_,_,a,b,_⟩ := j.ofApp
        exact ⟨⟨_,a⟩,⟨_,b⟩⟩
      rw [Allow]
      exact piR (headR ok w f'.ans) fun _ => seq (f'.use p.1 _) fun _ => seq (x'.use p.2 _) fun _ => done _⟩
  | .pack s x y =>
    let s' := walk ok sc w s
    let x' := walk ok sc w x
    let y' := walk ok sc w y
    match s'.sort ok w with
    | .no bad => .no fun p => bad (packNeeds p).1
    | .yes l u => ⟨packChecked ok w (.yes l u) x'.ans y'.ans,fun h live => by
        have p : Has d g x ∧ Has d g y := by
          obtain ⟨_,_,_,_,_,_,a,b⟩ := packNeeds h
          exact ⟨⟨_,a⟩,⟨_,b⟩⟩
        rw [Allow]
        exact pairR (normalR ok w ⟨l,u⟩) fun _ _ _ _ => seq (s'.use ⟨_,u⟩ _) fun _ =>
          seq (x'.use p.1 _) fun _ => seq (y'.use p.2 _) fun _ => done _⟩
  | .pi k b a e =>
    let a' := walk ok sc w a
    match a'.sort ok w with
    | .no bad => .no fun ⟨_,j⟩ => by obtain ⟨_,_,l,_,_⟩ := j.shape; exact bad ⟨_,l⟩
    | .yes i u =>
      let e' := walk ok sc (Formed.cons (b := ⟨b,a⟩) w u) e
      match e'.sort ok (Formed.cons (b := ⟨b,a⟩) w u) with
      | .no bad => .no fun ⟨_,j⟩ => by obtain ⟨_,_,_,r,_⟩ := j.shape; exact bad ⟨_,r⟩
      | .yes _ z => ⟨.yes _ (.pi u z) ⟨_,.univ⟩,fun _ _ => by
          rw [Allow]
          exact guardR (shareR ok w ⟨b,a⟩ ⟨i,u⟩) fun _ => seq (a'.use ⟨_,u⟩ _) fun _ =>
            seq (e'.use ⟨_,z⟩ _) fun _ => done _⟩
  | .sigma b c a e =>
    let a' := walk ok sc w a
    match a'.sort ok w with
    | .no bad => .no fun ⟨_,j⟩ => by obtain ⟨_,_,l,_,_⟩ := j.shape; exact bad ⟨_,l⟩
    | .yes i u =>
      let e' := walk ok sc (Formed.cons (b := ⟨b,a⟩) w u) e
      match e'.sort ok (Formed.cons (b := ⟨b,a⟩) w u) with
      | .no bad => .no fun ⟨_,j⟩ => by obtain ⟨_,_,_,r,_⟩ := j.shape; exact bad ⟨_,r⟩
      | .yes l z => ⟨.yes _ (.sigma u z) ⟨_,.univ⟩,fun _ _ => by
          rw [Allow]
          exact guardR (shareR ok w ⟨b,a⟩ ⟨i,u⟩) fun _ =>
            guardR (shareR ok (Formed.cons (b := ⟨b,a⟩) w u) ⟨c,e⟩ ⟨l,z⟩) fun _ =>
            seq (a'.use ⟨_,u⟩ _) fun _ => seq (e'.use ⟨_,z⟩ _) fun _ => done _⟩
  | .lam k b a e =>
    let a' := walk ok sc w a
    match a'.sort ok w with
    | .no bad => .no fun ⟨_,j⟩ => bad j.shape.1
    | .yes i u =>
      let e' := walk ok sc (Formed.cons (b := ⟨b,a⟩) w u) e
      ⟨match e'.ans with
        | .no bad => .no fun ⟨_,j⟩ => bad ⟨_,j.shape.2.choose_spec.1⟩
        | .yes _ z ty => .yes _ (.lam u z) (by obtain ⟨_,r⟩ := ty; exact ⟨_,.pi u r⟩),
       fun h _ => by
        have p : Has d (⟨b,a⟩::g) e := by obtain ⟨_,j⟩ := h; exact ⟨_,j.shape.2.choose_spec.1⟩
        rw [Allow]
        exact guardR (shareR ok w ⟨b,a⟩ ⟨i,u⟩) fun _ => seq (a'.use ⟨_,u⟩ _) fun _ =>
          seq (e'.use p _) fun _ => guardR (lamR _ _ _ _ _ _) fun _ => done _⟩
  | .split x m t =>
    let x' := walk ok sc w x
    match opens ok w x'.ans with
    | .no bad => .no fun h => bad (splitPair h)
    | .yes b c A B j ty st =>
      have wm : Formed d (.index (.sigma b c A B)::g) := by obtain ⟨_,h⟩ := ty; exact .cons w h
      let m' := walk ok sc wm m
      let t' := walk ok sc (pairScope w ty) t
      ⟨splitAnswer ok w j ty (m'.sort ok wm) t'.ans,fun h live => by
        have p := splitNeeds ok j h
        rw [Allow]
        exact atPair ⟨w,j,st⟩ (fun _ n => stableUnique (uniqueByNames ok.names j n.2.1) st n.2.2)
          (seq (x'.use ⟨_,j⟩ _) fun _ => seq (m'.use (p.1.elim fun _ q => ⟨_,q⟩) _) fun _ =>
            seq (t'.use ⟨_,p.2⟩ _) fun _ => guardR inferInstance fun _ => done _)⟩
  | .fam k xs =>
    let xs' := Yuta.Typing.Each.build xs fun x _ => walk ok sc w x
    ⟨familyAnswer ok sc w k xs (xs'.map fun _ => Walk.ans),fun h _ => by
      have p : ∀ x ∈ xs, Has d g x := by obtain ⟨_,_,a,_⟩ := h.choose_spec.shape; exact instHas a
      rw [Allow]
      exact seq (lookup _) fun _ => seq (actualR _ _ xs' p) fun _ => done _⟩
  | .intro k i xs =>
    let xs' := Yuta.Typing.Each.build xs fun x _ => walk ok sc w x
    ⟨constructorAnswer ok sc w k i xs (xs'.map fun _ => Walk.ans),fun h _ => by
      have p : ∀ x ∈ xs, Has d g x := by obtain ⟨_,_,_,_,a,_⟩ := h.choose_spec.shape; exact instHas a
      rw [Allow]
      exact seq (lookup _) fun _ => seq (lookup _) fun _ => actualR _ _ xs' p⟩
  | .elim k p m bs x =>
    let m' := walk ok sc w m
    let bs' := Yuta.Typing.Each.build bs fun b _ => walk ok sc w b
    let x' := walk ok sc w x
    ⟨elimAnswer ok sc w k p m bs x m'.ans (bs'.map fun _ => Walk.ans) x'.ans,fun h live => by
      rw [Allow]
      exact seqWith (lookup _) fun f found => guardR inferInstance fun _ => by
        have q : Has d g m ∧ Has d g x ∧ ∀ z ∈ f.rows.zipIdx.zip (p.zip bs), Has d g z.2.2 := by
          obtain ⟨_,_,_,e,_,_,a,b,c,_⟩ := h.choose_spec.shape
          cases (fromSome found).symm.trans e
          exact ⟨⟨_,a⟩,⟨_,b⟩,armsHave c⟩
        exact seq (m'.use q.1 _) fun _ => seq (x'.use q.2.1 _) fun _ =>
          seq (armsR _ _ _ _ _ bs' q.2.2) fun _ => done _⟩
termination_by t => sizeOf t
decreasing_by
  all_goals first | decreasing_tactic | (have := List.sizeOf_lt_of_mem (by assumption); simp_wf; omega)

def infer (ok : Basis d) (sc : Schema d) (w : Formed d g) (t : Expr) : Answer d g t :=
  (walk ok sc w t).ans

def check (ok : Basis d) (sc : Schema d) (w : Formed d g)
    (t a : Expr) : Bool :=
  match asSort ok w (infer ok sc w a), infer ok sc w t with
  | .yes _ u,.yes _ _ v => same _ _ (typeSN ok w v) (rawSN ok w u)
  | _,_ => false

theorem complete (ok : Basis d) (sc : Schema d) (w : Formed d g)
    (t a : Expr) :
    check ok sc w t a = true ↔ TypeOf d g a ∧ Judges d g t a := by
  unfold check
  cases asSort ok w (infer ok sc w a) with
  | no bad => exact ⟨by simp,fun h => (bad h.1).elim⟩
  | yes l u =>
    cases infer ok sc w t with
    | no bad => exact ⟨by simp,fun h => False.elim (bad ⟨_,h.2⟩)⟩
    | yes b j h =>
      exact ⟨fun e => ⟨⟨l,u⟩,(exactTarget ok j _ _).mp e⟩,
        fun e => (exactTarget ok j _ _).mpr e.2⟩

def contextOK (ok : Basis d) (sc : Schema d) :
    (g : Ctx) → Decidable (Formed d g)
  | [] => .isTrue .nil
  | b :: g => by
    cases contextOK ok sc g with
    | isFalse bad => exact .isFalse fun | .cons w _ => bad w
    | isTrue w =>
      cases asSort ok w (infer ok sc w b.ty) with
      | yes _ j => exact .isTrue (.cons w j)
      | no bad => exact .isFalse fun | .cons _ j => bad ⟨_,j⟩

def verify (ok : Basis d) (sc : Schema d) (g : Ctx) (t a : Expr) : Bool :=
  match contextOK ok sc g with
  | .isTrue w => check ok sc w t a
  | .isFalse _ => false

theorem verifyComplete (ok : Basis d) (sc : Schema d) (g : Ctx) (t a : Expr) :
    verify ok sc g t a = true ↔ Formed d g ∧ TypeOf d g a ∧ Judges d g t a := by
  unfold verify
  cases contextOK ok sc g with
  | isTrue w => simp [complete, w]
  | isFalse h => simp [h]

#print axioms verifyComplete

theorem emptyOK : Env.audit {} true = .ok () := by rfl

def closed (t a : Expr) : Bool := check (Basis.legacy emptyOK) emptySchema .nil t a

theorem closedComplete (t a : Expr) :
    closed t a = true ↔ TypeOf {} [] a ∧ Judges {} [] t a :=
  complete (Basis.legacy emptyOK) emptySchema .nil t a

#print axioms complete
#print axioms closedComplete
end Yuta.Decision.Total
