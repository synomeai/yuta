import research.MorphismDemand
import Yuta.Kernel.Weaving

/-! Why a woven environment needs no second audit: `weaveSound`. What was
proved in a part, with its holes unknown, holds after linking, and everything
in the result is typed. -/
namespace Yuta.Metatheory
open Yuta.Term
open YutaUsage (D Q Mode Fits Rig rank)

deriving instance ReflBEq, LawfulBEq for Binder
deriving instance ReflBEq, LawfulBEq for Field
deriving instance ReflBEq, LawfulBEq for Row
deriving instance ReflBEq, LawfulBEq for Family

/-! What an audit establishes, without the checker -/

variable {d e : Env}

/-- `b` is a term for `a` that may stand where a global of mode `m` stood. -/
def Image (e : Env) (m : Mode) (x a : Expr) : Prop := Judges e [] x a ∧ ∃ v,
  (m.consumes = true → Spends e [] x v) ∧ (m.weight.get 0 = .many → Capture (resources e []) v) ∧
    Usage.Upper (resources e []) v ∧ (m.weight.get 1 ≠ 0 → Ghost (resources e []) v)

/-- Every global has a type, and every definition has its type. A counted
definition captures only what may be used many times. -/
inductive Trusted (free : String → Bool) (d : Env) : List Entry → Prop where
  | nil : Trusted free d []
  | cons {a es} : Trusted free d es → Delta.Fresh es a.name →
      (∃ l, Judges {d with globals := es} [] a.binding.ty (.univ l)) →
      (∀ body, a.source = .definition body → Judges {d with globals := es} [] body a.binding.ty ∧
        (free a.name = false → ∃ v, Spends {d with globals := es} [] body v ∧
          Capture (resources {d with globals := es} []) v ∧ Ghost (resources {d with globals := es} []) v)) →
      Trusted free d (a::es)

theorem Trusted.suffix {free ys} : ∀ xs, Trusted free d (xs++ys) → Trusted free d ys
  | [],h => h
  | _::xs,.cons h _ _ _ => suffix xs h

theorem extendFacts {a out} (h : Env.extend d a = .ok out) : Delta.Fresh d.globals a.name ∧
    (∃ l, Judges d [] a.binding.ty (.univ l)) ∧ out = {d with globals := a::d.globals} := by
  unfold Env.extend at h
  cases src : a.source with
  | definition body =>
    simp only [src] at h
    split at h
    · contradiction
    · rename_i no
      simp only [bindOK,pureOK] at h
      obtain ⟨_,t,_,v,_,_,_,_,_,_,_,_,eq⟩ := h
      obtain ⟨l,s⟩ := discardOK.mp v
      exact ⟨by simpa [Delta.Fresh,List.any_eq_true] using no,⟨l,(Yuta.Metatheory.sound d _ t).conv (level s)⟩,eq.symm⟩
  | _ =>
    simp only [src] at h
    split at h
    · contradiction
    · rename_i no
      simp only [bindOK,pureOK] at h
      obtain ⟨_,t,_,v,_,_,eq⟩ := h
      obtain ⟨l,s⟩ := discardOK.mp v
      exact ⟨by simpa [Delta.Fresh,List.any_eq_true] using no,⟨l,(Yuta.Metatheory.sound d _ t).conv (level s)⟩,eq.symm⟩

inductive Placed (d e : Env) (abs : String → Bool) : List Entry → SigMap → Prop where
  | nil : Families d e abs φ → Placed d e abs [] ⟨φ,.global⟩
  | cons {es θ a x} : Placed d e abs es θ → Delta.Fresh es a.name →
      (∃ l, Judges {d with globals := es} [] a.binding.ty (.univ l)) →
      Image e a.binding.mode x (θ.act a.binding.ty) →
      Placed d e abs (a::es) ⟨θ.fam,fun k => if k = a.name then x else θ.glob k⟩

/-- The image of a global that runs reads nothing absent at run time. -/
inductive Runs (e : Env) : List Entry → List Uses → Prop where
  | nil : Runs e [] []
  | cons {a es v vs} : (a.binding.mode.weight.get 1 ≠ 0 → Ghost (resources e []) v) → Runs e es vs →
      Runs e (a::es) (v::vs)

theorem Ghost.wired {es : List Entry} {vs : List Uses} (hs : Runs e es vs) :
    ∀ {u}, Ghost (resources {d with globals := es} []) u → Ghost (resources e []) (wire vs u) := by
  have none : ∀ x y : Q, x = 0 ∨ y = 0 → x * y = 0 := by intro x y; cases x <;> cases y <;> decide
  induction hs with
  | nil => intros _ _ _ _ _ _; rfl
  | @cons a es v vs h _ ih =>
    intro u g i b found dead
    have rest := ih (u := tail u) (fun j c at_ => g (j+1) c (by simpa [resources] using at_)) i b found dead
    have here : (u 0).get 1 * (v i).get 1 = 0 := by
      by_cases z : a.binding.mode.weight.get 1 = 0
      · exact none _ _ (.inl (g 0 a.binding (by simp [resources]) z))
      · exact none _ _ (.inr (h z i b found dead))
    change (u 0).get 1 * (v i).get 1 + (wire vs (tail u) i).get 1 = 0
    rw [here,rest]; rfl

theorem Placed.filled {abs es θ} (w : Placed d e abs es θ) : ∃ vs, Filled d e abs es θ vs ∧
    ∀ {u}, Ghost (resources {d with globals := es} []) u → Ghost (resources e []) (wire vs u) := by
  suffices ∃ vs, Filled d e abs es θ vs ∧ Runs e es vs by
    obtain ⟨vs,f,h⟩ := this; exact ⟨vs,f,Ghost.wired h⟩
  induction w with
  | nil h => exact ⟨_,.nil h,.nil⟩
  | cons _ fresh ty im ih =>
    obtain ⟨vs,w,h⟩ := ih
    obtain ⟨j,v,use,cap,_,run⟩ := im
    exact ⟨v::vs,.cons w fresh (ty.elim fun _ j => ⟨_,j⟩) j use cap,.cons run h⟩

/-! A new global does not disturb older ones -/

theorem growFlow {a : Entry} : Flow e {e with globals := a::e.globals} {} [] insert := by
  refine ⟨?_,by simp,?_,?_⟩
  · exact insertLinear
  · intro b i mem _
    have eq : insert (delta (([] : Ctx).length+i)) = delta (([] : Ctx).length+(i+1)) := by
      simpa using (deltaSucc i).symm
    rw [eq]
    exact .global (e := b) (List.mem_zipIdx_iff_getElem?.mpr (by simpa using List.mem_zipIdx_iff_getElem?.mp mem)) rfl
  · intro u cap i b found
    cases i with
    | zero => exact .inr rfl
    | succ i => exact cap i b (by simpa [resources] using found)

theorem growMorphism {a : Entry} : Morphism e {e with globals := a::e.globals} (fun _ => false) {} := by
  have base := Morphism.unit e
  refine ⟨base.closed,?_,base.families⟩
  intro b mem
  obtain ⟨i,lt,h⟩ := List.getElem_of_mem mem
  rw [SigMap.actId]
  exact .global (i := i+1) (List.mem_zipIdx_iff_getElem?.mpr (by simp [← h])) rfl

theorem Image.global {e : Env} {b : Entry} (mem : b ∈ e.globals) :
    Image e b.binding.mode (.global b.name) b.binding.ty := by
  obtain ⟨i,lt,h⟩ := List.getElem_of_mem mem
  have at_ : (b,i) ∈ e.globals.zipIdx := List.mem_zipIdx_iff_getElem?.mpr (by simp [← h])
  have here : ∀ {j c}, (resources e [])[j]? = some c → j = i → c = b.binding := by
    intro j c found eq
    subst eq
    simpa [resources,lt,h] using found.symm
  have away : ∀ {j}, j ≠ i → (delta i j).get 0 = 0 := by
    intro j ne
    have : delta i j = 0 := by simp [delta,Ne.symm ne]
    rw [this]; rfl
  refine ⟨.global at_ rfl,if b.binding.mode.consumes then delta i else zero,?_,?_,?_,?_⟩
  · intro use
    simpa [use] using Spends.global (g := []) at_ rfl
  · intro many j c found
    by_cases eq : j = i
    · exact .inl (here found eq ▸ many)
    · right; split
      · exact away eq
      · rfl
  · intro j c found
    by_cases use : b.binding.mode.consumes = true
    · by_cases eq : j = i
      · have := here found eq
        subst this; subst eq
        have one : delta j j = 1 := by simp [delta]
        simp only [use,ite_true,one]
        cases m : b.binding.mode with
        | index | copied => rw [m] at use; contradiction
        | pass k => cases k <;> decide
      · simp only [use,ite_true]; rw [away eq]; exact Nat.zero_le _
    · simp only [use]; exact Nat.zero_le _
  · intro runs j c found dead
    by_cases eq : j = i
    · exact absurd (here found eq ▸ dead) runs
    · have : delta i j = 0 := by simp [delta,Ne.symm eq]
      split
      · rw [this]; rfl
      · rfl

theorem Image.grow {m x t} {a : Entry} (sig : Signature {e with globals := a::e.globals}) (h : Image e m x t) :
    Image {e with globals := a::e.globals} m x t := by
  obtain ⟨j,v,use,cap,up,run⟩ := h
  have id := SigMap.actId
  refine ⟨?_,insert v,?_,fun k => growFlow.capture v (cap k),?_,?_⟩
  · simpa [id] using growMorphism.typed (a := t) sig j (avoidsNone _)
  · intro c
    simpa [id] using growMorphism.spends sig (use c) (avoidsNone _) growFlow up
  · intro i b found
    cases i with
    | zero => exact Nat.zero_le _
    | succ i => exact up i b (by simpa [resources] using found)
  · intro r i b found dead
    cases i with
    | zero => rfl
    | succ i => exact run r i b (by simpa [resources] using found) dead

theorem Placed.grow {abs es θ} {a : Entry} (sig : Signature {e with globals := a::e.globals})
    (w : Placed d e abs es θ) : Placed d {e with globals := a::e.globals} abs es θ := by
  induction w with
  | nil h => exact .nil h
  | cons _ fresh ty im ih => exact .cons ih fresh ty (im.grow sig)


theorem Trusted.signature {free} (base : ({e with globals := []} : Env).audit true = .ok ())
    {es} (h : Trusted free e es) : Signature {e with globals := es} := by
  have sig := Yuta.Metatheory.signature (Env.auditScoped base)
  refine ⟨?_,sig.indices,sig.motive,sig.rows⟩
  have all : ∀ a ∈ es, ∀ s, run s a.binding.ty = a.binding.ty := by
    induction h with
    | nil => simp
    | cons _ _ ty _ ih =>
      obtain ⟨_,j⟩ := ty
      exact List.forall_mem_cons.mpr ⟨fun s => Delta.bound j s,ih⟩
  exact fun a i mem => all a (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp mem))

/-- One checked body, moved. -/
theorem Placed.body {free abs es θ a} (w : Placed d e abs es θ) (sig : Signature e)
    (h : Trusted free d (a::es)) (okTy : avoids abs a.binding.ty = true) :
    (∃ l, Judges e [] (θ.act a.binding.ty) (.univ l)) ∧
    ∀ body, a.source = .definition body → avoids abs body = true →
      Judges e [] (θ.act body) (θ.act a.binding.ty) ∧
      (free a.name = false → ∃ v, Spends e [] (θ.act body) v ∧ Capture (resources e []) v ∧ Ghost (resources e []) v) := by
  obtain ⟨vs,f,ghost⟩ := w.filled
  cases h with
  | cons _ fresh ty def_ =>
    obtain ⟨s,j⟩ := ty
    refine ⟨⟨s,by simpa [SigMap.act] using f.morphism.typed sig j okTy⟩,fun body src ok => ?_⟩
    obtain ⟨j,use⟩ := def_ body src
    refine ⟨f.morphism.typed sig j ok,fun no => ?_⟩
    obtain ⟨v,s,cap,dead⟩ := use no
    exact ⟨_,f.morphism.spends sig s ok f.closedFlow (captureUpper cap),f.closedFlow.capture v cap,ghost dead⟩

theorem placeCons (φ : String → String) (ds : Delta.Table) (key : String) (x : Expr) :
    place φ ((key,x)::ds) = ⟨(place φ ds).fam,fun k => if k = key then x else (place φ ds).glob k⟩ := by
  have h := SigMap.tableCons ds key x
  have g := congrArg SigMap.glob h
  exact congrArg (SigMap.mk φ) g

theorem Placed.image {abs es θ} (w : Placed d e abs es θ) :
    ∀ b ∈ es, Image e b.binding.mode (θ.glob b.name) (θ.act b.binding.ty) := by
  induction w with
  | nil => simp
  | @cons es θ a x old fresh ty im ih =>
    obtain ⟨vs,f,_⟩ := old.filled
    intro b mem
    rcases List.mem_cons.mp mem with rfl | mem
    · obtain ⟨_,j⟩ := ty
      rw [SigMap.unaffected j fresh]
      simpa using im
    · rw [f.typesKept b mem _ fresh]
      simpa [fresh b mem] using ih b mem

/-- What linking maintains. -/
structure Good (free : String → Bool) (s : Weaving) : Prop where
  closed : ∀ a ∈ s.env.globals, ∃ body, a.source = .definition body
  base : ({s.env with globals := []} : Env).audit true = .ok ()
  trusted : Trusted free s.env s.env.globals
  table : Placed s.env s.env (fun _ => false) s.env.globals (place id s.table)

theorem agreeConverts {a b : Expr} (h : agree a b = .ok ()) {g t} (j : Judges e g t a) : Judges e g t b := by
  unfold agree at h
  split at h
  · rename_i eq; exact eq_of_beq eq ▸ j
  · exact convert j h

theorem weaveOneSound {r : Reading} {s s' : Weaving} {a : Entry} {es : List Entry} (g : Good r.free s)
    (h : Trusted r.free d (a::es)) (w : Placed d s.env r.hidden es (place r.fam s.images))
    (ok : weaveOne r s a = .ok s') :
    Good r.free s' ∧ Placed d s'.env r.hidden (a::es) (place r.fam s'.images) := by
  have sig : Signature s.env := g.trusted.signature g.base
  have fresh : Delta.Fresh es a.name := by cases h; assumption
  have ty : ∃ l, Judges {d with globals := es} [] a.binding.ty (.univ l) := by cases h; assumption
  have fill : ∀ {key} {b : Entry}, s.env.globals.find? (·.name == key) = some b →
      b.binding.mode = a.binding.mode → agree (expand s.table b.binding.ty) ((place r.fam s.images).act a.binding.ty) = .ok () →
      Placed d s.env r.hidden (a::es) (place r.fam ((a.name,expand s.table (.global b.name))::s.images)) := by
    intro key b found mode eq
    obtain ⟨j,rest⟩ := g.table.image b (List.mem_of_find?_eq_some found)
    rw [placeCons]
    have shape : ∀ t, expand s.table t = (place id s.table).act t := fun t => (SigMap.actTable _ t).symm
    rw [shape] at eq
    rw [shape,show (place id s.table).act (.global b.name) = (place id s.table).glob b.name by rw [SigMap.act]]
    exact .cons w fresh ty ⟨agreeConverts eq j,mode ▸ rest⟩
  unfold weaveOne at ok
  simp only at ok
  split at ok
  · contradiction
  rename_i okTy
  have okTy : avoids r.hidden a.binding.ty = true := by simpa using okTy
  obtain ⟨⟨u,tyJ⟩,body⟩ := w.body sig h okTy
  split at ok
  · rename_i t src
    split at ok
    · contradiction
    rename_i okT
    obtain ⟨tJ,tU⟩ := body t src (by simpa using okT)
    split at ok
    · contradiction
    split at ok
    · rename_i b found
      split at ok
      · contradiction
      rename_i eq
      split at ok
      · contradiction
      cases ok
      split at eq
      case isFalse => contradiction
      rename_i mode
      refine ⟨⟨g.closed,g.base,g.trusted,g.table⟩,?_⟩
      have name : b.name = a.name := by have := List.find?_some found; simpa using this
      obtain ⟨j,rest⟩ := Image.global (List.mem_of_find?_eq_some found)
      rw [eq_of_beq mode,name] at rest
      rw [name] at j
      rw [placeCons]
      exact .cons w fresh ty ⟨agreeConverts eq j,rest⟩
    · rename_i none_
      split at ok
      · contradiction
      rename_i stays
      cases ok
      have freshE : Delta.Fresh s.env.globals a.name := by
        intro b mem
        simpa using List.find?_eq_none.mp none_ b mem
      let a' : Entry := ⟨a.name,⟨a.binding.mode,(place r.fam s.images).act a.binding.ty⟩,.definition ((place r.fam s.images).act t)⟩
      have tr : Trusted r.free {s.env with globals := a'::s.env.globals} (a'::s.env.globals) := by
        have lift : ∀ {es}, Trusted r.free s.env es → Trusted r.free {s.env with globals := a'::s.env.globals} es := by
          intro es h
          induction h with
          | nil => exact .nil
          | cons _ f t d ih => exact .cons ih f t d
        refine .cons (lift g.trusted) freshE ⟨_,tyJ⟩ ?_
        intro b eq
        cases eq
        exact ⟨tJ,tU⟩
      have sig' := tr.signature (e := {s.env with globals := a'::s.env.globals}) g.base
      have im : Image {s.env with globals := a'::s.env.globals} a.binding.mode (.global a.name)
          ((place r.fam s.images).act a.binding.ty) := Image.global (b := a') (List.mem_cons_self ..)
      refine ⟨⟨List.forall_mem_cons.mpr ⟨⟨_,rfl⟩,g.closed⟩,g.base,tr,?_⟩,?_⟩
      · have old : Placed {s.env with globals := a'::s.env.globals} {s.env with globals := a'::s.env.globals}
            (fun _ => false) s.env.globals (place id s.table) := by
          have grown := g.table.grow sig'
          have move : ∀ {es θ}, Placed s.env {s.env with globals := a'::s.env.globals} (fun _ => false) es θ →
              Placed {s.env with globals := a'::s.env.globals} {s.env with globals := a'::s.env.globals} (fun _ => false) es θ := by
            intro es θ h
            induction h with
            | nil h => exact .nil h
            | cons _ f t i ih => exact .cons ih f t i
          exact move grown
        rw [placeCons]
        refine .cons old freshE ⟨_,tyJ⟩ ?_
        have still : (place id s.table).act a'.binding.ty = expand s.table a'.binding.ty := SigMap.actTable _ _
        by_cases c : (r.folded a.name || r.free a.name) = true
        · simp only [c,ite_true]
          simp only [c,ite_true] at stays
          obtain ⟨j,use⟩ := Image.global (e := {s.env with globals := a'::s.env.globals}) (b := a') (List.mem_cons_self ..)
          rw [still]
          exact ⟨agreeConverts stays j,use⟩
        · simp only [c]
          have no : r.free a.name = false := by revert c; cases r.free a.name <;> simp
          have twice : Trusted r.free s.env (a'::s.env.globals) := .cons g.trusted freshE ⟨_,tyJ⟩ (by
            intro b eq; cases eq; exact ⟨tJ,tU⟩)
          obtain ⟨j,use⟩ := (g.table.body sig twice (avoidsNone _)).2 _ rfl (avoidsNone _)
          obtain ⟨v,su,cap,dead⟩ := use no
          rw [← SigMap.actTable]
          exact Image.grow sig' ⟨j,v,fun _ => su,fun _ => cap,captureUpper cap,fun _ => dead⟩
      · rw [placeCons]
        exact .cons (w.grow sig') fresh ty im
  · rename_i src
    split at ok
    · contradiction
    split at ok
    · contradiction
    rename_i b found
    split at ok
    · contradiction
    rename_i mode
    split at ok
    · contradiction
    rename_i eq
    cases ok
    exact ⟨⟨g.closed,g.base,g.trusted,g.table⟩,fill found (by simpa using mode) eq⟩

/-- Only `env.globals` grows. -/
theorem weaveOneBase {r : Reading} {s s' : Weaving} {a : Entry} (ok : weaveOne r s a = .ok s') :
    ({s'.env with globals := []} : Env) = {s.env with globals := []} := by
  unfold weaveOne at ok
  simp only at ok
  repeat' split at ok
  all_goals first | contradiction | (cases ok; rfl) | simp at ok

theorem weaveAllSound {r : Reading} : ∀ {rest : List Entry} {s s' : Weaving} {es : List Entry}, Good r.free s →
    Trusted r.free d (rest.reverse++es) → Placed d s.env r.hidden es (place r.fam s.images) →
    weaveAll r rest s = .ok s' →
    Good r.free s' ∧ Placed d s'.env r.hidden (rest.reverse++es) (place r.fam s'.images)
  | [],s,s',es,g,_,w,ok => by cases ok; exact ⟨g,w⟩
  | a::rest,s,s',es,g,h,w,ok => by
    rw [weaveAll] at ok
    split at ok
    · rename_i t one
      simp only [List.reverse_cons,List.append_assoc,List.singleton_append] at h ⊢
      obtain ⟨g,w⟩ := weaveOneSound g (h.suffix _) w one
      exact weaveAllSound g h w ok
    · contradiction

theorem familiesSound {r : Reading} (base : ({d with globals := []} : Env).audit true = .ok ())
    (ok : familiesMatch r d e = true) : Families d e r.hidden r.fam := by
  have h : Families {d with globals := []} e r.hidden r.fam := by
    apply familiesOf base
    intro key f found
    have mem : ∃ b, (key,b,f) ∈ d.families := by
      unfold family at found
      split at found
      · rename_i b _ pair
        cases found
        obtain ⟨xs,ys,eq,_⟩ := List.lookup_eq_some_iff.mp pair
        exact ⟨b,by simp only at eq; rw [eq]; exact List.mem_append_right _ (List.mem_cons_self ..)⟩
      · contradiction
    obtain ⟨b,mem⟩ := mem
    have one := List.all_eq_true.mp (Bool.and_eq_true _ _ |>.mp ok).2 _ mem
    simp only at one
    split at one
    · contradiction
    · rename_i _ b' f' there
      simp only [Bool.and_eq_true,beq_iff_eq] at one
      refine ⟨f',?_,one.1,?_⟩
      · unfold family; rw [there]; rfl
      · have rows := one.2
        by_cases hid : r.hidden key = true
        · simp only [hid,ite_true] at rows ⊢; simpa using rows
        · simp only [hid] at rows ⊢; simpa using rows
  exact h

/-- Adding a checked part keeps everything in the environment typed, though
nothing in it is inferred again. -/
theorem weaveSound {r : Reading} {s s' : Weaving} (g : Good r.free s)
    (base : ({d with globals := []} : Env).audit true = .ok ()) (h : Trusted r.free d d.globals)
    (ok : weave r d s = .ok s') :
    Good r.free s' ∧ Placed d s'.env r.hidden d.globals (place r.fam s'.images) := by
  unfold weave at ok
  split at ok
  · rename_i fam
    have h : Trusted r.free d (d.globals.reverse.reverse++[]) := by simpa using h
    have out := weaveAllSound (es := []) (s := {s with images := []}) ⟨g.closed,g.base,g.trusted,g.table⟩ h (.nil (familiesSound base fam)) ok
    simpa using out
  · contradiction

theorem ownFamilies (base : ({e with globals := []} : Env).audit true = .ok ()) :
    Families e e (fun _ => false) id := by
  intro glob key f found
  exact sameFamilies (d := {e with globals := []}) base glob key f found

theorem goodStart {free} (base : ({e with globals := []} : Env).audit true = .ok ()) :
    Good free ⟨{e with globals := []},[],[]⟩ :=
  ⟨by simp,base,.nil,.nil (ownFamilies base)⟩

/-! What holds for the linked environment -/

theorem Trusted.unfold {free es} (base : ({e with globals := []} : Env).audit true = .ok ())
    (h : Trusted free e es) (all : ∀ a ∈ es, ∃ body, a.source = .definition body) :
    ∃ g, Morphism {e with globals := es} {e with globals := []} (fun _ => false) ⟨id,g⟩ ∧
      (∀ a ∈ es, ∀ key, Delta.Fresh es key → ∀ (η : SigMap) x,
        SigMap.act ⟨η.fam,fun k => if k = key then x else η.glob k⟩ a.binding.ty = η.act a.binding.ty) := by
  have sig := Yuta.Metatheory.signature (Env.auditScoped base)
  induction h with
  | nil => exact ⟨.global,Morphism.unit _,by simp⟩
  | @cons a es h fresh ty b ih =>
    obtain ⟨g,m,kept⟩ := ih (fun x mem => all x (List.mem_cons_of_mem _ mem))
    obtain ⟨body,src⟩ := all a (List.mem_cons_self ..)
    have j := m.typed sig (b body src).1 (avoidsNone _)
    obtain ⟨_,ty⟩ := ty
    refine ⟨fun k => if k = a.name then SigMap.act ⟨id,g⟩ body else g k,⟨?_,?_,?_⟩,?_⟩
    · intro key s
      simp only
      split
      · exact Delta.bound j s
      · exact m.closed key s
    · intro b mem
      rcases List.mem_cons.mp mem with rfl | mem
      · have := SigMap.unaffected ty fresh ⟨id,g⟩ (SigMap.act ⟨id,g⟩ body)
        rw [this]; simpa using j
      · have := kept b mem _ fresh ⟨id,g⟩ (SigMap.act ⟨id,g⟩ body)
        rw [this]; simpa [fresh b mem] using m.globals b mem
    · intro key f found
      exact ownFamilies base _ key f found
    · intro b mem key f η x
      have old := fun c m => f c (List.mem_cons_of_mem _ m)
      rcases List.mem_cons.mp mem with rfl | mem
      · exact SigMap.unaffected ty old η x
      · exact kept b mem key old η x

/-- A closed term of the linked environment terminates in a value of its type,
once its definitions are unfolded. -/
theorem Good.canonical {free} {s : Weaving} (g : Good free s) {t a} (j : Judges s.env [] t a) :
    ∃ τ : SigMap, Morphism s.env {s.env with globals := []} (fun _ => false) τ ∧
      ∃ b u, Canonical.Value {s.env with globals := []} (τ.act a) u ∧ ∀ n ≥ b, computeAt n (τ.act t) = .ok u := by
  obtain ⟨_,m,_⟩ := g.trusted.unfold g.base g.closed
  exact ⟨_,m,Morphism.canonical (e := {s.env with globals := []}) g.base m j (avoidsNone _)⟩

/-- No law of the linked environment proves a type without values. -/
theorem Good.consistent {free} {s : Weaving} (g : Good free s) {key ix t} {f : Family}
    (found : family s.env key = .ok f) (empty : f.rows = []) : ¬ Judges s.env [] t (.fam key ix) := by
  intro j
  obtain ⟨_,m,_⟩ := g.trusted.unfold g.base g.closed
  have k := m.typed (Yuta.Metatheory.signature (Env.auditScoped g.base)) j (avoidsNone _)
  simp only [SigMap.act,id_eq] at k
  exact uninhabited (d := {s.env with globals := []}) g.base found empty k

/-- The unfolded body in `table`, which is what runs, has the declared type. -/
theorem Good.runs {free} {s : Weaving} (g : Good free s) {b : Entry} (mem : b ∈ s.env.globals) :
    Image s.env b.binding.mode (expand s.table (.global b.name)) (expand s.table b.binding.ty) := by
  have h := g.table.image b mem
  have shape : ∀ t, expand s.table t = (place id s.table).act t := fun t => (SigMap.actTable _ t).symm
  rw [shape,shape,show (place id s.table).act (.global b.name) = (place id s.table).glob b.name by rw [SigMap.act]]
  exact h

/-! The check of one part -/

theorem surveyOneSound {free : String → Bool} {a : Entry} {out : Env} (h : Trusted free d d.globals)
    (ok : surveyOne free d a = .ok out) :
    out = {d with globals := a::d.globals} ∧ Trusted free d (a::d.globals) := by
  unfold surveyOne at ok
  split at ok
  · rename_i isFree
    split at ok
    · contradiction
    rename_i ext
    obtain ⟨fresh,ty,_⟩ := extendFacts ext
    split at ok
    · rename_i body src
      split at ok
      · contradiction
      rename_i p run
      split at ok
      · contradiction
      rename_i eq
      cases ok
      refine ⟨rfl,.cons h fresh ty fun b s => ?_⟩
      rw [src] at s; cases s
      exact ⟨convert (Yuta.Metatheory.sound d _ run) eq,fun no => by rw [isFree] at no; contradiction⟩
    · rename_i no
      cases ok
      exact ⟨rfl,.cons h fresh ty fun b s => (no b s).elim⟩
  · replace ok : d.extend a = .ok out := by
      revert ok
      repeat' split
      all_goals simp
    obtain ⟨fresh,ty,eq⟩ := extendFacts ok
    refine ⟨eq,.cons h fresh ty fun b s => ?_⟩
    obtain ⟨p,run,same,cap⟩ := extendUse ok s
    exact ⟨convert (Yuta.Metatheory.sound d _ run) same,fun _ => ⟨p.use,counts d _ run,cap⟩⟩

theorem surveyAllSound {free : String → Bool} : ∀ {rest : List Entry} {d out : Env}, Trusted free d d.globals →
    surveyAll free rest d = .ok out → Trusted free d (rest.reverse++d.globals)
  | [],d,out,h,_ => h
  | a::rest,d,out,h,ok => by
    rw [surveyAll] at ok
    split at ok
    · rename_i d' one
      obtain ⟨rfl,h⟩ := surveyOneSound h one
      have move : ∀ {es}, Trusted free d es → Trusted free {d with globals := a::d.globals} es := by
        intro es h
        induction h with
        | nil => exact .nil
        | cons _ f t d ih => exact .cons ih f t d
      have back : ∀ {es}, Trusted free {d with globals := a::d.globals} es → Trusted free d es := by
        intro es h
        induction h with
        | nil => exact .nil
        | cons _ f t d ih => exact .cons ih f t d
      have := back (surveyAllSound (d := {d with globals := a::d.globals}) (move h) ok)
      simpa using this
    · contradiction

theorem surveySound {free : String → Bool} (ok : survey free d = .ok ()) :
    ({d with globals := []} : Env).audit true = .ok () ∧ Trusted free d d.globals := by
  unfold survey at ok
  split at ok
  · contradiction
  rename_i base
  split at ok
  · contradiction
  rename_i all
  refine ⟨base,?_⟩
  have h := surveyAllSound (d := {d with globals := []}) .nil all
  simp only [List.reverse_reverse,List.append_nil] at h
  have move : ∀ {es}, Trusted free {d with globals := []} es → Trusted free d es := by
    intro es h
    induction h with
    | nil => exact .nil
    | cons _ f t d ih => exact .cons ih f t d
  exact move h

theorem Trusted.loosen {free more : String → Bool} (le : ∀ k, free k = true → more k = true) {es}
    (h : Trusted free d es) : Trusted more d es := by
  induction h with
  | nil => exact .nil
  | cons _ f t b ih =>
    refine .cons ih f t fun body src => ⟨(b body src).1,fun no => (b body src).2 ?_⟩
    cases c : free _ with
    | false => rfl
    | true => rw [le _ c] at no; contradiction

/-! What linking adds by itself -/

theorem Trusted.anywhere {free es} {d' : Env} (same : ({d with globals := es} : Env) = {d' with globals := es})
    (h : Trusted free d es) : Trusted free d' es := by
  induction h with
  | nil => exact .nil
  | @cons a es _ f t b ih =>
    have eq : ({d with globals := es} : Env) = {d' with globals := es} := by
      simp only [Env.mk.injEq] at same ⊢; exact same
    exact .cons (ih eq) f (eq ▸ t) (eq ▸ b)

/-- `free` may grow while linking goes on. -/
theorem Good.loosen {free more : String → Bool} (le : ∀ k, free k = true → more k = true) {s : Weaving}
    (g : Good free s) : Good more s := ⟨g.closed,g.base,g.trusted.loosen le,g.table⟩

theorem widenMorphism {e' : Env} (fam : ∀ key f, family e key = .ok f → family e' key = .ok f) (es : List Entry) :
    Morphism {e with globals := es} {e' with globals := es} (fun _ => false) {} := by
  have base := Morphism.unit {e with globals := es}
  refine ⟨base.closed,?_,?_⟩
  · intro b mem
    obtain ⟨i,lt,h⟩ := List.getElem_of_mem mem
    rw [SigMap.actId]
    exact .global (i := i) (List.mem_zipIdx_iff_getElem?.mpr (by simp [← h])) rfl
  · intro key f found
    obtain ⟨g,here,rest⟩ := base.families key f found
    exact ⟨g,fam _ _ here,rest⟩

theorem widenFlow {e' : Env} (es : List Entry) (g : Ctx) :
    Flow {e with globals := es} {e' with globals := es} {} g id := by
  have eq : SigMap.binder {} = id := by funext x; simp [SigMap.binder,SigMap.actId]
  refine ⟨Yuta.Typing.idLinear,fun _ _ _ => rfl,?_,?_⟩
  · intro b i mem _
    simpa [eq] using Spends.global (d := {e' with globals := es}) (g := g) mem rfl
  · intro u cap
    rw [eq,List.map_id]; exact cap

theorem Trusted.widen {free} {e' : Env} (fam : ∀ key f, family e key = .ok f → family e' key = .ok f)
    (base : ({e' with globals := []} : Env).audit true = .ok ()) {es} (h : Trusted free e es) : Trusted free e' es := by
  have id := SigMap.actId
  induction h with
  | nil => exact .nil
  | @cons a es _ fresh ty body ih =>
    have sig := ih.signature base
    have m := widenMorphism fam es
    obtain ⟨u,ty⟩ := ty
    refine .cons ih fresh ⟨u,by simpa [id,SigMap.act] using m.typed sig ty (avoidsNone _)⟩ fun b src => ?_
    obtain ⟨j,use⟩ := body b src
    refine ⟨by simpa [id] using m.typed sig j (avoidsNone _),fun no => ?_⟩
    obtain ⟨v,s,cap⟩ := use no
    exact ⟨v,by simpa [id] using m.spends sig s (avoidsNone _) (widenFlow es []) (captureUpper cap.1),cap⟩

theorem Image.widen {e' : Env} (fam : ∀ key f, family e key = .ok f → family e' key = .ok f)
    (sig : Signature {e' with globals := e.globals}) {m x t} (h : Image e m x t) :
    Image {e' with globals := e.globals} m x t := by
  have id := SigMap.actId
  have w := widenMorphism (e' := e') fam e.globals
  obtain ⟨j,v,use,cap,up,run⟩ := h
  exact ⟨by simpa [id] using w.typed sig j (avoidsNone _),v,
    fun c => by simpa [id] using w.spends sig (use c) (avoidsNone _) (widenFlow e.globals []) up,cap,up,run⟩

theorem Placed.widen {e' : Env} (fam : ∀ key f, family e key = .ok f → family e' key = .ok f)
    (base : ({e' with globals := []} : Env).audit true = .ok ())
    (sig : Signature {e' with globals := e.globals}) {free es ds} (t : Trusted free e es)
    (w : Placed e e (fun _ => false) es (place _root_.id ds)) :
    Placed {e' with globals := e.globals} {e' with globals := e.globals} (fun _ => false) es (place _root_.id ds) := by
  have all : ∀ {es θ}, Trusted free e es → θ.fam = _root_.id → Placed e e (fun _ => false) es θ →
      Placed {e' with globals := e.globals} {e' with globals := e.globals} (fun _ => false) es θ := by
    intro es θ t eq w
    induction w with
    | nil _ => cases eq; exact .nil (ownFamilies (e := {e' with globals := e.globals}) base)
    | @cons es θ a x _ fresh ty im ih =>
      cases t with
      | cons t _ _ _ =>
        have new := t.widen fam base
        obtain ⟨u,ty⟩ := ty
        exact .cons (ih t eq) fresh
          ⟨u,by simpa [SigMap.actId,SigMap.act] using (widenMorphism fam es).typed (new.signature base) ty (avoidsNone _)⟩
          (im.widen fam sig)
  exact all t rfl w

theorem widenSound {free} {s s' : Weaving} (g : Good free s) (ok : widen d s = .ok s') : Good free s' := by
  unfold Yuta.Metatheory.widen at ok
  split at ok
  case isFalse => contradiction
  rename_i kept
  split at ok
  · contradiction
  rename_i base
  cases ok
  have fam : ∀ key f, family s.env key = .ok f → family d key = .ok f := by
    intro key f found
    unfold family at found
    split at found
    · rename_i b _ pair
      cases found
      obtain ⟨xs,ys,eq,_⟩ := List.lookup_eq_some_iff.mp pair
      have one := List.all_eq_true.mp (Bool.and_eq_true _ _ |>.mp kept).2 (key,b,f) (by rw [eq]; simp)
      simp only at one
      split at one
      · contradiction
      · rename_i there
        have same := eq_of_beq one
        subst same
        unfold family; rw [there]; rfl
    · contradiction
  have t := g.trusted.widen fam base
  refine ⟨g.closed,base,?_,g.table.widen fam base (t.signature base) g.trusted⟩
  exact t.anywhere (d := d) (d' := {d with globals := s.env.globals}) (es := s.env.globals) rfl

theorem ownPlaced {free} (base : ({e with globals := []} : Env).audit true = .ok ()) :
    ∀ {es}, Trusted free e es → (∀ b ∈ es, b ∈ e.globals) → Placed e e (fun _ => false) es (place id [])
  | [],_,_ => .nil (ownFamilies base)
  | a::es,.cons h fresh ty _,sub => by
    have eq : place id [] = ⟨(place id []).fam,fun k => if k = a.name then .global a.name else (place id []).glob k⟩ := by
      simp only [place,SigMap.mk.injEq,true_and]
      funext k; split
      · next h => subst h; rfl
      · rfl
    rw [eq]
    refine .cons (ownPlaced base h fun b mem => sub b (List.mem_cons_of_mem _ mem)) fresh ty ?_
    have id : (place id []).act a.binding.ty = a.binding.ty := SigMap.actId _
    rw [id]
    exact Image.global (sub a (List.mem_cons_self ..))

theorem adoptSound {r : Reading} {s s' : Weaving} {a : Entry} (g : Good r.free s) (ok : adopt r s a = .ok s') :
    Good r.free s' := by
  unfold adopt at ok
  split at ok
  · contradiction
  rename_i one
  obtain ⟨_,h⟩ := surveyOneSound g.trusted one
  exact (weaveOneSound (r := {r with fam := id, hidden := fun _ => false}) (s := {s with images := []})
    ⟨g.closed,g.base,g.trusted,g.table⟩ h (ownPlaced g.base g.trusted fun _ mem => mem) ok).1

theorem adoptAllSound {r : Reading} : ∀ {as : List Entry} {s s' : Weaving}, Good r.free s →
    adoptAll r as s = .ok s' → Good r.free s'
  | [],_,_,g,ok => by cases ok; exact g
  | a::as,s,s',g,ok => by
    rw [adoptAll] at ok
    split at ok
    · rename_i one
      exact adoptAllSound (adoptSound g one) ok
    · contradiction

/-! Filling one hole -/

/-- Declarations that differ only in what they hold say the same to others. -/
def Alike (xs ys : List Entry) : Prop := xs.map (fun a => (a.name,a.binding)) = ys.map (fun a => (a.name,a.binding))

theorem Alike.find {xs ys : List Entry} (h : Alike xs ys) {a : Entry} {i : Nat} (mem : (a,i) ∈ xs.zipIdx) :
    ∃ b, (b,i) ∈ ys.zipIdx ∧ b.name = a.name ∧ b.binding = a.binding := by
  have at_ := List.mem_zipIdx_iff_getElem?.mp mem
  have eq := congrArg (fun l => l[i]?) h
  simp only [List.getElem?_map] at eq
  rw [at_] at eq
  obtain ⟨b,hb,pair⟩ := Option.map_eq_some_iff.mp eq.symm
  simp only [Prod.mk.injEq] at pair
  exact ⟨b,List.mem_zipIdx_iff_getElem?.mpr hb,pair⟩

theorem Alike.morphism {xs ys : List Entry} (h : Alike xs ys) :
    Morphism {d with globals := xs} {d with globals := ys} (fun _ => false) {} := by
  have base := Morphism.unit {d with globals := xs}
  refine ⟨base.closed,?_,base.families⟩
  intro a mem
  obtain ⟨i,lt,eq⟩ := List.getElem_of_mem mem
  obtain ⟨b,there,name,binding⟩ := h.find (a := a) (i := i) (List.mem_zipIdx_iff_getElem?.mpr (by simp [← eq]))
  rw [SigMap.actId,← binding]
  exact .global there name

theorem Alike.resources {xs ys : List Entry} (h : Alike xs ys) (g : Ctx) :
    resources {d with globals := xs} g = resources {d with globals := ys} g := by
  have := congrArg (List.map Prod.snd) h
  simpa [Yuta.Term.resources,Function.comp_def] using this

theorem Alike.flow {xs ys : List Entry} (h : Alike xs ys) :
    Flow {d with globals := xs} {d with globals := ys} {} [] id := by
  refine ⟨Yuta.Typing.idLinear,fun _ _ _ => rfl,?_,?_⟩
  · intro a i mem _
    obtain ⟨b,there,name,_⟩ := h.find mem
    exact .global there name
  · intro u cap
    exact h.resources (d := d) [] ▸ cap

theorem Alike.fresh {xs ys : List Entry} (h : Alike xs ys) {key} (f : Delta.Fresh xs key) : Delta.Fresh ys key := by
  intro b mem
  obtain ⟨i,lt,eq⟩ := List.getElem_of_mem mem
  obtain ⟨a,there,name,_⟩ := Alike.find h.symm (a := b) (i := i) (List.mem_zipIdx_iff_getElem?.mpr (by simp [← eq]))
  rw [← name]
  exact f a (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp there))

/-- The newer declarations need no second look. -/
theorem fillInSound {free : String → Bool} {key x} (base : ({d with globals := []} : Env).audit true = .ok ()) :
    ∀ {es out}, Trusted free d es → fillIn free d key x es = .ok out → Trusted free d out ∧ Alike es out
  | [],_,_,ok => by contradiction
  | a::es,out,h,ok => by
    rw [fillIn] at ok
    split at ok
    · split at ok
      · contradiction
      split at ok
      · contradiction
      rename_i one
      cases ok
      have old := h.suffix [a]
      obtain ⟨_,t⟩ := surveyOneSound (d := {d with globals := es}) (old.anywhere (d := d) (d' := {d with globals := es}) (es := es) rfl) one
      exact ⟨t.anywhere (d := {d with globals := es}) (d' := d) (es := _::es) rfl,rfl⟩
    · split at ok
      · contradiction
      rename_i es' deep
      cases ok
      cases h with
      | cons h f t b =>
        obtain ⟨h',like⟩ := fillInSound base h deep
        have sig : Signature {d with globals := es'} := h'.signature base
        have m := like.morphism (d := d)
        refine ⟨.cons h' (like.fresh f) ?_ ?_,by simp only [Alike,List.map_cons]; rw [like]⟩
        · obtain ⟨s,j⟩ := t
          exact ⟨s,by simpa [SigMap.actId,SigMap.act] using m.typed sig j (avoidsNone _)⟩
        · intro body src
          obtain ⟨j,use⟩ := b body src
          refine ⟨by simpa [SigMap.actId] using m.typed sig j (avoidsNone _),fun no => ?_⟩
          obtain ⟨v,s,cap,dead⟩ := use no
          exact ⟨v,by simpa [SigMap.actId] using m.spends sig s (avoidsNone _) like.flow (captureUpper cap),
            like.flow.capture v cap,like.resources (d := d) [] ▸ dead⟩

theorem fillOneSound {free : String → Bool} {key x} {out : Env}
    (base : ({d with globals := []} : Env).audit true = .ok ()) (h : Trusted free d d.globals)
    (ok : fillOne free d key x = .ok out) :
    ({out with globals := []} : Env).audit true = .ok () ∧ Trusted free out out.globals ∧ Alike d.globals out.globals := by
  unfold fillOne at ok
  split at ok
  · contradiction
  rename_i deep
  cases ok
  obtain ⟨t,like⟩ := fillInSound base h deep
  rename_i es
  exact ⟨base,t.anywhere (d := d) (d' := {d with globals := es}) (es := es) rfl,like⟩

#print axioms fillOneSound
#print axioms weaveSound
#print axioms widenSound
#print axioms adoptAllSound
#print axioms Good.canonical
#print axioms Good.consistent
#print axioms Good.runs
#print axioms surveySound
end Yuta.Metatheory
