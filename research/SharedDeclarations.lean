import research.SignatureWeaving
import research.SharingEvidence
import research.MorphismDemand

/-! Permission to copy, after linking. `weaveSound` does not speak of it. Here
the evidence is followed through the same morphism: `weaveShares`. -/
namespace Yuta.Metatheory
open Yuta.Term

variable {data : List String} {θ : SigMap} {d e : List String}

/-! Linking keeps the evidence -/

structure Declared (data : List String) (a : Entry) : Prop where
  binding : Share data a.binding
  type : Evident data a.binding.ty
  body : ∀ t, a.source = .definition t → Evident data t

/-- Every declaration has its evidence, folded or unfolded. -/
structure Lawful (s : Weaving) : Prop where
  globals : ∀ a ∈ s.env.globals, Declared s.env.data a
  table : ∀ k, Evident s.env.data ((place id s.table).glob k)

def Pictured (r : Reading) (s : Weaving) : Prop := ∀ k, Evident s.env.data ((place r.fam s.images).glob k)

theorem globCons {φ : String → String} {ds : Delta.Table} {x : Expr} {key} (h : ∀ k, Evident data ((place φ ds).glob k))
    (new : Evident data x) : ∀ k, Evident data ((place φ ((key,x)::ds)).glob k) := by
  intro k
  rw [placeCons]
  simp only
  split
  · exact new
  · exact h k

theorem Placed.closed {d e : Env} {abs es θ} (w : Placed d e abs es θ) : θ.Closed := by
  obtain ⟨_,f,_⟩ := w.filled
  exact f.morphism.closed

theorem weaveOneData {r : Reading} {s s' : Weaving} {a : Entry} (ok : weaveOne r s a = .ok s') :
    s'.env.data = s.env.data := by
  have := weaveOneBase ok
  simp only [Env.mk.injEq] at this
  exact this.2.2

theorem weaveAllData {r : Reading} : ∀ {rest : List Entry} {s s' : Weaving},
    weaveAll r rest s = .ok s' → s'.env.data = s.env.data
  | [],_,_,ok => by cases ok; rfl
  | a::rest,s,s',ok => by
    rw [weaveAll] at ok
    split at ok
    · rename_i one
      exact (weaveAllData ok).trans (weaveOneData one)
    · contradiction

theorem weaveOneShares {r : Reading} {s s' : Weaving} {a : Entry} (cl : (place r.fam s.images).Closed)
    (tab : (place id s.table).Closed) (keep : ∀ k, d.contains k = true → s.env.data.contains (r.fam k) = true)
    (h : Declared d a) (l : Lawful s) (im : Pictured r s) (ok : weaveOne r s a = .ok s') :
    Lawful s' ∧ Pictured r s' := by
  have unfold_ : ∀ {t}, Evident s.env.data t → Evident s.env.data (expand s.table t) := by
    intro t h
    rw [← SigMap.actTable]
    exact h.move tab (fun _ h => h) l.table
  have ty := h.type.move cl keep im
  have bind : Share s.env.data ⟨a.binding.mode,(place r.fam s.images).act a.binding.ty⟩ := h.binding.move cl keep
  unfold weaveOne at ok
  simp only at ok
  split at ok
  · contradiction
  split at ok
  · rename_i t src
    have body := (h.body t src).move cl keep im
    split at ok
    · contradiction
    split at ok
    · contradiction
    split at ok
    · split at ok
      · contradiction
      split at ok
      · contradiction
      cases ok
      exact ⟨⟨l.globals,l.table⟩,globCons im .global⟩
    · split at ok
      · contradiction
      cases ok
      refine ⟨⟨List.forall_mem_cons.mpr ⟨⟨bind,ty,fun _ eq => by cases eq; exact body⟩,l.globals⟩,?_⟩,globCons im .global⟩
      refine globCons l.table ?_
      split
      · exact .global
      · exact unfold_ body
  · split at ok
    · contradiction
    split at ok
    · contradiction
    split at ok
    · contradiction
    split at ok
    · contradiction
    cases ok
    exact ⟨⟨l.globals,l.table⟩,globCons im (unfold_ .global)⟩

theorem weaveAllShares {d : Env} {r : Reading} : ∀ {rest : List Entry} {s s' : Weaving} {es : List Entry}, Good r.free s →
    Trusted r.free d (rest.reverse++es) → Placed d s.env r.hidden es (place r.fam s.images) →
    (∀ k, d.data.contains k = true → s.env.data.contains (r.fam k) = true) →
    (∀ a ∈ rest, Declared d.data a) → Lawful s → Pictured r s →
    weaveAll r rest s = .ok s' → Lawful s' ∧ Pictured r s'
  | [],s,s',es,_,_,_,_,_,l,im,ok => by cases ok; exact ⟨l,im⟩
  | a::rest,s,s',es,g,h,w,keep,all,l,im,ok => by
    rw [weaveAll] at ok
    split at ok
    · rename_i t one
      simp only [List.reverse_cons,List.append_assoc,List.singleton_append] at h
      obtain ⟨g',w'⟩ := weaveOneSound g (h.suffix _) w one
      obtain ⟨l,im⟩ := weaveOneShares w.closed g.table.closed keep (all a (List.mem_cons_self ..)) l im one
      exact weaveAllShares g' h w' (weaveOneData one ▸ keep) (fun b m => all b (List.mem_cons_of_mem _ m)) l im ok
    · contradiction

theorem weaveMarks {d : Env} {r : Reading} {s s' : Weaving} (g : Good r.free s)
    (base : ({d with globals := []} : Env).audit true = .ok ()) (h : Trusted r.free d d.globals)
    (all : ∀ a ∈ d.globals, Declared d.data a) (l : Lawful s) (ok : weave r d s = .ok s') :
    Lawful s' ∧ Pictured r s' ∧ ∀ k, d.data.contains k = true → s'.env.data.contains (r.fam k) = true := by
  unfold weave at ok
  split at ok
  · rename_i fam
    have h : Trusted r.free d (d.globals.reverse.reverse++[]) := by simpa using h
    have keep := List.all_eq_true.mp (Bool.and_eq_true _ _ |>.mp fam).1
    have keep : ∀ k, d.data.contains k = true → s.env.data.contains (r.fam k) = true := fun k m => keep k (by simpa using m)
    obtain ⟨x,y⟩ := weaveAllShares (es := []) (s := {s with images := []}) ⟨g.closed,g.base,g.trusted,g.table⟩ h
      (.nil (familiesSound base fam)) keep (by simpa using all) ⟨l.globals,l.table⟩ (fun _ => .global) ok
    exact ⟨x,y,weaveAllData ok ▸ keep⟩
  · contradiction

/-- After linking, every binder that may be copied still has a type that may be
shared: in the declarations, and in the unfolded terms that run. -/
theorem weaveShares {d : Env} {r : Reading} {s s' : Weaving} (g : Good r.free s)
    (base : ({d with globals := []} : Env).audit true = .ok ()) (h : Trusted r.free d d.globals)
    (all : ∀ a ∈ d.globals, Declared d.data a) (l : Lawful s) (ok : weave r d s = .ok s') : Lawful s' :=
  (weaveMarks g base h all l ok).1

/-! The check of one part, and what linking adds by itself -/

theorem extendDeclared {d out : Env} {a : Entry} (ok : d.extend a = .ok out) : Declared d.data a := by
  cases src : a.source with
  | definition body =>
    unfold Env.extend at ok
    simp only [src] at ok
    split at ok
    · contradiction
    simp only [bindOK,discardOK] at ok
    obtain ⟨_,ty,_,_,_,v,_,run,_⟩ := ok
    exact ⟨validated v,inferEvident d _ ty,fun t eq => by rw [src] at eq; cases eq; exact inferEvident d _ run⟩
  | _ =>
    unfold Env.extend at ok
    simp only [src] at ok
    split at ok
    · contradiction
    simp only [bindOK,discardOK] at ok
    obtain ⟨_,ty,_,_,_,v,_⟩ := ok
    exact ⟨validated v,inferEvident d _ ty,fun t eq => by rw [src] at eq; cases eq⟩

theorem surveyOneShares {free : String → Bool} {d out : Env} {a : Entry} (ok : surveyOne free d a = .ok out) :
    Declared d.data a := by
  unfold surveyOne at ok
  split at ok
  · split at ok
    · contradiction
    rename_i ext
    have h := extendDeclared ext
    split at ok
    · rename_i body src
      split at ok
      · contradiction
      rename_i run
      exact ⟨h.binding,h.type,fun t eq => by rw [src] at eq; cases eq; exact inferEvident d _ run⟩
    · rename_i no
      exact ⟨h.binding,h.type,fun t eq => (no t eq).elim⟩
  · apply extendDeclared (out := out)
    revert ok
    repeat' split
    all_goals simp

theorem surveyAllShares {free : String → Bool} : ∀ {rest : List Entry} {d out : Env}, Trusted free d d.globals →
    surveyAll free rest d = .ok out → ∀ a ∈ rest, Declared d.data a
  | [],_,_,_,_ => by simp
  | a::rest,d,out,h,ok => by
    rw [surveyAll] at ok
    split at ok
    · rename_i one
      obtain ⟨rfl,h⟩ := surveyOneSound h one
      exact List.forall_mem_cons.mpr ⟨surveyOneShares one,
        surveyAllShares (d := {d with globals := a::d.globals}) (h.anywhere (d := d) (d' := {d with globals := a::d.globals}) (es := a::d.globals) rfl) ok⟩
    · contradiction

theorem surveyShares {free : String → Bool} {d : Env} (ok : survey free d = .ok ()) :
    ∀ a ∈ d.globals, Declared d.data a := by
  unfold survey at ok
  split at ok
  · contradiction
  split at ok
  · contradiction
  rename_i all
  simpa using surveyAllShares (d := {d with globals := []}) .nil all

theorem widenShares {d : Env} {s s' : Weaving} (l : Lawful s) (ok : widen d s = .ok s') : Lawful s' := by
  unfold Yuta.Metatheory.widen at ok
  split at ok
  case isFalse => contradiction
  rename_i kept
  split at ok
  · contradiction
  cases ok
  have keep : ∀ k, s.env.data.contains k = true → d.data.contains (SigMap.fam {} k) = true :=
    fun k m => List.all_eq_true.mp (Bool.and_eq_true _ _ |>.mp kept).1 k (by simpa using m)
  have cl := (Morphism.unit d).closed
  have move : ∀ {t}, Evident s.env.data t → Evident d.data t := by
    intro t h
    simpa [SigMap.actId] using h.move cl keep (fun _ => .global)
  exact ⟨fun a mem => by
    have h := l.globals a mem
    exact ⟨by simpa [SigMap.binder,SigMap.actId] using h.binding.move cl keep,move h.type,fun t eq => move (h.body t eq)⟩,
    fun k => move (l.table k)⟩

theorem adoptShares {r : Reading} {s s' : Weaving} {a : Entry} (g : Good r.free s) (l : Lawful s)
    (ok : adopt r s a = .ok s') : Lawful s' := by
  unfold adopt at ok
  split at ok
  · contradiction
  rename_i one
  exact (weaveOneShares (r := {r with fam := id, hidden := fun _ => false}) (s := {s with images := []})
    (ownPlaced g.base g.trusted fun _ m => m).closed g.table.closed (fun _ h => h) (surveyOneShares one)
    ⟨l.globals,l.table⟩ (fun _ => .global) ok).1

theorem adoptAllShares {r : Reading} : ∀ {as : List Entry} {s s' : Weaving}, Good r.free s → Lawful s →
    adoptAll r as s = .ok s' → Lawful s'
  | [],_,_,_,l,ok => by cases ok; exact l
  | a::as,s,s',g,l,ok => by
    rw [adoptAll] at ok
    split at ok
    · rename_i one
      exact adoptAllShares (adoptSound g one) (adoptShares g l one) ok
    · contradiction

/-- The checker's own test then passes whenever it returns. -/
theorem Share.validates {b : Binder} (h : Share data b) {v} (run : compute b.ty = .ok v) :
    b.validate data = .ok () := by
  have grow : ∀ {t u}, Par t u → shareShape data t = true → shareShape data u = true := by
    intro t u p
    induction p using Par.rec (motive_2 := fun _ _ _ => True) with
    | sigma _ _ a c =>
      intro h
      simp only [shareShape,Bool.and_eq_true,Bool.or_eq_true] at h ⊢
      exact ⟨h.1.imp_right a,h.2.imp_right c⟩
    | pi _ _ _ _ => rename_i k _ _ _ _ _; cases k <;> first | exact fun _ => rfl | exact fun h => nomatch h
    | fam | univ => simp [shareShape]
    | nil | cons => trivial
    | _ => intro h; simp [shareShape] at h
  have stays : ∀ {t u}, Star t u → shareShape data t = true → shareShape data u = true := by
    intro t u p
    induction p with
    | refl => exact _root_.id
    | cons p _ ih => exact fun h => ih (grow p h)
  unfold Binder.validate
  split
  · rename_i on
    obtain ⟨u,p,s⟩ := h on
    obtain ⟨w,l,r⟩ := confluence p (Compute.star run)
    have fixed : ∀ {t u}, Star t u → Compute.settled t = true → t = u := by
      intro t u p n
      induction p with
      | refl => rfl
      | cons q _ ih => cases Compute.stable q n; exact ih n
    cases fixed r (Compute.correct run).2
    simp only [run,Bind.bind,Except.bind,stays l s,ite_true]
    rfl
  · rfl

#print axioms weaveShares
#print axioms Share.validates
#print axioms surveyShares
#print axioms widenShares
#print axioms adoptAllShares
end Yuta.Metatheory
