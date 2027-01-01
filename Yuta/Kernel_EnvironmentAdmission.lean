import Yuta.Kernel_Admission
import Yuta.Kernel_ValidEnvironment

open Yuta.Typing (MayShare TypesWith Listed Head Normal)
open Yuta.Typing.Ordered (asSig)

namespace Yuta.Decision.Total
open Yuta.Term Yuta.Metatheory
open YutaUsage (Fits)

theorem opaqueDenied :
    ¬ MayShare (TypesWith Listed (asSig {})) (Shareable []) [Binder.index (.univ 0)] ⟨.reuse,.var 0⟩ := by
  intro h
  simp only [MayShare] at h
  split at h
  · obtain ⟨n,⟨_,_,r,_⟩,shape⟩ := h
    have e := Compute.starSettled r (by rw [Compute.settled])
    subst n; simp [Shareable] at shape
  · rename_i ne
    exact ne (by decide)

#print axioms opaqueDenied

def Allow (d : Env) (g : Ctx) (live : Bool) : Expr → Rule Uses
  | .univ _ => yields Yuta.Metatheory.zero
  | .var i => require (g[i]?.isSome = true) (yields (delta i))
  | .global k =>
    found (d.globals.zipIdx.find? (fun z => z.1.name == k)) >>>= fun z =>
    yields (delta (g.length+z.2))
  | .pi _ b a e =>
    require (MayShare (TypesWith Listed (asSig d)) (Shareable d.data) g ⟨b,a⟩) <|
    Allow d g false a >>>= fun _ => Allow d (⟨b,a⟩::g) false e >>>= fun _ => yields Yuta.Metatheory.zero
  | .sigma b c a e =>
    require (MayShare (TypesWith Listed (asSig d)) (Shareable d.data) g ⟨b,a⟩) <|
    require (MayShare (TypesWith Listed (asSig d)) (Shareable d.data) (⟨b,a⟩::g) ⟨c,e⟩) <|
    Allow d g false a >>>= fun _ => Allow d (⟨b,a⟩::g) false e >>>= fun _ => yields Yuta.Metatheory.zero
  | .lam k b a t =>
    require (MayShare (TypesWith Listed (asSig d)) (Shareable d.data) g ⟨b,a⟩) <|
    Allow d g false a >>>= fun _ => Allow d (⟨b,a⟩::g) live t >>>= fun u =>
    require (Yuta.Admission.Demand.closure live (Capture (resources d g)) k b u) (yields (tail u))
  | .app f x =>
    viaPi (Head (TypesWith Listed (asSig d)) g f) fun b =>
    Allow d g live f >>>= fun u => Allow d g (live && b.consumes) x >>>= fun v =>
    yields (plus u (plus (times b.weight v) Yuta.Metatheory.zero))
  | .pack s x y =>
    viaPair (Normal (TypesWith Listed (asSig d)) g s) fun b c _ _ =>
    Allow d g false s >>>= fun _ =>
    Allow d g (live && b.consumes) x >>>= fun u =>
    Allow d g (live && c.consumes) y >>>= fun v =>
    yields (plus (times b.weight u) (plus (times c.weight v) Yuta.Metatheory.zero))
  | .split x m t =>
    viaPair (Head (TypesWith Listed (asSig d)) g x) fun b c a e =>
    Allow d g live x >>>= fun u =>
    Allow d (.index (.sigma b c a e)::g) false m >>>= fun _ =>
    Allow d (⟨c,e⟩::⟨b,a⟩::g) live t >>>= fun v =>
    require (live = true → Fits b (v 1) ∧ Fits c (v 0)) (yields (plus u (tail (tail v))))
  | .fam k xs =>
    found (family d k).toOption >>>= fun f =>
    actual false (f.indices.map fun _ => .index) xs (fun x _ b => Allow d g b x) >>>= fun _ =>
    yields Yuta.Metatheory.zero
  | .intro k i xs =>
    found (family d k).toOption >>>= fun f => found f.rows[i]? >>>= fun r =>
    actual live ((r.fields.map (Field.binding k)).map Binder.mode) xs (fun x _ b => Allow d g b x)
  | .elim k p m bs x =>
    found (family d k).toOption >>>= fun f =>
    require (p.length = f.rows.length ∧ bs.length = f.rows.length) <|
    Allow d g false m >>>= fun _ => Allow d g live x >>>= fun u =>
    arms k m live f.rows.zipIdx p bs (fun y _ b => Allow d g b y) >>>= fun plans =>
    yields (plus u (charge plans))
termination_by t => sizeOf t
decreasing_by
  all_goals first | decreasing_tactic | (have := List.sizeOf_lt_of_mem (by assumption); simp_wf; omega)

def FrameOK (d : Env) : Ctx → Prop
  | [] => True
  | b::g => FrameOK d g ∧ MayShare (TypesWith Listed (asSig d)) (Shareable d.data) g b ∧ ∃ u, Allow d g false b.ty u

/-- Local obligations and demand, shared by single and batch admission. -/
def Factor (d : Env) (g : Ctx) (a t : Expr) : Rule Uses :=
  fun u => Formed d g ∧ TypeOf d g a ∧ TypesWith Listed (asSig d) g t a ∧
    FrameOK d g ∧ (∃ v, Allow d g false a v) ∧ Allow d g true t u

def RequestOK (d : Env) (q : Request) (t : Expr) :=
  ∃ u, Factor d q.ctx q.expected t u ∧ InBudget (resources d q.ctx) u

def Admits (d : Env) (q : Request) (t : Expr) :=
  ValidEnv d ∧ RequestOK d q t

variable {d : Env} {g : Ctx}

theorem armsSpend {k m rs p xs ps}
    (a : arms k m true rs p xs (fun x _ b => Allow d g b x) ps)
    (ih : ∀ x ∈ xs, ∀ u, Allow d g true x u → Spends d g x u) :
    Alternatives d g k (rs.zip (p.zip xs)) (bills ps) := by
  induction rs generalizing p xs ps with
  | nil =>
    cases p <;> cases xs <;> try exact False.elim a
    change [] = ps at a; subst ps; exact .empty
  | cons z rs rec =>
    obtain ⟨r,i⟩ := z
    cases p <;> cases xs <;> try exact False.elim a
    rw [arms] at a
    obtain ⟨s,h,u,j,w,t,e⟩ := a
    unfold yields at e; subst ps
    exact .branch (Yuta.Typing.Ordered.scopeZero.mp (fromSome h)) (ih _ (by simp) _ j) (rec t fun y hy => ih _ (by simp [hy]))

theorem spends {g t u} (p : Allow d g true t u) : Spends d g t u := by
  cases t <;> rw [Allow] at p
  case univ => unfold yields at p; subst u; exact .univ
  case var =>
    obtain ⟨a,e⟩ := p
    unfold yields at e; subst u
    exact .var (Option.isSome_iff_exists.mp a).choose_spec
  case global =>
    obtain ⟨⟨a,i⟩,h,e⟩ := p
    unfold yields at e; subst u
    unfold found at h
    have name := List.find?_some h
    exact .global (List.mem_of_find?_eq_some h) (eq_of_beq name)
  case pi =>
    obtain ⟨_,_,_,_,_,e⟩ := p
    unfold yields at e; subst u; exact .pi
  case sigma =>
    obtain ⟨_,_,_,_,_,_,e⟩ := p
    unfold yields at e; subst u; exact .sigma
  case fam =>
    obtain ⟨_,_,_,_,e⟩ := p
    unfold yields at e; subst u; exact .fam
  case lam =>
    obtain ⟨_,_,_,_,j,h,e⟩ := p
    unfold yields at e; subst u
    exact .lam (spends j) (h rfl).1 (h rfl).2
  case app =>
    obtain ⟨_,_,_,_,⟨_,j,_⟩,_,f,_,x,e⟩ := viaPi_inv p
    unfold yields at e; subst u
    exact .app j (.refl _) (spends f) (.cons (fun c => spends (by simpa [c] using x)) .nil)
  case pack =>
    obtain ⟨_,_,_,_,⟨_,_,r,_⟩,_,_,_,x,_,y,e⟩ := viaPair_inv p
    unfold yields at e; subst u
    exact .pack r.join (.cons (fun c => spends (by simpa [c] using x))
      (.cons (fun c => spends (by simpa [c] using y)) .nil))
  case split =>
    obtain ⟨_,_,_,_,⟨_,j,_⟩,_,x,_,_,_,t,z,e⟩ := viaPair_inv p
    unfold yields at e; subst u
    exact .split j (.refl _) (spends x) (spends t) (z rfl).1 (z rfl).2
  case intro =>
    obtain ⟨_,h,_,r,a⟩ := p
    exact .intro (Yuta.Typing.Ordered.found (fromSome h)) r
      (actual.fold (go := fun x b => Allow d g b x) a (Spends d g) (Actuals d g)
        .nil (fun h rest => .cons h rest) (fun _ _ _ s => spends s))
  case elim =>
    obtain ⟨_,h,⟨l,r⟩,_,_,_,x,_,a,e⟩ := p
    unfold yields at e; subst u
    exact .elim (Yuta.Typing.Ordered.found (fromSome h)) l r (spends x) (armsSpend a fun _ _ _ s => spends s) (chargeBill _)
termination_by sizeOf t
decreasing_by
  all_goals first | decreasing_tactic | (have := List.sizeOf_lt_of_mem (by assumption); simp_wf; omega)

theorem consequences {q t} (h : Admits d q t) :
    TypesWith Listed (asSig d) q.ctx t q.expected ∧ ∃ u, Spends d q.ctx t u ∧ InBudget (resources d q.ctx) u := by
  obtain ⟨_,u,⟨_,_,j,_,_,a⟩,b⟩ := h
  exact ⟨j,u,spends a,b⟩

#print axioms consequences
end Yuta.Decision.Total

namespace Yuta.Decision.Total
open Yuta.Term Yuta.Metatheory

theorem captureDenied (a : Expr) :
    ¬ Allow {} [⟨lin,a⟩] true (.lam .many .index (.univ 0) (.var 1)) u := by
  intro h
  rw [Allow] at h
  obtain ⟨_,_,_,_,v,b,_⟩ := h
  rw [Allow] at v
  obtain ⟨_,e⟩ := v
  unfold yields at e
  have c := Capture.iff_fin.mp ((b rfl).2 rfl) ⟨0,by simp [resources]⟩
  rw [← e] at c
  rcases c with h|h <;> contradiction

#print axioms captureDenied
end Yuta.Decision.Total
