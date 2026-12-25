import research.M1.Validity

namespace M1.Total
open UK2 UK3
open YutaUsage (Mode Fits)
-- A rule relates its inputs to an output. No decision procedure in this layer.
abbrev Rule (α : Type) := α → Prop
def yields {α : Type} (x : α) : Rule α := fun y => x = y
def reject {α : Type} : Rule α := fun _ => False
def thenR {α β : Type} (p : Rule α) (q : α → Rule β) : Rule β :=
  fun y => ∃ x, p x ∧ q x y
def require {α : Type} (p : Prop) (q : Rule α) : Rule α := fun x => p ∧ q x
def found {α : Type} (a : Option α) : Rule α := fun x => a = some x
infixr:55 " >>>= " => thenR

def Normal (d : Env) (g : Ctx) (a : Expr) : Rule Expr := fun n =>
  Formed d g ∧ TypeOf d g a ∧ Star a n ∧ StableForm n
def Head (d : Env) (g : Ctx) (t : Expr) : Rule Expr := fun n =>
  Formed d g ∧ Judges d g t n ∧ StableForm n

def MayShare (d : Env) (g : Ctx) (b : Binder) : Prop :=
  if b.mode == .pass .reuse || b.mode == .pass .ghostReuse then
    ∃ n, Normal d g b.ty n ∧ Shareable d.data n
  else True

def FreeCapture (frame : Ctx) (u : Uses) :=
  ∀ i : Fin frame.length, (frame.get i).mode.weight.get 0 = .many ∨ (u i.val).get 0 = 0

def LambdaOK (d : Env) (g : Ctx) (live : Bool) (k : YutaUsage.Calls) (b : Mode) (u : Uses) :=
  live = true → Fits b (u 0) ∧ (k = .many → FreeCapture (resources d g) (tail u))

abbrev Plans := List (List Mode × Info)
abbrev ChildRules (xs : List Expr) := ∀ x, x ∈ xs → Bool → Rule Uses

def actual (live : Bool) : List Mode → (xs : List Expr) → ChildRules xs → Rule Uses
  | [], [], _ => yields UK3.zero
  | b::bs,x::xs,go =>
    go x (by simp) (live && b.consumes) >>>= fun u =>
    actual live bs xs (fun y h => go y (List.mem_cons_of_mem _ h)) >>>= fun v =>
    yields (plus (times b.weight u) v)
  | _,_,_ => reject

def arms (k : String) (m : Expr) (live : Bool) :
    List (Row × Nat) → Routes → (xs : List Expr) → ChildRules xs → Rule Plans
  | [],[],[],_ => yields []
  | (r,_)::rs,bits::p,x::xs,go =>
    found (branchScope k r bits m).toOption >>>= fun s =>
    go x (by simp) live >>>= fun u =>
    arms k m live rs p xs (fun y h => go y (List.mem_cons_of_mem _ h)) >>>= fun rest =>
    yields ((s.recursive,⟨.univ 0,u⟩)::rest)
  | _,_,_,_ => reject

def viaPi (p : Rule Expr) (q : Mode → Rule Uses) : Rule Uses :=
  p >>>= fun | .pi _ b _ _ => q b | _ => reject
def viaPair (p : Rule Expr) (q : Mode → Mode → Expr → Expr → Rule Uses) : Rule Uses :=
  p >>>= fun | .sigma b c a e => q b c a e | _ => reject

def Allow (d : Env) (g : Ctx) (live : Bool) : Expr → Rule Uses
  | .univ _ => yields UK3.zero
  | .var i => require (g[i]?.isSome = true) (yields (delta i))
  | .global k =>
    found (d.globals.zipIdx.find? (fun z => z.1.name == k)) >>>= fun z =>
    yields (delta (g.length+z.2))
  | .pi _ b a e =>
    require (MayShare d g ⟨b,a⟩) <|
    Allow d g false a >>>= fun _ => Allow d (⟨b,a⟩::g) false e >>>= fun _ => yields UK3.zero
  | .sigma b c a e =>
    require (MayShare d g ⟨b,a⟩) <| require (MayShare d (⟨b,a⟩::g) ⟨c,e⟩) <|
    Allow d g false a >>>= fun _ => Allow d (⟨b,a⟩::g) false e >>>= fun _ => yields UK3.zero
  | .lam k b a t =>
    require (MayShare d g ⟨b,a⟩) <|
    Allow d g false a >>>= fun _ => Allow d (⟨b,a⟩::g) live t >>>= fun u =>
    require (LambdaOK d g live k b u) (yields (tail u))
  | .app f x =>
    viaPi (Head d g f) fun b =>
    Allow d g live f >>>= fun u => Allow d g (live && b.consumes) x >>>= fun v =>
    yields (plus u (plus (times b.weight v) UK3.zero))
  | .pack s x y =>
    viaPair (Normal d g s) fun b c _ _ =>
    Allow d g false s >>>= fun _ =>
    Allow d g (live && b.consumes) x >>>= fun u =>
    Allow d g (live && c.consumes) y >>>= fun v =>
    yields (plus (times b.weight u) (plus (times c.weight v) UK3.zero))
  | .split x m t =>
    viaPair (Head d g x) fun b c a e =>
    Allow d g live x >>>= fun u =>
    Allow d (.index (.sigma b c a e)::g) false m >>>= fun _ =>
    Allow d (⟨c,e⟩::⟨b,a⟩::g) live t >>>= fun v =>
    require (live = true → Fits b (v 1) ∧ Fits c (v 0)) (yields (plus u (tail (tail v))))
  | .fam k xs =>
    found (family d k).toOption >>>= fun f =>
    actual false (f.indices.map fun _ => .index) xs (fun x _ b => Allow d g b x) >>>= fun _ =>
    yields UK3.zero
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
  | b::g => FrameOK d g ∧ MayShare d g b ∧ ∃ u, Allow d g false b.ty u

-- One set of local obligations. A caller either records the demand
-- for composition or checks it against the whole frame immediately.
def Output (d : Env) (g : Ctx) (a t : Expr) (close : Rule Uses → Prop) :=
  Formed d g ∧ TypeOf d g a ∧ Judges d g t a ∧ FrameOK d g ∧
  (∃ v, Allow d g false a v) ∧ close (Allow d g true t)

def Factor (d : Env) (g : Ctx) (a t : Expr) : Rule Uses :=
  fun u => Output d g a t (fun r => r u)

def RequestOK (d : Env) (q : Request) (t : Expr) :=
  Output d q.ctx q.expected t fun r => ∃ u, r u ∧ InBudget (resources d q.ctx) u

theorem request_factor (d : Env) (q : Request) (t : Expr) :
    RequestOK d q t ↔ ∃ u, Factor d q.ctx q.expected t u ∧ InBudget (resources d q.ctx) u := by
  constructor
  · rintro ⟨f,a,j,h,e,u,p,b⟩; exact ⟨u,⟨f,a,j,h,e,p⟩,b⟩
  · rintro ⟨u,⟨f,a,j,h,e,p⟩,b⟩; exact ⟨f,a,j,h,e,u,p,b⟩

def Admits (d : Env) (q : Request) (t : Expr) :=
  ValidEnv d ∧ RequestOK d q t


variable {d : Env} {g : Ctx}

theorem fromSome {α : Type} {a : E α} {x} (e : found a.toOption x) : a = .ok x := by
  cases a with
  | error => contradiction
  | ok => exact congrArg Except.ok (Option.some.inj e)

theorem captureOf {frame u} (h : FreeCapture frame u) : Capture frame u := by
  intro i b e
  obtain ⟨hi,rfl⟩ := List.getElem?_eq_some_iff.mp e
  exact h ⟨i,hi⟩

theorem actualSpends {bs xs v}
    (p : actual true bs xs (fun x _ b => Allow d g b x) v)
    (ih : ∀ x ∈ xs, ∀ u, Allow d g true x u → Spends d g x u) : Actuals d g bs xs v := by
  induction bs generalizing xs v with
  | nil =>
    cases xs with
    | nil => rw [actual,yields] at p; subst v; exact .nil
    | cons => exact False.elim p
  | cons b bs rec =>
    cases xs with
    | nil => exact False.elim p
    | cons x xs =>
      rw [actual] at p
      obtain ⟨u,h,w,t,e⟩ := p
      unfold yields at e; subst v
      exact .cons (fun c => ih _ (by simp) _ (by simpa [c] using h))
        (rec t fun y hy => ih y (by simp [hy]))

theorem armsSpend {k m rs p xs ps plans}
    (a : arms k m true rs p xs (fun x _ b => Allow d g b x) ps)
    (ih : ∀ x ∈ xs, ∀ u, Allow d g true x u → Spends d g x u) (sub : ps ⊆ plans) :
    Alternatives d g k (rs.zip (p.zip xs)) (charge plans) := by
  induction rs generalizing p xs ps with
  | nil => exact .empty
  | cons z rs rec =>
    obtain ⟨r,i⟩ := z
    cases p with
    | nil => cases xs <;> exact .empty
    | cons bits p =>
      cases xs with
      | nil => exact .empty
      | cons x xs =>
        rw [arms] at a
        obtain ⟨s,h,u,j,w,t,e⟩ := a
        unfold yields at e; subst ps
        exact .branch (fromSome h) (ih _ (by simp) _ j)
          (fun i c => (captureCost (sub (List.mem_cons_self ..)) i c).2)
          (rec t (fun y hy => ih _ (by simp [hy])) (fun _ mem => sub (List.mem_cons_of_mem _ mem)))

theorem viaPi_inv {p q v} (h : viaPi p q v) :
    ∃ k b a e, p (.pi k b a e) ∧ q b v := by
  obtain ⟨t,j,r⟩ := h
  cases t <;> first | contradiction | exact ⟨_,_,_,_,j,r⟩

theorem viaPair_inv {p q v} (h : viaPair p q v) :
    ∃ b c a e, p (.sigma b c a e) ∧ q b c a e v := by
  obtain ⟨t,j,r⟩ := h
  cases t <;> first | contradiction | exact ⟨_,_,_,_,j,r⟩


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
    exact .lam (spends j) (h rfl).1 (fun c => captureOf ((h rfl).2 c))
  case app =>
    obtain ⟨_,_,_,_,⟨_,j,_⟩,_,f,_,x,e⟩ := viaPi_inv p
    unfold yields at e; subst u
    exact .app j .refl (spends f) (.cons (fun c => spends (by simpa [c] using x)) .nil)
  case pack =>
    obtain ⟨_,_,_,_,⟨_,_,r,_⟩,_,_,_,x,_,y,e⟩ := viaPair_inv p
    unfold yields at e; subst u
    exact .pack (.joined r.join) (.cons (fun c => spends (by simpa [c] using x))
      (.cons (fun c => spends (by simpa [c] using y)) .nil))
  case split =>
    obtain ⟨_,_,_,_,⟨_,j,_⟩,_,x,_,_,_,t,z,e⟩ := viaPair_inv p
    unfold yields at e; subst u
    exact .split j .refl (spends x) (spends t) (z rfl).1 (z rfl).2
  case intro =>
    obtain ⟨_,h,_,r,a⟩ := p
    exact .intro (fromSome h) r (actualSpends a (fun _ _ _ s => spends s))
  case elim =>
    obtain ⟨_,h,⟨l,r⟩,_,_,_,x,_,a,e⟩ := p
    unfold yields at e; subst u
    exact .elim (fromSome h) l r (spends x) (armsSpend a (fun _ _ _ s => spends s) (by simp))
termination_by sizeOf t
decreasing_by
  all_goals first | decreasing_tactic | (have := List.sizeOf_lt_of_mem (by assumption); simp_wf; omega)

theorem consequences {q t} (h : Admits d q t) :
    Judges d q.ctx t q.expected ∧ ∃ u, Spends d q.ctx t u ∧ InBudget (resources d q.ctx) u := by
  obtain ⟨_,_,_,j,_,_,u,a,b⟩ := h
  exact ⟨j,u,spends a,b⟩

#print axioms consequences
end M1.Total

namespace M1.Total
open UK2 UK3

theorem opaqueDenied :
    ¬ MayShare {} [Binder.index (.univ 0)] ⟨.pass .reuse,.var 0⟩ := by
  intro h
  simp only [MayShare] at h
  split at h
  · obtain ⟨n,⟨_,_,r,_⟩,shape⟩ := h
    have e := Compute.starSettled r (by rw [Compute.settled])
    subst n; simp [Shareable] at shape
  · rename_i ne
    exact ne (by decide)

theorem captureDenied (a : Expr) :
    ¬ Allow {} [⟨lin,a⟩] true (.lam .many .index (.univ 0) (.var 1)) u := by
  intro h
  rw [Allow] at h
  obtain ⟨_,_,_,_,v,b,_⟩ := h
  rw [Allow] at v
  obtain ⟨_,e⟩ := v
  unfold yields at e
  have c := (b rfl).2 rfl ⟨0,by simp [resources]⟩
  rw [← e] at c
  rcases c with h|h <;> contradiction

#print axioms opaqueDenied
#print axioms captureDenied
end M1.Total
