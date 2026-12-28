import research.PrinciplesRulesLink

/-! A finite sufficient test for the original unrestricted Link.sys. -/
namespace Yuta.Foundation.PublicSame.KernelTest
open Surface UK2
open OneContext (Fams Log)
open Link

abbrev Cache := Std.HashMap String Expr
def setCache (x : Kernel) (c : Cache) := {x with open_ := c}
def strip (x : Kernel) := setCache x {}

private theorem fold {A : Type} (c : Cache) (f : Kernel → A → Kernel)
    (step : ∀ k a, f (setCache k c) a = setCache (f k a) c)
    (xs : List A) (k : Kernel) :
    setCache (xs.foldl f k) c = xs.foldl f (setCache k c) := by
  induction xs generalizing k with
  | nil => rfl
  | cons a xs ih => rw [List.foldl_cons,List.foldl_cons,step,ih]

private theorem liftLink {x y z : Kernel} (c d : Cache) (r : Request)
    (h : joinK r x y = some z) :
    joinK r (setCache x c) (setCache y d) = some (setCache z c) := by
  unfold joinK Kernel.link at *
  obtain ⟨u,p,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨l,q,h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  refine Option.bind_eq_some_iff.mpr ⟨u,p,Option.bind_eq_some_iff.mpr ⟨l,q,?_⟩⟩
  apply congrArg some
  symm
  apply fold
  rintro k ⟨key,i⟩
  dsimp only
  by_cases h : k.level.contains (r.rename key) = true
  · rw [ite_eq_left h, ite_eq_left (show (setCache k c).level.contains (r.rename key) = true from h)]
  · rw [ite_eq_right h, ite_eq_right (show ¬ (setCache k c).level.contains (r.rename key) = true from h)]
    rfl

private theorem forward {x y : Kernel} (h : strip x = strip y) :
    Forward sys (fun p q => strip p = strip q) x y := by
  intro a z e
  have eq : y = setCache x y.open_ := by
    exact (congrArg (fun k => setCache k y.open_) h.symm : setCache (strip y) y.open_ = _)
  rw [eq]
  cases a with
  | left r p => exact ⟨_,liftLink (x := x) (y := p) y.open_ p.open_ r e,rfl⟩
  | right r p => exact ⟨_,liftLink (x := p) (y := x) p.open_ y.open_ r e,rfl⟩

theorem cacheStable : Stable sys (fun x y => strip x = strip y) where
  see := by
    intro x y h
    change read (strip x) = read (strip y)
    rw [h]
  go := forward
  back := by
    intro x y h a z e
    obtain ⟨w,p,q⟩ := forward h.symm a z e
    exact ⟨w,p,q.symm⟩

private theorem logs {D E : Fams} (p : Log D) (q : Log E)
    (h : Four.record p = Four.record q) : (⟨D,p⟩ : Sigma Log) = ⟨E,q⟩ := by
  induction p generalizing E with
  | nil => cases q <;> simp [Four.record] at *
  | push old f need ok ih =>
    cases q with
    | nil => simp [Four.record] at h
    | push prev g req _ =>
      obtain ⟨a,b⟩ := List.cons.inj h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj a
      obtain ⟨e,v⟩ := Sigma.mk.inj (ih prev b)
      cases e
      cases v
      rfl

private abbrev Bucket (V : Type) := Std.DHashMap.Internal.AssocList String (fun _ => V)
variable {V W : Type}

private def write (f : V → W) : Bucket V → List (String × W)
  | .nil => []
  | .cons k v t => (k,f v)::write f t

private def restore (g : W → V) : List (String × W) → Bucket V
  | [] => .nil
  | (k,w)::t => .cons k (g w) (restore g t)

private def raw (f : V → W) (m : Std.HashMap String V) :=
  (m.inner.inner.size,m.inner.inner.buckets.toList.map (write f))

private theorem faithful (f : V → W) (g : W → V) (inv : ∀ v, g (f v) = v)
    {m n : Std.HashMap String V} (h : raw f m = raw f n) : m = n := by
  have back : restore g ∘ write f = id := by
    funext b
    simp only [Function.comp_apply,id]
    induction b <;> simp [write,restore, *]
  obtain ⟨s,b⟩ := Prod.mk.inj h
  have eq := congrArg (List.map (restore g)) b
  simp only [List.map_map,back,List.map_id,Array.toList_inj] at eq
  rcases m with ⟨⟨⟨_,_⟩,_⟩⟩
  rcases n with ⟨⟨⟨_,_⟩,_⟩⟩
  dsimp only at s eq
  cases s
  cases eq
  rfl

private def need (a : Needs) := (a.name,a.args,a.types)
private def body (b : OneContext.Body) := (b.term,b.closed)
private def cell (c : OneContext.Cell) := (c.depth,body c.value.get,body c.type.get)
private theorem thunks {a b : Thunk OneContext.Body} (e : body a.get = body b.get) : a = b := by
  apply Thunk.ext
  generalize a.get = u, b.get = v at *
  cases u; cases v
  simp [body] at e
  obtain ⟨rfl,rfl⟩ := e
  rfl

private theorem cells {a b : List OneContext.Cell} (e : a.map cell = b.map cell) : a = b := by
  induction a generalizing b with
  | nil => simpa using e.symm
  | cons x xs ih =>
    cases b with
    | nil => simp at e
    | cons y ys =>
      obtain ⟨h,t⟩ := List.cons.inj e
      cases x; cases y
      simp only [cell,Prod.mk.injEq] at h
      obtain ⟨rfl,f,g⟩ := h
      cases thunks f
      cases thunks g
      rw [ih t]

private def known (k : Kernel) := (k.module.known.depth,k.module.known.cells.map cell)
def signature (k : Kernel) :=
  (known k,Four.code k,raw id k.level,raw id k.bodies,raw need k.needs)

def check (x y : Kernel) : Bool := signature x == signature y

theorem sound {x y : Kernel} (h : check x y = true) : Same sys x y := by
  have eq : signature x = signature y := eq_of_beq h
  obtain ⟨u,eq'⟩ := Prod.mk.inj eq
  obtain ⟨depth,cs⟩ := Prod.mk.inj u
  have vals := cells cs
  obtain ⟨c,t⟩ := Prod.mk.inj eq'
  obtain ⟨l,t⟩ := Prod.mk.inj t
  obtain ⟨b,n⟩ := Prod.mk.inj t
  have level := faithful id id (fun _ => rfl) l
  have bodies := faithful id id (fun _ => rfl) b
  have needs := faithful need (fun a => ⟨a.1,a.2.1,a.2.2⟩) (fun _ => rfl) n
  have items := (Prod.mk.inj (Four.code_faithful c)).2
  obtain ⟨d,p⟩ := Sigma.mk.inj (logs x.log y.log (Prod.mk.inj c).1)
  refine ⟨_,cacheStable,?_⟩
  rcases x with ⟨_,_,⟨_,_,ex,_,⟨_,_,_,_,_⟩⟩,_,_,_,_⟩
  rcases y with ⟨_,_,⟨_,_,ey,_,⟨_,_,_,_,_⟩⟩,_,_,_,_⟩
  dsimp only at d p items level bodies needs depth vals
  cases d
  cases p
  cases items
  cases ex
  cases ey
  cases depth
  cases vals
  cases level
  cases bodies
  cases needs
  rfl
end Yuta.Foundation.PublicSame.KernelTest
