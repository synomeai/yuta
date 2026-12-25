import research.UK2.Bridge
import research.UK35.Reuse
import YutaRun.Layout

namespace UK35.Bridge
open UK2 UK3
open YutaLang.Rows (Key)
open YutaRun.Direct (Tag row)
open YutaRun.Direct.Elim (unpack unpackNode collect)

-- Direct.fieldsTy binds every field linearly. Closed sums recover the
-- precise field Key from their envelope rather than the selector alone.
def fieldOf : YutaRun.Direct.Field × Key → Field
  | (.child,_) => .child lin []
  | (.param,x) => .stored ⟨lin,UK2.Bridge.ty x⟩

def image (k : Key) (j : Tag k.root.decl) (ks : List Key) : Row :=
  ⟨((row k.root.decl j).zip ks).map fieldOf,[]⟩

structure Aligned (f : Family) (k : Key) (j : Tag k.root.decl) where
  keys : List Key
  source : k.fields j = .ok keys
  width : keys.length = (row k.root.decl j).length
  target : f.rows[j.val]? = some (image k j keys)

structure Layout (d : Env) (registry : List Key) (k : Key) where
  exactKey : registry.find? (·.label == k.label) = some k
  decl : Family
  found : family d k.label = .ok decl
  -- Rows has closed instantiations and no dependent indices. Reject
  -- indexed entries on this path instead of silently dropping indices.
  closed : decl.indices = []
  tags : decl.rows.length = k.root.decl.shape.rows.length
  aligned : (j : Tag k.root.decl) → Aligned decl k j

def align (f : Family) (k : Key) (j : Tag k.root.decl) : E (Aligned f k j) := do
  match h : k.fields j with
  | .error e => throw e
  | .ok ks =>
    if w : ks.length = (row k.root.decl j).length then
      if t : f.rows[j.val]? = some (image k j ks) then return ⟨ks,h,w,t⟩
    throw "constructor layout mismatch"

def verifyLayout (d : Env) (registry : List Key) (k : Key) : E (Layout d registry k) := do
  if e : registry.find? (·.label == k.label) = some k then
    match h : family d k.label with
    | .error err => throw err
    | .ok f =>
      if ix : f.indices = [] then
        if n : f.rows.length = k.root.decl.shape.rows.length then
          return ⟨e,f,h,ix,n,← collect (B := Aligned f k) (align f k)⟩
      throw "unexpected indices or tag count"
  throw "wrong source key"

theorem Layout.injective {d registry a b} (x : Layout d registry a)
    (y : Layout d registry b) (same : a.label = b.label) : a = b := by
  have h := x.exactKey
  rw [same,y.exactKey] at h
  exact Option.some.inj h.symm

private theorem keepFields (name : String) (fs : List (YutaRun.Direct.Field × Key))
    (xs : List Expr) (len : xs.length = fs.length) :
    Observation.args name (fs.map fieldOf) xs = xs := by
  induction fs generalizing xs with
  | nil => cases xs <;> simp_all [Observation.args,UK25.retained]
  | cons a as ih =>
    cases xs with
    | nil => simp at len
    | cons x xs =>
      change UK25.visible ((fieldOf a).binding name).mode x ++
        Observation.args name (as.map fieldOf) xs = x::xs
      rw [ih xs (by simpa using len)]
      rcases a with ⟨s,k⟩
      cases s <;> rfl

-- For corresponding children, the product selector and the logical
-- projection expose the same tag and field sequence. No byte equality
-- between Scott closures and VM blocks is assumed.
theorem Layout.constructor {d registry k} (l : Layout d registry k)
    (j : Tag k.root.decl) (vs : List YutaRun.Value) (xs : List Expr)
    (go : Expr → E UK25.View) (h : vs.length = (row k.root.decl j).length)
    (g : xs.length = vs.length) :
    unpack k.root.decl (YutaRun.Direct.node k.root.decl j vs) = .ok (j,vs) ∧
    Observation.node d go k.label j.val xs =
      (do return UK25.View.node k.label j.val (← xs.mapM go)) := by
  refine ⟨unpackNode j vs h,?_⟩
  have width := (l.aligned j).width
  have size : xs.length = ((row k.root.decl j).zip (l.aligned j).keys).length := by
    simp [width,g,h]
  have kept := keepFields k.label _ xs size
  unfold Observation.node
  rw [l.found]
  simp only [Bind.bind,Except.bind,(l.aligned j).target,image,List.length_map,
    ← size,beq_self_eq_true,ite_true]
  unfold Observation.args at kept
  rw [kept]

-- The slot used by each branch is the newest value of that field:
-- a retained value, or a recursive result above the erased original.
def positions (prev : List Expr) : List Bool → List Expr
  | [] => prev
  | b :: bs => positions (prev.map (lift (if b then 2 else 1)) ++ [.var 0]) bs

theorem growPositions {id m s fs bits out} (h : grow id m s fs bits = .ok out) :
    out.slots = positions s.slots bits := by
  induction fs generalizing s bits with
  | nil => cases bits <;> simp_all [grow,positions]
  | cons a fs ih =>
    cases bits with
    | nil => simp [grow] at h
    | cons b bs =>
      cases b with
      | false => rw [grow] at h; have hw := ih h; exact hw
      | true =>
        cases a with
        | stored => simp [grow] at h
        | child => rw [grow] at h; have hw := ih h; exact hw

theorem branchPositions {id r bits m out} (h : branchScope id r bits m = .ok out) :
    out.slots = positions [] bits := by
  simp only [branchScope,buildScope,bindOK] at h
  obtain ⟨s,hs,h⟩ := h
  split at h
  · cases h; exact growPositions hs
  · contradiction

#print axioms Layout.injective
#print axioms Layout.constructor
#print axioms branchPositions
end UK35.Bridge
