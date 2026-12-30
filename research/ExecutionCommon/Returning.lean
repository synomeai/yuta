import Lifetime

/-! Spend a bounded number of ordinary kernel steps on the returned value.
No traversal of instructions or computation of sets of dependencies. -/
namespace Arena.Returning
open UK2 UK3 OneContext Yuta.Memory Yuta.Memory.Model Arena.Pop

abbrev CutAt (t : Expr) := {e : Expr // Star t e}

-- Do not substitute across a potentially shared runtime binding.
-- A fieldless iota introduces no arguments or recursive calls.
def allowed : Expr → Bool
  | .app (.lam _ m _ _) _ => m != reuse
  | .split (.pack (.sigma m n ..) _ _) _ _ => m != reuse && n != reuse
  | .elim _ _ _ _ (.intro _ _ []) => true
  | _ => false

def fields (go : (t : Expr) → CutAt t) :
    (xs : List Expr) → {ys : List Expr // Compute.Stars xs ys}
  | [] => ⟨[],.nil⟩
  | x::xs =>
    let y := go x
    let ys := fields go xs
    ⟨y.val::ys.val,.cons y.property ys.property⟩

-- Fuel is a depth bound. At zero simply emit the unreduced program.
def reduce : Nat → (t : Expr) → CutAt t
  | 0,t => ⟨t,.refl⟩
  | n+1,.pack a x y =>
    let l := reduce n x
    let r := reduce n y
    ⟨.pack a l.val r.val,Compute.starPack .refl l.property r.property⟩
  | n+1,.intro k i xs =>
    let ys := fields (reduce n) xs
    ⟨.intro k i ys.val,ys.property.under (.intro k i) (fun h => .intro h)⟩
  | n+1,t =>
    if allowed t then
      match h : UK2.step t with
      | some e =>
        let z := reduce n e
        ⟨z.val,.cons (headRed h).par z.property⟩
      | none => ⟨t,.refl⟩
    else ⟨t,.refl⟩

-- These redexes remain intact at any depth, including when a reuse
-- parameter is in fact used just once.
theorem keepArgument {k a t x} (n : Nat) :
    (reduce n (.app (.lam k reuse a t) x)).val = .app (.lam k reuse a t) x := by
  cases n <;> simp [reduce,allowed]

theorem keepFields {a b m l x y motive body} (n : Nat) (guard : m = reuse ∨ l = reuse) :
    let t := Expr.split (.pack (.sigma m l a b) x y) motive body
    (reduce n t).val = t := by
  rcases guard with rfl | rfl <;> cases n <;> simp [reduce,allowed]

def compile (d : Surface.Kernel) (t ty : Expr) (depth : Nat) : Option Program :=
  if depth = 0 then Direct.compile d t ty else
  if whole : d.module.items.all (·.body.isSome) then
    if ok : d.accepts t ty then
      let z := reduce depth (Generate.Entry d t)
      some (Direct.compileAt ok (List.all_eq_true.mp whole) z.val z.property)
    else none
  else none

def execute (d : Surface.Kernel) (t ty : Expr) (fuel : Nat) (depth := 4) :
    Option (Store × Value) := do
  let p ← compile d t ty depth
  evaluateWith (Live.retire d.fams.sig) p fuel

theorem zero (d : Surface.Kernel) (t ty : Expr) (fuel : Nat) :
    execute d t ty fuel 0 = Conserve.execute d t ty fuel := rfl

theorem accepted (d : Surface.Kernel) (t ty : Expr) (depth : Nat) :
    (compile d t ty depth).isSome ↔ Whole d.module.items ∧ d.accepts t ty = true := by
  unfold compile
  split
  · rw [Direct.compile_eq,Option.isSome_map,Generate.accepted]
  split
  · rename_i whole
    have w := List.all_eq_true.mp whole
    split <;> simp_all [Whole]
  · rename_i no
    simp [Whole,← List.all_eq_true,no]

theorem prepared {d t ty depth p} (hit : compile d t ty depth = some p) :
    ∃ tr, Prepared d t ty tr ∧ tr.lower.program = p := by
  unfold compile at hit
  split at hit
  · rw [Direct.compile_eq,Option.map_eq_some_iff] at hit
    obtain ⟨r,gen,rfl⟩ := hit
    exact ⟨r,Arena.prepared gen,rfl⟩
  split at hit
  · rename_i all
    split at hit
    · rename_i ok
      cases hit
      let z := reduce depth (Generate.Entry d t)
      have w := List.all_eq_true.mp all
      let r := Generate.deriveAt ok w z.val z.property
      obtain ⟨u,_,paid⟩ := r.property
      exact ⟨r.val,⟨w,ok,z.val,u,z.property,paid⟩,(Direct.at_eq ok w z.val z.property).symm⟩
    · contradiction
  · contradiction


theorem conserved {d t ty depth p} (hit : compile d t ty depth = some p) :
    ∃ a v b f, SoundBook d.fams.sig b ∧
      Path (shareAt d.fams.sig b.ty) p.blocks (start p) ⟨a,[⟨linear,v⟩],[]⟩ ∧
      Conserve.Conserved p a (shareAt d.fams.sig b.ty) f := by
  obtain ⟨_,gen,rfl⟩ := prepared hit
  obtain ⟨a,v,_,b,f,book,_,_,run,h⟩ := Conserve.checked gen
  exact ⟨a,v,b,f,book,run,h⟩

theorem success {d t ty n depth store v} (hit : execute d t ty n depth = some (store,v)) :
    Conserve.Scoped store v ∧ ∃ p w nf, compile d t ty depth = some p ∧
      Live.ResultOf d.fams.sig p store v w ∧
      Star (Generate.Entry d t) w ∧ Star w nf ∧
      (∃ k, ∀ m ≥ k, UK2.computeAt m (Generate.Entry d t) = .ok nf) := by
  unfold execute at hit
  cases h : compile d t ty depth with
  | none => simp [h] at hit
  | some p =>
    simp only [h] at hit
    obtain ⟨r,gen,rfl⟩ := prepared h
    obtain ⟨scope,w,nf,rest⟩ := Conserve.successFrom gen hit
    exact ⟨scope,_,w,nf,rfl,rest⟩

theorem terminates (d : Surface.Kernel) (t ty : Expr) (depth : Nat) :
    (∃ s v n, ∀ m ≥ n, execute d t ty m depth = some (s,v)) ↔
      Whole d.module.items ∧ d.accepts t ty = true := by
  rw [← accepted d t ty depth]
  unfold execute
  cases h : compile d t ty depth with
  | none =>
    constructor
    · rintro ⟨s,v,n,all⟩
      exact (by simpa using all n (Nat.le_refl _))
    · intro h; contradiction
  | some p =>
    obtain ⟨_,gen,rfl⟩ := prepared h
    obtain ⟨s,v,_,_,⟨n,done⟩,_⟩ := Live.checked gen
    exact ⟨fun _ => rfl,fun _ => ⟨s,v,n,done⟩⟩

-- A pair of nullary data constructors uses exactly three logical cells.
-- Neither the label nor the signature has to be known to this theorem.
def twoLeaves (k : String) (l r : Nat) : Program :=
  ⟨[.intro k r [],.intro k l [],.pack linear linear],[]⟩

theorem three (sig : Param.Sig) (k : String) (l r : Nat) :
    evaluateWith (Live.retire sig) (twoLeaves k l r) 4 =
    some (⟨3,[(2,.pair,[⟨linear,.ptr 1⟩,⟨linear,.ptr 0⟩]),
      (1,.node k l,[]),(0,.node k r,[])]⟩,.ptr 2) := by rfl

#print axioms three
#print axioms conserved
#print axioms success
#print axioms terminates
end Arena.Returning
