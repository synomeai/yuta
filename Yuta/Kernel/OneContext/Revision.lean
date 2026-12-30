import Yuta.Kernel.OneContext.Tables

/-! The stable input is a checked open module, not a previous implementation.
An edit supplies bodies at its holes. A saved link is a checkpoint: bodies in
the prefix are already checked, and declarations in the open suffix already
have derivations. Only newly supplied bodies enter the checker. -/
namespace OneContext
open UK2 UK3 Param
variable {D : Fams} {base : List Item}

/-- Start an editing session at any checked prefix. -/
def Module.checkpoint (m : Module D) : Linked D m.items :=
  ⟨.same,m,by rw [← m.eq]; exact .refl m.known.formed⟩

/-- The replacement is written in the destination scope, just like the
variable supplied by Linked.fill. -/
def Linked.define (T : Table D) {xs} (l : Linked D xs) (i : Item)
    (a : ItemOK D (scope xs) i) (hole : i.body = none) (body : Expr) :
    Option (Linked D (i::xs)) :=
  match step T.ready l.out.known ⟨i.mode,run l.ren.sub i.ty,some body⟩ with
  | .no _ => none
  | .yes b _ _ _ => some (l.supply T i a hole body b)

/-- Same indexing as linkAll: newest first, one position per declaration.
Absent entries leave holes open. Definitions are fixed by the interface. -/
def Linked.revise (T : Table D) (start : Linked D base) :=
  start.resumeWith T (Linked.define T)

/-- Each declaration takes one destination slot, including filled holes. -/
def Ren.afterItems (r : Ren) : List Item → Ren
  | [] => r
  | _::is => (r.afterItems is).up

/-- Specification for a fresh check, including any preceding module link.
The old declarations are renamed. Supplied bodies already use destination names. -/
def revised (r : Ren) : List Item → List (Option Expr) → List Item
  | [],_ => []
  | i::is,bs =>
    let j := i.rename (r.afterItems is)
    let out := match i.body, bs.head? with
      | none,some (some t) => {j with body := some t}
      | _,_ => j
    out :: revised r is bs.tail

private theorem built_tail {i is} (h : Built D (i::is)) : Built D is := by
  cases h; assumption

/-- A successful revision returns precisely the requested declarations.
A refusal rules out *any* derivation for those declarations. -/
theorem Linked.revise_exact (T : Table D) (start : Linked D base)
    (late : List Item) (h : Built D (late ++ base))
    (bs : List (Option Expr)) :
    match start.revise T late h bs with
    | none => ¬ Built D (revised start.ren late bs ++ start.out.items)
    | some l => l.ren = start.ren.afterItems late ∧ l.out.items = revised start.ren late bs ++ start.out.items := by
  unfold revise
  induction late generalizing bs with
  | nil => exact ⟨rfl,rfl⟩
  | cons i is ih =>
    cases h with
    | cons prev a =>
      have ih := ih prev bs.tail
      rw [resumeWith, revised]
      cases e : start.resumeWith T (Linked.define T) is prev bs.tail with
      | none =>
        rw [e] at ih
        exact fun bad => ih (built_tail bad)
      | some l =>
        rw [e] at ih
        obtain ⟨r,items⟩ := ih
        have keep : (l.add T.ready i a).ren = (start.ren.afterItems is).up ∧
            (l.add T.ready i a).out.items = i.rename (start.ren.afterItems is) :: (revised start.ren is bs.tail ++ start.out.items) := by
          change l.ren.up = _ ∧ i.rename l.ren :: l.out.items = _
          rw [r,items]
          exact ⟨rfl,rfl⟩
        obtain ⟨m,ty,body⟩ := i
        cases body with
        | some x => exact keep
        | none =>
          cases bs with
          | nil => exact keep
          | cons b bs =>
            cases b with
            | none => exact keep
            | some t =>
              simp only [List.head?_cons,List.tail_cons,List.cons_append] at *
              unfold define
              cases step T.ready l.out.known ⟨m,run l.ren.sub ty,some t⟩ with
              | no bad =>
                intro built
                cases built with
                | cons _ j =>
                  apply bad
                  rw [l.out.eq,items,r]
                  exact j
              | yes good =>
                change l.ren.up = _ ∧
                  (⟨m,run l.ren.sub ty,some t⟩ : Item) :: l.out.items = _
                rw [r,items]
                exact ⟨rfl,rfl⟩

theorem Linked.revise_iff (T : Table D) (start : Linked D base)
    (late : List Item) (h : Built D (late ++ base))
    (bs : List (Option Expr)) :
    (start.revise T late h bs).isSome = true ↔ Built D (revised start.ren late bs ++ start.out.items) := by
  have x := start.revise_exact T late h bs
  cases e : start.revise T late h bs with
  | none => rw [e] at x; exact iff_of_false (by simp) x
  | some l =>
    rw [e] at x
    obtain ⟨_,items⟩ := x
    exact iff_of_true rfl (items ▸ l.out.built)

/-- Reference computation used only in the proof: feed every entry, oldest
first, through the ordinary module checker. -/
private theorem fresh_exact (ok : Ready D.sig) (xs : List Item) :
    match xs.foldrM (fun i m => Module.push ok m i) Module.empty with
    | none => ¬ Built D xs
    | some m => m.items = xs := by
  induction xs with
  | nil => rfl
  | cons i is ih =>
    rw [List.foldrM_cons]
    cases e : is.foldrM (fun i m => Module.push ok m i) Module.empty with
    | none =>
      rw [e] at ih
      exact fun bad => ih (built_tail bad)
    | some m =>
      rw [e] at ih
      change m.items = is at ih
      subst is
      simp only [Option.bind_eq_bind, Option.bind_some]
      unfold Module.push
      cases step ok m.known i with
      | yes => rfl
      | no bad =>
        intro h
        cases h with
        | cons _ j => exact bad (m.eq ▸ j)

theorem Linked.revise_eq (T : Table D) (start : Linked D base)
    (late : List Item) (h : Built D (late ++ base))
    (bs : List (Option Expr)) :
    (start.revise T late h bs).map (·.out.items) =
      ((revised start.ren late bs ++ start.out.items).foldrM
        (fun i m => Module.push T.ready m i) Module.empty).map (·.items) := by
  have x := start.revise_exact T late h bs
  have y := fresh_exact T.ready (revised start.ren late bs ++ start.out.items)
  split at x <;> split at y <;> simp_all only [Option.map_none, Option.map_some]
  · rename_i m _; exact False.elim (x (y ▸ m.built))
  · rename_i l _ _ _; exact False.elim (y (x.2 ▸ l.out.built))

#print axioms Linked.revise_eq
end OneContext
