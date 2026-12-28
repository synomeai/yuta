import Yuta.Surface.Syntax

namespace Surface.Syn.Free

/- Count nodes, independently of source positions and names. -/
mutual
def pattern : Pat → Nat
  | .ctor _ _ xs => 1 + patterns xs
  | .tuple _ a b => 1 + pattern a + pattern b
  | _ => 1
def patterns : List Pat → Nat
  | [] => 0
  | x::xs => pattern x + patterns xs
end

mutual
def size : Syn → Nat
  | .known _ | .hole .. => 1
  | .name _ _ ts => 1 + sizes ts
  | .call _ f xs => 1 + size f + sizes xs
  | .same _ a b | .rewrite _ _ a b => 1 + size a + size b
  | .arrow _ _ ps t | .lam _ ps t => 1 + binders ps + size t
  | .tuple _ (.mk _ _ _ a) b => 1 + annotation a + size b
  | .cases _ x _ alts => 1 + size x + branches alts
  | .bind _ _ p t x b => 1 + pattern p + annotation t + size x + size b
def annotation : Option Syn → Nat
  | none => 0
  | some t => size t
def sizes : List Syn → Nat
  | [] => 0
  | x::xs => size x + sizes xs
def branches : List (Pat × Syn) → Nat
  | [] => 0
  | (p,b)::xs => 1 + pattern p + size b + branches xs
def binders : List Param → Nat
  | [] => 0
  | .mk _ _ _ ty::ps => 1 + annotation ty + binders ps
end

private theorem pat_le (bs) (p : Pat) : (free.pat bs p).length ≤ pattern p := by
  induction p using Pat.rec (motive_2 := fun ps =>
      (ps.flatMap (free.pat bs)).length ≤ patterns ps) with
  | _ => simp [free.pat,pattern,patterns, -List.length_flatMap] at * <;> omega

/-- Charge each syntax node, parameter and arm, plus the list cells
prepended here. Name lookup and collecting pattern names are separate. -/
def charge (xs : List Occurrence) (z : List Occurrence × Nat) := (xs ++ z.1,z.2+1+xs.length)
def counted (type bs args t) := visit charge type bs args t ([],0)

theorem counted_eq (type bs args t) : (counted type bs args t).1 = fast type bs args t := by
  rw [← freeAt_eq]
  simpa [counted] using visit_eq charge Prod.fst (fun _ _ => rfl) t type bs args ([],0)

theorem visit_le (t : Syn) (type bs args z) :
    (visit charge type bs args t z).2 ≤ 2 * size t + z.2 := by
  let option := fun (a : Option Syn) => ∀ type bs z,
    (opt charge type bs a z).2 ≤ 2 * annotation a + z.2
  revert type bs args z
  apply Syn.rec (motive_1 := fun t => ∀ type bs args z,
      (visit charge type bs args t z).2 ≤ 2 * size t + z.2)
    (motive_2 := fun a => option a.ty)
    (motive_3 := fun xs => ∀ type bs z, (many charge type bs xs z).2 ≤ 2 * sizes xs + z.2)
    (motive_4 := fun ps => ∀ bs (k : List String → List Occurrence × Nat) (n : Nat), (∀ ys, (k ys).2 ≤ n) →
      (params charge bs ps k).2 ≤ 2 * binders ps + n)
    (motive_5 := fun xs => ∀ type bs eq z, (arms charge type bs eq xs z).2 ≤ 2 * branches xs + z.2)
    (motive_6 := option)
    (motive_7 := fun a => ∀ type bs args z,
      (visit charge type bs args a.2 z).2 ≤ 2 * size a.2 + z.2)
    (t := t) <;> intros
  all_goals try dsimp only [option] at * <;> try assumption
  all_goals try cases ‹Param›
  all_goals try simp only [Param.ty] at *
  all_goals try simp only [visit,opt,arms,params,many,charge,List.length_nil]
  all_goals intros
  all_goals try simp only [size,annotation,sizes,branches,binders]
  all_goals try omega
  all_goals try grind [pat_le]
  case arrow =>
    rename_i ps b hp hb _ bs _ z
    have := hp bs (fun ys => visit charge true ys [] b z) _ (fun ys => hb true ys [] z)
    omega
  case lam =>
    rename_i ps b hp hb _ bs _ z
    have := hp bs (fun ys => visit charge false ys [] b z) _ (fun ys => hb false ys [] z)
    omega
  case cons =>
    rename_i tail ih bs k n h p u x ty ht
    have := ih (boundNames (.param (.mk p u x ty)) ++ bs) k n h
    grind

theorem counted_le (type bs args t) : (counted type bs args t).2 ≤ 2 * size t :=
  visit_le t type bs args ([],0)

def countedTel (type bs ps t) := params charge bs ps fun ys => counted type ys [] t

theorem countedTel_eq (type bs ps t) :
    (countedTel type bs ps t).1 = telescope type bs ps t := by
  cases type
  · simpa [countedTel,telescope,counted,fast,visit,charge] using
      counted_eq false bs [] (.lam {} ps t)
  · simpa [countedTel,telescope,counted,fast,visit,charge] using
      counted_eq true bs [] (.arrow {} false ps t)

theorem countedTel_le (type bs ps t) :
    (countedTel type bs ps t).2 ≤ 2 * (binders ps + size t) + 1 := by
  cases type
  · have h := counted_le false bs [] (.lam {} ps t)
    simp only [counted,visit,charge,List.length_nil,size] at h
    unfold countedTel counted
    omega
  · have h := counted_le true bs [] (.arrow {} false ps t)
    simp only [counted,visit,charge,List.length_nil,size] at h
    unfold countedTel counted
    omega

end Surface.Syn.Free
