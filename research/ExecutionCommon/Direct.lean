import Fused

/-! Fuse erasure with fragment construction. The executable path uses only the
existing Frag combinators. Erase is a specification in Prop, so no derivation
or erased syntax is built at runtime. -/
namespace Direct
open UK2 UK3 Yuta.Memory Param Generate
open YutaUsage (Grant)
variable {s : Sig} {g : Ctx}

-- Under convertible contexts, any valid direct erasure must agree with us.
abbrev Emission (s : Sig) (g : Ctx) (t : Expr) :=
  { r : Frag // ∀ {h z}, Aligned h g → Erase (flat s) h t z → z = r }

def args (ms : List Grant) (xs : List Expr)
    (go : ∀ x ∈ xs, Emission s g x) :
    { rs : List Frag // ∀ {h zs}, Aligned h g → EraseArgs (flat s) h ms xs zs → zs = rs } :=
  match ms, xs with
  | [], _ => ⟨.nil,by intro h z a e; cases e; rfl⟩
  | _::_, [] => ⟨.nil,by intro h z a e; cases e⟩
  | m::ms, x::xs =>
    let rest := args ms xs (fun y i => go y (.tail _ i))
    if live : m.live then
      let head := go x (.head _)
      ⟨.cons head.val rest.val,by
        intro h z a e
        cases e with
        | skip off => simp [live] at off
        | keep _ p q => rw [head.property a p,rest.property a q]⟩
    else
      ⟨rest.val,by
        intro h z a e
        cases e with
        | skip _ q => exact rest.property a q
        | keep on => contradiction⟩

def arms (k : String) (cs : Cases) (go : ∀ z ∈ cs, Emission s g z.2.2) :
    { rs : List Frag.Arm // ∀ {h zs}, Aligned h g → EraseArms (flat s) h k cs zs → zs = rs } :=
  match cs with
  | [] => ⟨.nil,by intro h z a e; cases e; rfl⟩
  | ((row,_),bits,_)::cs =>
    let head := go _ (.head _)
    let rest := arms k cs (fun z i => go z (.tail _ i))
    ⟨⟨modes k row,bits,head.val⟩ :: rest.val,by
      intro h z a e
      cases e with
      | cons p q => rw [head.property a p,rest.property a q]; rfl⟩

def emit (ok : (flat s).Ready) : {g : Ctx} → Formed s g → (t : Expr) → Has s g t → Emission s g t
  | _,_,.var i,_ => ⟨.var i,by intro h z a e; cases e; rfl⟩
  | _,_,.univ _,_ | _,_,.pi ..,_ | _,_,.sigma ..,_ | _,_,.fam ..,_ | _,_,.global _,_ =>
    ⟨.imm,by intro h z a e; cases e <;> rfl⟩
  | _,w,.lam _ m a t,h =>
    let body := emit ok (extend (m := m) w (lamInv h).1) t (lamInv h).2
    ⟨.fn m body.val,by
      intro g z al e
      cases e with
      | lam b =>
        rw [flatAct] at b
        rw [body.property (al.push (.refl _)) b]⟩
  | _,w,.app f x,h =>
    let m := binder ok w f
    let fn := emit ok w f (appInv h).1
    let xs := args [m.val] [x] (fun y i => emit ok w y (by
      simp only [List.mem_singleton] at i; exact i.symm ▸ (appInv h).2))
    ⟨.call fn.val xs.val,by
      intro g z al e
      cases e with
      | app j v a b =>
        rw [flatAct] at j
        rw [m.property (al.move ok.sig.tidy j) v] at b
        rw [fn.property al a,xs.property al b]⟩
  | _,w,.pack a x y,h =>
    let bc := pairModes ok w a (packNeeds h).1
    let xs := args [bc.val.1,bc.val.2] [x,y] (fun z i => emit ok w z (by
      obtain ⟨_,_,_,_,_,u,v⟩ := (packNeeds h).2
      simp at i; rcases i with rfl|rfl; exact ⟨_,u⟩; exact ⟨_,v⟩))
    ⟨.make (.pack bc.val.1 bc.val.2) xs.val,by
      intro g z al e
      cases e with
      | pack j a =>
        rw [flatAct] at j
        have eq := (bc.property j).symm
        have l := congrArg Prod.fst eq
        have r := congrArg Prod.snd eq
        dsimp only at l r
        rw [← l,← r] at a ⊢
        rw [xs.property al a]⟩
  | _,w,.split x m t,h =>
    match opens ok.sig w (answer ok w x) with
    | .no bad => (bad (splitPair h)).elim
    | .yes b c _ _ j ty _ =>
      let x' := emit ok w x ⟨_,j⟩
      let t' := emit ok (pairScope w ty) t ⟨_,(splitNeeds ok.sig j h).2⟩
      ⟨.split b c x'.val t'.val,by
        intro g z al e
        cases e with
        | split j' v p q =>
          rw [flatAct] at j'
          obtain ⟨rfl,rfl,l,r⟩ := (v.symm.trans (typeUnique (al.move ok.sig.tidy j') j)).sigma
          rw [x'.property al p,t'.property ((al.push l).push r) q]⟩
  | _,w,.intro k i xs,h =>
    match key : s.find k with
    | none => False.elim (by obtain ⟨_,_,e,_⟩ := declNeeds h; rw [key] at e; contradiction)
    | some f =>
      match tag : f.shape.rows[i]? with
      | none => False.elim (by
          obtain ⟨_,_,e,r,_⟩ := declNeeds h
          cases e.symm.trans key; rw [tag] at r; contradiction)
      | some row =>
        let ms := modes k row
        let rs := args ms xs (fun x i => emit ok w x (fieldsInv h key tag x i))
        ⟨.make (.intro k i ms) rs.val,by
          intro g z al e
          cases e with
          | intro eq t a =>
            cases eq.symm.trans key
            cases t.symm.trans tag
            rw [rs.property al a]; rfl⟩
  | _,w,.elim k p m bs x,h =>
    match key : s.find k with
    | none => False.elim (by obtain ⟨_,_,_,e,_⟩ := declNeeds h; rw [key] at e; contradiction)
    | some f =>
      let sub := elimInv h key
      let arg := emit ok w x sub.1
      let branches := arms k (f.shape.rows.zipIdx.zip (p.zip bs))
        (fun z i => emit ok w z.2.2 (sub.2 z i))
      ⟨.dispatch k arg.val branches.val,by
        intro g z al e
        cases e with
        | elim eq _ _ q r =>
          cases eq.symm.trans key
          rw [arg.property al q,branches.property al r]⟩
termination_by _ _ t => sizeOf t
decreasing_by
  all_goals first
    | (decreasing_tactic; done)
    | (simp_all; omega)
    | (have := List.sizeOf_lt_of_mem i; simp_wf; omega)
    | (simp at i; rcases i with rfl|rfl <;> decreasing_tactic)
    | skip
  have e : z.2.2 ∈ bs := (List.of_mem_zip (List.of_mem_zip i).2).2
  exact Nat.lt_trans (List.sizeOf_lt_of_mem e) (by simp_wf; omega)

-- The caller may already have reduced the source. This function does not
-- invoke a simplifier or run the module acceptance check again.
def compileAt {d : Surface.Kernel} {t ty : Expr} (ok : d.accepts t ty = true)
    (whole : OneContext.Whole d.module.items) (e : Expr) (path : Star (Entry d t) e) : Program :=
  (emit (ready d.log.tabled) .nil e (atCut ok whole path).1.has).val.program

theorem at_eq {d : Surface.Kernel} {t ty : Expr} (ok : d.accepts t ty = true)
    (whole : OneContext.Whole d.module.items) (e : Expr) (path : Star (Entry d t) e) :
    compileAt ok whole e path = (deriveAt ok whole e path).val.lower.program := by
  obtain ⟨_,_,paid⟩ := (deriveAt ok whole e path).property
  exact congrArg Frag.program ((emit (ready d.log.tabled) .nil e (atCut ok whole path).1.has).property
    (fun _ _ k => ⟨_,k,.refl _⟩) paid.tree.lower).symm

-- Source entries use the runtime interpretation of walkBoth. Only already
-- expanded terms (reduction cuts and scheduled jobs) still need emit above.
def compile (d : Surface.Kernel) (t ty : Expr) : Option Program :=
  Fused.compileRuntime .machine d t ty

theorem compile_eq (d : Surface.Kernel) (t ty : Expr) :
    compile d t ty = (generate d t ty).map (fun r => r.lower.program) := by
  rw [compile,Fused.runtime_eq]
  simp only [Fused.Algebra.lower]
  rfl

theorem safe {d t ty p} (hit : compile d t ty = some p) :
    Guarantees d.fams.sig (Entry d t) p ∧
    (∀ q, Compiles d.fams.sig (Entry d t) q ↔ q = p) := by
  rw [compile_eq, Option.map_eq_some_iff] at hit
  obtain ⟨r,gen,rfl⟩ := hit
  exact Generate.safe gen

#print axioms compile_eq
#print axioms safe
end Direct

namespace Fused
open UK2 UK3 OneContext
variable {d : Surface.Kernel} {x a : Expr} {o : Output}

theorem cached_eq (cache : Cache d) (x a : Expr) :
    (compileWith d cache x a).map Output.program = Direct.compile d x a := by
  rw [Direct.compile_eq]
  unfold compileWith
  have h := with_spec cache x a
  cases e : emitWith d cache x a <;> rw [e] at h
  · cases gen : Generate.generate d x a with
    | none => rfl
    | some z => exact absurd (Generate.generates.mp gen).2.1 h
  · obtain ⟨u,z,sp,p,eq⟩ := ValidFor.paid h.2 cache.whole
    rw [Algebra.lower] at eq
    rw [Generate.generates.mpr ⟨cache.whole,h.1,u,sp,p⟩]
    exact congrArg some eq.symm

theorem compile_eq (d : Surface.Kernel) (x a : Expr) :
    (compile d x a).map Output.program = Direct.compile d x a :=
  runtime_projection .machine d x a

theorem safe (hit : compile d x a = some o) :
    Yuta.Memory.Guarantees d.fams.sig (Generate.Entry d x) o.program ∧
    (∀ q, Yuta.Memory.Compiles d.fams.sig (Generate.Entry d x) q ↔ q = o.program) :=
  Direct.safe (by rw [← compile_eq,hit]; rfl)

#print axioms compile_eq
#print axioms safe
end Fused
