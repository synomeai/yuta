import Yuta.Ownership_Memory_Backend
import Yuta.Ownership_Memory_Book
namespace Yuta.Memory
open Yuta.Term Yuta.Metatheory Yuta.Typing
open YutaUsage (Fits)

/-! Keep the use derivation alongside the syntax it erased to. -/
mutual
inductive Paid (d : Column) : Ctx → Expr → Tree → Uses → Prop where
  | var : g[i]? = some b → Paid d g (.var i) (.var i) (delta i)
  | imm : TreeAt d g t .imm → Paid d g t .imm zero
  | lam : Paid d (⟨b,d.view.act a⟩::g) t e u → Fits b (u 0) →
      (k = .many → Capture (resources d g) (tail u)) →
      Paid d g (.lam k b a t) (.fn k b a t e) (tail u)
  | app : Types d.sig g (d.view.act f) ty → Join ty (.pi k b a t) →
      Paid d g f z u → PaidArgs d g [b] [x] es v → Paid d g (.app f x) (.call z es) (plus u v)
  | pack : Join (d.view.act a) (.sigma b c l r) → PaidArgs d g [b,c] [x,y] es u →
      Paid d g (.pack a x y) (.pair b c es) u
  | split : Types d.sig g (d.view.act x) ty → Join ty (.sigma b c a e) →
      Paid d g x z u → Paid d (⟨c,e⟩::⟨b,a⟩::g) t w v → Fits b (v 1) → Fits c (v 0) →
      Paid d g (.split x m t) (.split b c z w) (plus u (tail (tail v)))
  | intro : d.sig.find k = some f → f.shape.rows[j]? = some row →
      PaidArgs d g ((row.fields.map (Field.binding k)).map Binder.mode) xs es u →
      Paid d g (.intro k j xs) (.node k j ((row.fields.map (Field.binding k)).map Binder.mode) es) u
  | elim {p : Routes} {bs : List Expr} {arms : Methods} : d.sig.find k = some f →
      p.length = f.shape.rows.length → bs.length = f.shape.rows.length →
      Paid d g x z u → PaidArms d g f.params k (f.shape.rows.zipIdx.zip (p.zip bs)) arms ps →
      Bill ps v → Paid d g (.elim k p m bs x) (.dispatch k z arms) (plus u v)
inductive PaidArgs (d : Column) : Ctx → List YutaUsage.Grant → List Expr → Trees → Uses → Prop where
  | nil : PaidArgs d g [] [] .nil zero
  | skip : b.live = false → PaidArgs d g ms xs es v →
      PaidArgs d g (b::ms) (x::xs) es (plus (times b.weight u) v)
  | keep : b.live = true → Paid d g x e u → PaidArgs d g ms xs es v →
      PaidArgs d g (b::ms) (x::xs) (.cons e es) (plus (times b.weight u) v)
inductive PaidArms (d : Column) : Ctx → Nat → String → Cases → Methods → Bills → Prop where
  | empty : PaidArms d g n k [] .nil []
  | cons : branchScope n k qs row bits m = .ok b → Paid d g t e u → PaidArms d g n k rest es ps →
      PaidArms d g n k (((row,j),bits,t)::rest)
        (.cons ((row.fields.map (Field.binding k)).map Binder.mode) bits e es) ((b.recursive,u)::ps)
end

variable {d : Column} {g : Ctx} {t : Expr} {r : Tree} {u : Uses}
theorem erasePaid (closed : d.slots = []) (h : Spends d g t u) : ∃ r, Paid d g t r u := by
  induction h using SpendsFor.rec
    (motive_2 := fun g ms xs v _ => ∃ es, PaidArgs d g ms xs es v)
    (motive_3 := fun g n k cs ps _ => ∃ arms, PaidArms d g n k cs arms ps) with
  | var e => exact ⟨_,.var e⟩
  | global mem _ => simp [closed] at mem
  | univ => exact ⟨_,.imm .univ⟩
  | pi => exact ⟨_,.imm .pi⟩
  | sigma => exact ⟨_,.imm .sigma⟩
  | fam => exact ⟨_,.imm .fam⟩
  | lam _ f c ih => obtain ⟨_,x⟩ := ih; exact ⟨_,.lam x f c⟩
  | app j v _ _ l r => obtain ⟨_,x⟩ := l; obtain ⟨_,y⟩ := r; exact ⟨_,.app j v x y⟩
  | pack v _ ih => obtain ⟨_,x⟩ := ih; exact ⟨_,.pack v x⟩
  | split j v _ _ f c l r =>
    obtain ⟨_,x⟩ := l; obtain ⟨_,y⟩ := r; exact ⟨_,.split j v x y f c⟩
  | intro j v _ ih => obtain ⟨_,x⟩ := ih; exact ⟨_,.intro j v x⟩
  | elim j p b _ _ bill l r =>
    obtain ⟨_,x⟩ := l; obtain ⟨_,y⟩ := r; exact ⟨_,.elim j p b x y bill⟩
  | nil => exact ⟨_,.nil⟩
  | @cons _ _ _ _ _ _ b _ _ ih rest =>
    obtain ⟨_,y⟩ := rest
    cases e : b.live with
    | false => exact ⟨_,.skip e y⟩
    | true =>
      obtain ⟨_,x⟩ := ih (by rcases b.cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | rfl | contradiction)
      exact ⟨_,.keep e x y⟩
  | empty => exact ⟨_,.empty⟩
  | branch h _ _ ih rest =>
    obtain ⟨_,x⟩ := ih; obtain ⟨_,y⟩ := rest; exact ⟨_,.cons h x y⟩

theorem Paid.tree (p : Paid d g t r u) : TreeAt d g t r := by
  induction p using Paid.rec
    (motive_2 := fun g ms xs es _ _ => ArgsOf d g ms xs es)
    (motive_3 := fun g _ k cs arms _ _ => MethodsOf d g k cs arms) with
  | var => exact .var
  | imm z => exact z
  | lam _ _ _ x => exact .lam x
  | app j v _ _ x y => exact .app j v x y
  | pack v _ x => exact .pack v x
  | split j v _ _ _ _ x y => exact .split j v x y
  | intro j v _ x => exact .intro j v x
  | elim j p b _ _ _ x y => exact .elim j p b x y
  | nil => exact .nil
  | skip e _ y => exact .skip e y
  | keep e _ _ x y => exact .keep e x y
  | empty => exact .empty
  | cons _ _ _ x y => exact .cons x y

end Yuta.Memory
