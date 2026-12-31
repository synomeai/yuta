import Yuta.Kernel.Unfold
import Yuta.Kernel.FamilyReduction
import Yuta.Kernel.Audit
import Yuta.Kernel.ColumnCheck
import research.FamilyDecision
import research.ParameterizedSoundness
import Yuta.Kernel.CanonicalValues
import research.MorphismDemand

/-! What a checked term pays for its names is what the term with every body in
its place pays for the holes. So the theorems about reduction apply to every
term that the checker accepts. -/
namespace Yuta.Typing
open Yuta.Term Yuta.Metatheory Expr
open YutaUsage (D Q Mode Fits Rig rank)
open Yuta.Decision.Total (both yields found require fromSome viaPi_inv viaPair_inv actual captureOf)
open Yuta.Decision.Total.Real (satisfies)

def RequestOK (c : Column) (q : Request) (t : Expr) :=
  FrameOK c q.ctx ∧ TypeOK c (c.ctx q.ctx) q.expected ∧
  Types c.sig (c.ctx q.ctx) (c.view.act t) (c.view.act q.expected) ∧
  ∃ u, Allow c (c.ctx q.ctx) true t u ∧ InBudget (resources c (c.ctx q.ctx)) u

def requestR {c : Column} (v : c.Ready) (q : Request) (t : Expr) : Decidable (RequestOK c q t) :=
  both (frameR v q.ctx) fun f => both (typeR v f.formed q.expected) fun ty =>
  @decidable_of_iff _ _ (by simp only [and_assoc,exists_and_left])
    (satisfies ((Column.check v f.formed t).demand v.sig f.formed ty.1 true)
      (test := InBudget (resources c (c.ctx q.ctx))) fun _ => by unfold InBudget; infer_instance)

/-! ## Putting the bodies in their places -/

theorem Fills.carries {c : Column} {F} (v : c.Ready) (f : Fills c F) : ∀ g : Ctx,
    Carries c (flat c.sig) c.view {} Expr.var g g (besides F g.length) (beneath (Usage.Paid (resources c [])) g)
  | [] => by
    refine ⟨fun i b e => by simp at e,f.linear,f.capture,fun i b e => by simp at e,fun a i mem n => ?_⟩
    rw [v.closed,List.length_nil,Nat.zero_add]
    refine f.images a i mem (n _ ?_)
    simp [resources,List.mem_zipIdx_iff_getElem?.mp mem]
  | b::g => by
    have := Carries.next (e := flat c.sig) v.closed v.sig.tidy (flatClosed _) (f.carries v g) b
    have up' : up Expr.var = Expr.var := by funext i; cases i <;> simp [up,lift,mapVars]
    have vars : (flat c.sig).view.act ∘ Expr.var = Expr.var := by funext i; simp
    rw [up',vars,SigMap.binderUnit,id_eq,show onBinder Expr.var b = b by simp [onBinder,idRun]] at this
    exact this

theorem Fills.over {c : Column} {F} (f : Fills c F) (g : Ctx) {u} (h : Budget (resources c g) u) :
    Budget (frame c.sig g) (besides F g.length u) := by
  induction g generalizing u with
  | nil => exact f.budget u h
  | cons b g ih =>
    intro i a e
    cases i with
    | zero => exact h 0 a e
    | succ i => exact ih (u := tail u) (fun i a e => h (i+1) a e) i a e

/-- The account of a term with names is one of the term with the bodies. -/
theorem Fills.spends {c : Column} {F} (v : c.Ready) (f : Fills c F) {g t u} (j : Spends c g t u)
    (hi : Usage.Upper (resources c g) u) : Spends (flat c.sig) g (c.view.act t) (besides F g.length u) := by
  simpa only [idRun,id_eq] using (f.carries v g).spends (Moves.unfold v) v.closed j (avoidsNone t) (paidBeneath hi.live)

/-! ## Every accepted column has such a map -/

theorem Fills.body {c : Column} {F} (v : c.Ready) (f : Fills c F) {s : Slot} {t : Expr} (ok : ConstOK c s) (b : s.body = some t) :
    ∃ G, Fills (c.push (.const s)) G := by
  obtain ⟨w,free,image⟩ : ∃ w, Reusable (frame c.sig []) w ∧
      (s.binding.mode.consumes = true → Spends (flat c.sig) [] (c.view.act t) w) := by
    obtain ⟨⟨_,u,allow,cap⟩,_⟩ := ok.2.2.2.2 t b
    cases m : s.binding.mode.consumes with
    | false => exact ⟨zero,reusableZero,fun h => by contradiction⟩
    | true =>
      rw [m] at allow
      have r : Reusable (resources c []) u := by
        intro i a e n
        simp only [resources,List.nil_append,List.getElem?_map,Option.map_eq_some_iff] at e
        obtain ⟨a,e,rfl⟩ := e
        obtain ⟨l,rfl⟩ := List.getElem?_eq_some_iff.mp e
        exact cap m ⟨i,l⟩ n
      have upper : Usage.Upper (resources c []) u := Yuta.Metatheory.captureUpper r.capture
      exact ⟨F u,f.reusable u r,fun _ => f.spends v (Yuta.Typing.spends allow) upper⟩
  have sig : (c.push (.const s)).sig = c.sig := by simp [Column.push,Slot.sight,b]
  have res : resources (c.push (.const s)) [] = c.view.binder s.binding::resources c [] := by
    simp [resources,Column.push,Slot.sight]
  refine ⟨pay w F,payLinear f.linear,?_,?_,?_,?_⟩
  · rw [res,sig]
    intro u h
    have rest := f.capture (tail u) fun i a e => h (i+1) a e
    intro i a e
    by_cases z : (w i).get 0 = 0
    · refine (rest i a e).imp_right fun q => ?_
      change (u 0).get 0 * (w i).get 0 + (F (tail u) i).get 0 = 0
      rw [z,q,Rig.mc,Rig.zm]; rfl
    · exact .inl (free i a e z).1
  · rw [res,sig]
    intro u h
    exact (free.scale _).add (f.reusable _ fun i a e => h (i+1) a e)
  · rw [res,sig]
    intro u h i a e
    exact fitsAdd (f.budget (tail u) (fun i a e => h (i+1) a e) i a e) (free.scale _ i a e)
  · intro a i mem live
    rw [sig,slotNew]
    rw [show (c.push (.const s)).slots = s.sight c.view::c.slots from rfl,List.zipIdx_cons] at mem
    cases i with
    | zero =>
      have e : a = s.sight c.view := by
        have := List.mem_zipIdx_iff_getElem?.mp (show (a,0) ∈ (s.sight c.view::c.slots).zipIdx by rw [List.zipIdx_cons]; exact mem)
        simpa using this.symm
      subst e
      rw [show (s.sight c.view).name = s.name from rfl,ite_eq_left rfl,b]
      have : pay w F (delta 0) = w := by
        have z : tail (delta 0) = zero := by funext i; simp [delta,tail,zero]
        unfold pay
        rw [z,f.linear.empty,plusZero]
        funext i; exact Rig.om _
      rw [this]
      exact image live
    | succ i =>
      have old : (a,i) ∈ c.slots.zipIdx := by
        have := List.mem_zipIdx_iff_getElem?.mp (show (a,i+1) ∈ (s.sight c.view::c.slots).zipIdx by rw [List.zipIdx_cons]; exact mem)
        exact List.mem_zipIdx_iff_getElem?.mpr (by simpa using this)
      rw [ite_eq_right (oldName ok.1.2.2 old)]
      have : pay w F (delta (i+1)) = F (delta i) := by
        rw [deltaSucc]; unfold pay
        change plus (times 0 w) (F (delta i)) = _
        rw [show times 0 w = zero from funext fun _ => Rig.zm _,zeroPlus]
      rw [this]
      exact f.images a i old live

theorem Built.fills {c : Column} (h : Built c) : ∃ F, Fills c F := by
  induction h with
  | nil => exact ⟨id,idLinear,fun _ h => h,fun _ h => h,fun _ h => h,fun a i m => by simp at m⟩
  | @push c i h ok ih =>
    obtain ⟨F,f⟩ := ih
    obtain ⟨D,v⟩ := h.declared
    cases i with
    | data a =>
      have ok : FamilyOK c a := ok
      have one : Keeps c.sig {} := ⟨rfl,fun _ _ _ => rfl⟩
      exact ⟨F,f.same rfl rfl (D.known.sends one (fun _ _ => findNew (ok.1.1.old v).2.1) fun _ _ h => h) (ok.declared D v).tidy⟩
    | const s =>
      have ok : ConstOK c s := ok
      cases b : s.body with
      | some t => exact f.body v ok b
      | none => exact ⟨_,f.hole D v ok b⟩

/-! ## Accepted terms -/

/-- The term with every body in its place has its type and an account within
the budget, and so has everything it reduces to. -/
theorem Built.safe {c : Column} (h : Built c) {q : Request} {t t'} (ok : RequestOK c q t) (p : Star (c.view.act t) t') :
    Types c.sig (c.ctx q.ctx) t' (c.view.act q.expected) ∧
    ∃ u, Spends (flat c.sig) (c.ctx q.ctx) t' u ∧ InBudget (frame c.sig (c.ctx q.ctx)) u := by
  obtain ⟨F,f⟩ := h.fills
  obtain ⟨D,v⟩ := h.declared
  obtain ⟨_,_,j,u,allow,budget⟩ := ok
  have b := f.over (c.ctx q.ctx) (Budget.iff_fin.mpr budget)
  obtain ⟨w,s,le⟩ := multiUse D.tidy j p (f.spends v (Yuta.Typing.spends allow) (Usage.upperBudget budget)) b.upper
  exact ⟨multiType D.tidy j p,w,s,Budget.iff_fin.mp (b.within le)⟩

#print axioms Built.safe

/-- With every slot defined, an empty family has no closed inhabitant. -/
theorem Built.consistent {c : Column} (h : Built c) (full : ∀ s ∈ c.slots, s.body.isSome = true) {key f xs t}
    (found : c.sig.find key = some f) (none : f.shape.rows = []) : ¬ RequestOK c ⟨[],.fam key xs⟩ t := by
  have holes : c.sig.holes = [] := by
    clear found
    induction h with
    | nil => rfl
    | @push c i h ok ih =>
      cases i with
      | data a => exact ih full
      | const s =>
        have rest := ih fun a m => full a (List.mem_cons_of_mem _ m)
        have here := full _ (List.mem_cons_self ..)
        simp only [Column.push,here,ite_true]; exact rest
  rintro ⟨_,_,j,_⟩
  exact h.declared.1.consistent holes found none (by rw [SigMap.act] at j; exact j)

#print axioms Built.consistent
end Yuta.Typing
