import Yuta.Kernel.Parameters.Unfold
import Yuta.Kernel.Parameters.Reduction
import research.kernel.Parameters.Audit
import research.kernel.UK3.MorphismUses

/-! What a checked term pays for its names is what the term with every body in
its place pays for the holes. So the theorems about reduction apply to every
term that the checker accepts. -/
namespace Param
open UK2 UK3 Expr
open YutaUsage (D Q Mode Fits Rig rank)
open M1.Total (yields found require fromSome viaPi_inv viaPair_inv actual captureOf)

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
      have upper : Usage.Upper (resources c []) u := UK3.captureUpper r.capture
      exact ⟨F u,f.reusable u r,fun _ => f.spends v (Param.spends allow) upper⟩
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
  have b := f.over (c.ctx q.ctx) (budget_iff.mp budget)
  obtain ⟨w,s,le⟩ := multiUse D.tidy j p (f.spends v (Param.spends allow) (Usage.upperBudget budget)) (Usage.upperBudget (budget_iff.mpr b))
  exact ⟨multiType D.tidy j p,w,s,le.budget (budget_iff.mpr b)⟩

#print axioms Built.safe
end Param
