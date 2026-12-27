import research.Right.Bridge5
import Yuta.Surface.Branch

/-! Rests.done only restricts successful checks. A request from another
    starting case need not have an empty table. -/
namespace Right.Request5
open Surface Surface.Reread UK2 UK3 OneContext.Moves
open Kept3
open Waiting3.Example (N A z nm)
open Flip5 (yes flipBody)
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

def tag := Expr.global (freshName 1)
def arg := Expr.global (freshName 0)
def ignore := Expr.lam .many reuse A z
def ty := Expr.pi .many reuse A N
def v := {view with vars := [("tag",tag,N),("n",arg,N),("h",ignore,ty)]}
def frame := before.more N
def atTag (x : Expr) := {frame with facts := [(tag,x)]}
def L := More live before
def actual := Reread.SigMap.set θ (freshName 1) z
def test := Syn.call {} (nm "h") [.lam {} Flip5.params flipBody]
def stop := Syn.same {} (nm "Z") (nm "S")
def inspect := Syn.bind {} none (.ctor {} "Z" []) none (nm "n") stop
def bad := Syn.bind {} none (.wild {}) none test inspect
def rest : List (Pat × Syn) := [(.ctor {} "Z" [],nm "Z")]
def src := Syn.cases {} (nm "tag") "" ((.ctor {} "S" [],bad)::rest)

theorem start : Made L v (atTag z) := by
  apply (made.more (a := N) trivial).learn (a := tag) (b := z) (.inr rfl) trivial |>.view (v' := v) rfl rfl
  intro x hx
  simp only [v,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl
  · exact ⟨.inr rfl,trivial⟩
  · exact ⟨.inl (.inr rfl),trivial⟩
  · exact ⟨⟨⟨trivial,trivial⟩,trivial⟩,⟨trivial,trivial⟩,trivial⟩

theorem valid : Good L actual s v (atTag z) := by
  have g := good.more made (a := N) (u := z) trivial
    (by simpa [θ,N,Reread.SigMap.act] using zv) (fun _ => by simp [z])
  have e : Agree actual tag z := by apply Agree.of; cbv; exact ⟨_,.refl,.refl⟩
  apply (g.learn e).view (v' := v) rfl rfl
  intro x hx
  simp only [v,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl
  · change El _ (actual.act tag) (actual.act N)
    rw [show actual.act tag = z by cbv,show actual.act N = N by cbv]
    exact zv
  · change El _ (actual.act arg) (actual.act N)
    rw [show actual.act arg = z by cbv,show actual.act N = N by cbv]
    exact zv
  · have h : El s.fams ignore ty :=
      .lam (.pi Flip5.arrow fun _ _ _ => by simpa [N,UK2.subst,mapVars] using zv.ty)
        fun _ _ _ => by simpa [z,N,UK2.subst,mapVars] using zv
    simpa [actual,θ,A,N,z,ignore,ty,Reread.SigMap.set,Reread.SigMap.act] using h

theorem accepted : everywhere 256 (sameBody {} "test" src N z) v (atTag z) =
    .ok ((),atTag z) := by cbv

def asks : Bool := match check deep src N v (atTag yes) with
  | .error (.open_ _ _ (_::_)) => true
  | _ => false

theorem asksWithTable : asks = true := by cbv

theorem never {n v c r d g} (h : term (n+1) inspect g v c = .ok (r,d)) : False := by
  unfold inspect at h
  rw [term] at h
  obtain ⟨_,_,_,h⟩ := runBind.mp h
  obtain ⟨q,_,_,h⟩ := runBind.mp h
  cases q with
  | none => cases h
  | some vars =>
    change term n stop _ _ _ = _ at h
    cases n with
    | zero => cases h
    | succ n => unfold stop at h; simp only [term] at h; cases h
theorem neverBad {n v c r d g} (h : term (n+1) bad g v c = .ok (r,d)) : False := by
  unfold bad at h
  rw [term] at h
  obtain ⟨_,_,_,h⟩ := runBind.mp h
  obtain ⟨q,_,_,h⟩ := runBind.mp h
  cases q with
  | none => cases h
  | some vars =>
    change term n inspect _ _ _ = _ at h
    cases n with
    | zero => cases h
    | succ n => exact never h

theorem sourceDone {n c r d g} (st : c.waiting = [])
    (h : term (n+2) src g v c = .ok (r,d)) : d.waiting = [] := by
  unfold src at h
  rw [term] at h
  obtain ⟨⟨u,a⟩,c₁,read,h⟩ := runBind.mp h
  have z₁ := ((calms (n+1)).term (nm "tag") none rfl v c st).1 _ _ read
  obtain ⟨same,c₂,sq,h⟩ := runBind.mp h
  cases sq
  dsimp only at h
  rw [armsOf] at h
  obtain ⟨res,c₃,bp,h⟩ := runBind.mp h
  have z₂ := ((calms n).bindPat _ _ _ v c₁ z₁).1 _ _ bp
  cases res with
  | none => exact ((calms n).arms _ _ _ _ _ _ rest rfl v c₃ z₂).1 _ _ h
  | some vars =>
    change term n bad _ _ _ = _ at h
    cases n with
    | zero => cases h
    | succ n => exact (neverBad h).elim
theorem done {n c r d} (st : c.waiting = [])
    (h : check (n+3) src N v c = .ok (r,d)) : d.waiting = [] := by
  rw [Reread.check] at h
  obtain ⟨⟨t,b⟩,e,h₁,h⟩ := runBind.mp h
  have z₁ := sourceDone st h₁
  dsimp only at h
  split at h
  · cases h; exact z₁
  · obtain ⟨_,_,a,h⟩ := runBind.mp h
    cases (runSettle a).1
    obtain ⟨_,_,a,h⟩ := runBind.mp h
    cases (runSettle a).1
    split at h <;> cases h
    exact z₁

theorem rests : Rests s v src N := by
  constructor
  intro c r d st h
  rw [show deep = (deep-3)+3 by decide] at h
  exact done st h

theorem request : ∃ u b ws, check deep src N v (atTag yes) = .error (.open_ u b ws) ∧ ws ≠ [] := by
  have h := asksWithTable
  unfold asks at h
  split at h
  · rename_i eq
    exact ⟨_,_,_,eq,by simp⟩
  · cases h

theorem cleanFalse : ¬ (∀ (e : Case) u b ws, e.env.families = (atTag z).env.families →
    e.waiting = [] → check deep src N v e = .error (.open_ u b ws) → ws = []) := by
  obtain ⟨u,b,ws,run,ne⟩ := request
  exact fun clean => ne (clean (atTag yes) u b ws rfl rfl run)

theorem typeN : Ty s.fams (actual.act N) := by rw [show actual.act N = N by cbv]; exact zv.ty

theorem startCheck : Reread.check deep src N v (atTag z) = .ok (z,atTag z) := by cbv

theorem reachableClean {e u b ws} (history : RetryFrom v src N (atTag z) e)
    (q : Reread.check deep src N v e = .error (.open_ u b ws)) : ws = [] := by
  rw [history.only startCheck,startCheck] at q
  cases q

#print axioms reachableClean
#print axioms start
#print axioms valid
#print axioms accepted
#print axioms rests
#print axioms request
#print axioms cleanFalse
#print axioms typeN
end Right.Request5
