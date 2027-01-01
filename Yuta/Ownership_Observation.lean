import Yuta.Ownership_JointInitial

namespace AutoRegion.Joint.Closure.IssuedRun
open Yuta.Term Yuta.Metatheory Yuta.Admission Surface.Machine
variable {D : Fams} {t : Expr} {kernel : Surface.Kernel}

/-- Only visible children are read. No tree of machine values is rebuilt. -/
def heapView (d : Yuta.Term.Env) (s : Heap) : Nat → Ptr → E Yuta.Observation.View
  | 0,_ => throw tooDeep
  | n+1,p =>
    match Route.cellAt s p with
    | some (.node k j ps) => viewNode d (heapView d s n) k j ps
    | some (.pair l r x y) => viewPair (heapView d s n) l r x y
    | some (.fn ..) => throw "the result is a function"
    | none => throw "the result does not exist at run time"

/-- Equality includes failed projections and the depth boundary. -/
theorem heapView_eq (d : Yuta.Term.Env) {s : Store} (n : Nat)
    {v p} (rep : Rep s v p) :
    heapView d (s.map pack) n p = viewAt d n v := by
  induction n generalizing v p with
  | zero => rfl
  | succ n ih =>
    cases rep with
    | absent => rfl
    | fn e _ _ => simp only [heapView,Route.cellAt,Option.bind_some,Array.getElem?_map,
        e,Option.map_some,pack,viewAt]
    | @pair _ _ _ _ _ l r e x y =>
      cases l <;> cases r <;>
        simp [heapView,Route.cellAt,e,pack,viewAt,viewPair,ih x,ih y]
    | @node _ xs ps k j e many =>
      have fields (fs : List Field) :
          ((fs.zip ps).filter fun (f,_) => (f.binding k).mode.live).mapM
              (fun (_,p) => heapView d (s.map pack) n p) =
          ((fs.zip xs).filter fun (f,_) => (f.binding k).mode.live).mapM
              (fun (_,x) => viewAt d n x) := by
        clear e
        induction fs generalizing ps xs with
        | nil => simp
        | cons f fs rec =>
          cases many with
          | nil => rfl
          | cons x tail =>
            cases h : (f.binding k).mode.live <;>
              simp [h,ih x,rec tail]
      simp only [heapView,Route.cellAt,Option.bind_some,Array.getElem?_map,e,
        Option.map_some,pack,viewAt,viewNode,fields]

private theorem normalType (T : Yuta.Admission.Table D) (mod : Yuta.Admission.Module D)
    (q : Issued D mod.scope t) {w} (path : Star (mod.scope.at_ t) w) :
    Yuta.Typing.Types D.sig mod.scope.ctx w q.ty := by
  obtain ⟨is,_,rfl,built,_⟩ := mod
  exact (built.safeAt T q.typed q.admit q.budget path).1

def observeOwned (c : kernel.Call t) (whole : Whole kernel.module.items) (l : Nat) :=
  let r := (runClosed c whole).value
  heapView kernel.families r.2 l r.1

/-- No Native run is assumed. The displayed data comes from a reachable
heap and the typed normal form of the same checked call. -/
theorem observeOwned_safe (c : kernel.Call t) (whole : Whole kernel.module.items)
    {l b} (hit : observeOwned c whole l = .ok b) :
    ∃ z out v m a f w, (runClosed c whole).value = (z,out.map pack) ∧
      Rep out v z ∧ Reached out m a f ∧ viewAt kernel.families l v = .ok b ∧
      Star (kernel.module.scope.at_ (kernel.entry t)) w ∧ Compute.settled w = true ∧
      Yuta.Typing.Types kernel.fams.sig kernel.module.scope.ctx w c.issued.ty ∧
      Yuta.Observation.payload kernel.families l w = .ok b := by
  obtain ⟨v,z,out,m,a,f,holds,⟨_,eq⟩,rep,reached,_⟩ := closed c whole
  change (runClosed c whole).value = (z,out.map pack) at eq
  unfold observeOwned at hit
  simp only [eq,heapView_eq _ _ rep] at hit
  obtain ⟨w,path,normal,view,_⟩ := holds.normal c.sn
  exact ⟨z,out,v,m,a,f,w,eq,rep,reached,hit,path,normal,
    normalType kernel.log.tabled.table.2 kernel.module c.issued (by rw [c.eq]; exact path),
    (view l b).mp hit⟩

end AutoRegion.Joint.Closure.IssuedRun
