import research.K85
import research.K82

namespace Research.K9
open K81 K81.Ticket K76 K76.Shares K84 OpenBoundary
variable {V : Public → Type} {f : Part (n+1)}

-- Run the emitted argument on the ledger's address. Return the actual final ledger.
def vm (V : Public → Type) (a : Nat → Bool) :
    Handler low Concrete (Out Private.boundary V) (Option Bool) (Result V × Ledger) where
  step := by
    intro i c l
    cases c with
    | take m x => exact if inspect m x && addressOK x l.key.address then some ⟨(),none,take l⟩ else none
    | settle m => exact some ⟨a m,some (a m),settle l (a m)⟩
  finish := fun x l => (K82.elim (T := fun _ => Result V) (fun j v => ⟨j,v⟩) (K82.box x), l)

theorem execute (p : Comp high V i) (a : Nat → Bool) (l : Ledger)
    (inv : Inv f (.boundary i) l) (ok : wpOf d (fun _ _ _ => True) p ()) :
    ∃ tr z final, run (vm V a) (lower (translate fresh) p) l = some (tr,z,final) ∧
      run (upper V a) p () = some (observe (tr,z)) ∧
      Inv f (.boundary z.1) final ∧ final.key.address = l.key.address := by
  induction p generalizing l with
  | ret v => exact ⟨[],⟨_,v⟩,l,rfl,rfl,inv,rfl⟩
  | ask c k ih =>
    change Ask _ at c
    cases c with
    | submit m ref =>
      have eq : ref = m := ok.1
      subst ref
      obtain ⟨tr,z,last,lowRun,highRun,safe,addr⟩ :=
        ih (a m) _ (finish (hold inv) (a m)) (ok.2 (a m))
      refine ⟨none :: some (a m) :: tr,z,last,?_,?_,safe,addr⟩
      · have start : (vm V a).step (Micro.take m (fresh m)) l = some ⟨(),none,take l⟩ := by
          change (if inspect m (fresh m) && addressOK (fresh m) l.key.address then
            some (⟨(),none,take l⟩ : Σ _ : Unit, Option Bool × Ledger) else none) = _
          rw [freshOK,addressFresh]; rfl
        change run (vm V a) (.ask (Micro.take m (fresh m)) (fun _ =>
          .ask (Micro.settle m) fun r => lower (translate fresh) (k r))) l = _
        erw [run,start]
        change ((run (vm V a) (lower (translate fresh) (k (a m))) (settle (take l) (a m))).map
          (prepend (some (a m)))).map (prepend none) = _
        rw [lowRun]; rfl
      · have up : (upper V a).step (Ask.submit m m) () =
            some ⟨a m,a m,()⟩ := by
          change (if m = m then some (⟨a m,a m,()⟩ : Σ _ : Bool, Bool × Unit) else none) = _
          rw [ite_eq_left rfl]; rfl
        erw [run,up]
        change (run (upper V a) (k (a m)) ()).map (prepend (a m)) = _
        rw [highRun]; rfl
end Research.K9
