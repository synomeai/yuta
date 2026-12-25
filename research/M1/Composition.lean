import research.UK3.Conservation

namespace M1.Wiring
open UK2 UK3

-- g lists requirements, h supplies them. Both see the same globals.
structure Wire (d : Env) (g h : Ctx) where
  sub : Sub
  cost : Uses → Uses
  valid : Assignment d sub g h cost
  safe : Safe d g h cost

variable {d : Env} {g h k l : Ctx}

theorem runId : run Expr.var = id := by
  have e : Expr.var = plug [] := by funext i; simp [plug]
  rw [e, runPlug, runEmpty]

def unit (d : Env) (g : Ctx) : Wire d g g where
  sub := Expr.var
  cost := id
  valid := by
    refine ⟨?_,⟨⟨rfl,fun _ _ => rfl,fun _ _ => rfl,fun p => p⟩,
      fun _ _ _ => rfl,fun _ c => c⟩,fun _ _ e => .var e⟩
    intro i b e
    rw [runId]
    exact .var e
  safe := fun _ p => p

def join (sig : Signature d) (a : Wire d g h) (b : Wire d h k) : Wire d g k where
  sub := run b.sub ∘ a.sub
  cost := b.cost ∘ a.cost
  safe := fun u p => b.safe _ (a.safe u p)
  valid := by
    obtain ⟨ma,pa,ia⟩ := a.valid
    obtain ⟨mb,pb,_⟩ := b.valid
    refine ⟨?_,⟨?_,?_,fun u c => pb.capture _ (pa.capture u c)⟩,?_⟩
    · intro i v e
      rw [← runRun]
      exact substitution sig (ma i v e) mb
    · exact ⟨by simp [pa.linear.empty,pb.linear.empty],
        fun u v => by simp [pa.linear.add,pb.linear.add],
        fun x u => by simp [pa.linear.scale,pb.linear.scale],
        fun p => pb.linear.arms (pa.linear.arms p)⟩
    · intro e i mem
      simp only [Function.comp_apply,pa.globals e i mem,pb.globals e i mem]
    · exact fun i v e => spendSub (F := b.cost) (u := a.cost (delta i)) sig (ia i v e) b.valid

theorem wireEq {a b : Wire d g h} (s : a.sub = b.sub) (c : a.cost = b.cost) : a = b := by
  cases a; cases b; congr

variable (sig : Signature d) (a : Wire d g h) (b : Wire d h k)
theorem leftId : join sig (unit d g) a = a :=
  wireEq (by funext i; simp [join,unit]) rfl

theorem rightId : join sig a (unit d h) = a :=
  wireEq (by funext i; simp [join,unit,runId]) rfl

theorem assoc (c : Wire d k l) : join sig (join sig a b) c = join sig a (join sig b c) :=
  wireEq (by funext i; simp [join,runRun]) rfl

theorem staged {ty t : Expr} (ok : (Request.mk g ty).check d t = .ok ()) :
    Judges d k (run b.sub (run a.sub t)) (run b.sub (run a.sub ty)) ∧
    ∃ u, (Request.mk g ty).measure d t true = .ok u ∧
      Spends d k (run b.sub (run a.sub t)) (b.cost (a.cost u)) ∧
      InBudget (resources d k) (b.cost (a.cost u)) := by
  let w := join (signature (checkedEnv ok)) a b
  simp only [runRun]
  exact conservation ok w.valid w.safe

theorem beta (calls mode ty body arg) :
    step (.app (.lam calls mode ty body) arg) = some (run (plug [arg]) body) := by
  rw [runPlug]; rfl

theorem fixedGlobal (s : Sub) (name : String) (value : Expr) (diff : value ≠ .global name) :
    run s (.global name) ≠ value := by rw [runGlobal]; exact Ne.symm diff

-- Fill a local slot before or after wiring the rest of its context.
theorem fill (s : Sub) (body v : Expr) :
    run s (run (plug [v]) body) = run (plug [run s v]) (run (up s) body) := by
  rw [runPlug,runSub,runPlug]
  rfl

-- Type preservation alone allows two linear inputs to point to one.
theorem aliasTyped (d : Env) (name : String) :
    let b : Binder := ⟨lin,.fam name []⟩
    Maps d (plug [.var 0,.var 0]) [b,b] [b] := by
  intro b i v e
  match i with
  | 0 | 1 =>
    simp [b] at e
    subst v
    simpa [b,plug,run,lift,mapVars] using (Judges.var (d := d) (g := [b]) (i := 0) (b := b) rfl)
  | _+2 => simp at e

#print axioms fill
#print axioms aliasTyped
#print axioms assoc
#print axioms staged
end M1.Wiring
