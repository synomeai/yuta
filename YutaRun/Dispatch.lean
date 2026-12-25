import YutaRun.Join
import YutaRun.Meaning

namespace YutaRun.Meaning
open YutaCore YutaUsage YutaCore.Case ModuleBoundary ModuleBoundary.Join YutaRun.Join

variable {g d : List Value} {c : Code} {v : Value}

theorem unique (x : Runs g c v) (y : Runs g c w) : v = w := by
  obtain ⟨m,a⟩ := x.eventually
  obtain ⟨n,b⟩ := y.eventually
  exact Except.ok.inj ((a (m+n) (by omega)).symm.trans (b (m+n) (by omega)))

-- A curried application pushes its arguments in reverse order.
theorem spine {α : Type} (xs : List α) (mode : α → Bool)
    (arg : α → Code) (val : α → Value) (body : Code)
    (args : ∀ i, Runs g (arg i) (val i)) (ok : ∀ i, live (val i) = mode i)
    (op : Code)
    (start : ∀ w, Runs d (xs.foldr (fun i => Code.lam (mode i)) body) w → Runs g op w)
    (finish : Runs ((xs.map val).reverse ++ d) body v) :
    Runs g ((xs.map arg).foldl Code.app op) v := by
  induction xs generalizing d op with
  | nil => exact start _ (by simpa using finish)
  | cons i xs ih =>
    apply ih (d := val i :: d) (.app op (arg i))
    · exact fun _ h => .app (start _ .lam) (args i) (ok i) h
    · simpa using finish

def Frame (a : Interface) (g : List Value) :=
  g.length = a.n ∧ ∀ i : Fin a.n, live (read g i.val) = (modes a.ctx i).live

theorem restore {a : Interface} (h : Frame a g) :
    (List.finRange a.n).map (fun i => read g i.val) = g := by
  apply List.ext_getElem
  · simp [h.1]
  intro i l r
  simp [read,List.getElem?_eq_getElem r]

private theorem select {n : Nat} (j : Fin n) (fn : Fin n → Value) :
    (((List.finRange n).map fn).reverse ++ g)[n-1-j.val]? = some (fn j) := by
  have l : ((List.finRange n).map fn).length = n := by simp
  rw [List.getElem?_append_left (by rw [List.length_reverse,l]; omega),
      List.getElem?_reverse (by omega),l,show n-1-(n-1-j.val) = j.val by omega,
      List.getElem?_eq_getElem (by omega)]
  simp

variable {t : Family.Table} {h : Header t} {M : Motive h} {e : Elim h M}

private def handlers (p : Port t) (row : Slot p.header → Code) (j : Slot p.header) :=
  handler (p.atSlot j) (row j)

private def suspended (p : Port t) (row : Slot p.header → Code) (d : List Value)
    (j : Slot p.header) : Value :=
  .closure false ((List.finRange (p.atSlot j).n).reverse.foldr
    (fun i => Code.lam (modes (p.atSlot j).ctx i).live) (row j)) d

-- Only the chosen row has an execution premise.
theorem deliver (p : Port t) (j : Slot p.header) (row : Slot p.header → Code)
    (tail : List Value) (valid : Frame (p.atSlot j) g)
    (result : Runs (g ++ .absent :: d) (row j) v)
    (op : Code) (start : ∀ w, Runs (g ++ tail) (packet p j) w → Runs d op w) :
    Runs d (((List.finRange (Family.decl p.header.family).constructors.length).map
      (fun i => handler (p.atSlot i) (row i))).foldl Code.app op) v := by
  let n := (Family.decl p.header.family).constructors.length
  let a := p.atSlot j
  let hs := ((List.finRange n).map (suspended p row d)).reverse
  let field := fun i : Fin a.n =>
    if (modes a.ctx i).live then Code.slot (n+i.val) else .absent
  apply spine (List.finRange n) (fun _ => true) (handlers p row) (suspended p row d)
    (send (.slot (n-1-j.val)) ((List.finRange a.n).reverse.map field))
    (fun _ => .lam) (fun _ => rfl) op start
  apply spine (List.finRange a.n).reverse (fun i => (modes a.ctx i).live) field
    (fun i => read g i.val) (row j) (by
      intro i
      have eq : read (hs ++ (g ++ tail)) (n+i.val) = read g i.val := by
        have len : hs.length = n := by simp [hs]
        have lt : i.val < g.length := valid.1.symm ▸ i.isLt
        simp [read,List.getElem?_append_right (show hs.length ≤ n+i.val by omega),len,
          List.getElem?_append_left lt]
      unfold field
      split
      · rw [← eq]; exact read_ok (by rw [eq,valid.2]; assumption)
      · have off : live (read g i.val) ≠ true := by rw [valid.2]; assumption
        cases he : read g i.val <;> simp [he,live] at off
        exact .absent)
    valid.2 (.app (.slot (n-1-j.val)) .absent) (d := .absent :: d)
  · intro w hw
    exact .app (.slot (select j (suspended p row d)) rfl) .absent rfl hw
  · rw [List.map_reverse,List.reverse_reverse,restore valid]
    exact result

theorem packet_value (p : Port t) (j : Slot p.header) (g : List Value) :
    ∃ x, Runs g (packet p j) x ∧ live x = true := by
  unfold packet
  dsimp only
  generalize he : List.finRange (Family.decl p.header.family).constructors.length = xs
  cases xs with
  | nil =>
    have hj := List.mem_finRange j
    simp [he] at hj
  | cons => exact ⟨_,.lam,rfl⟩

theorem terminal_correct (prog : Case.Program e) (x : Case.Packet h)
    (valid : Frame (port e |>.atSlot x.slot) x.frame)
    (direct : Runs x.frame (prog.code x.slot) v) :
    ∃ w, Runs x.frame (.app (terminal e prog) (packet (port e) x.slot)) w ∧ Related v w := by
  obtain ⟨u,hu,l⟩ := packet_value (port e) x.slot x.frame
  obtain ⟨w,hw,r⟩ := direct.tail (prog.emitted x.slot) valid.1 (.absent :: u :: x.frame)
  refine ⟨w,.app .lam hu l ?_,r⟩
  apply deliver (port e) x.slot prog.code [] valid hw
  intro y hy
  rw [List.append_nil] at hy
  rw [← unique hu hy]
  exact .slot rfl l

variable {I : Interface} {k : Nat}

private theorem load_ok (a : ModuleBoundary.Case.Call I e)
    (i : Fin (ModuleBoundary.Case.face e a.slot).n)
    (hload : Case.load k g a i = .ok v) :
    live v = (modes (ModuleBoundary.Case.face e a.slot).ctx i).live ∧
    ∃ m, ∀ n ≥ m, Case.load n g a i = .ok v := by
  unfold Case.load at *
  split at hload
  · rename_i on
    cases ec : emit (a.frame.plan i) with
    | none => rw [ec] at hload; contradiction
    | some code =>
      cases ev : eval k g code with
      | error => simp [ec,ev,bind,Except.bind] at hload
      | ok x =>
        obtain ⟨m,hm⟩ := (of_eval ev).eventually
        cases x <;> simp [ec,ev,bind,Except.bind,pure,Except.pure] at hload <;>
          subst v <;> exact ⟨on.symm,m,fun n hn => by
            simp [on,hm n hn,bind,Except.bind,pure,Except.pure]⟩
  · rename_i off
    cases hload
    exact ⟨(Bool.eq_false_iff.mpr off).symm,0,fun n _ => by simp [off,pure,Except.pure]⟩

private theorem map_ok {α : Type} (f : Nat → α → E Value) (b : α → Bool)
    (ok : ∀ i x, f k i = .ok x → live x = b i ∧ ∃ m, ∀ n ≥ m, f n i = .ok x)
    {xs : List α} {ys : List Value} (he : xs.mapM (f k) = .ok ys) :
    ys.map live = xs.map b ∧ ∃ m, ∀ n ≥ m, xs.mapM (f n) = .ok ys := by
  induction xs generalizing ys with
  | nil =>
    cases he
    exact ⟨rfl,0,fun _ _ => rfl⟩
  | cons i xs ih =>
    rw [List.mapM_cons] at he
    cases ei : f k i <;> cases er : xs.mapM (f k) <;>
      simp [ei,er,bind,Except.bind,pure,Except.pure] at he
    subst ys
    obtain ⟨li,m,mi⟩ := ok i _ ei
    obtain ⟨lr,o,mo⟩ := ih er
    exact ⟨by simp [li,lr],m+o,fun n hn => by
      rw [List.mapM_cons,mi n (by omega),mo n (by omega)]; rfl⟩

theorem prepared (a : ModuleBoundary.Case.Call I e) {x : Case.Packet h}
    (hx : Case.prepare k g a = .ok x) :
    x.slot = a.slot ∧ Frame ((port e).atSlot x.slot) x.frame ∧
    ∃ m, ∀ n ≥ m, Case.prepare n g a = .ok x := by
  let A := ModuleBoundary.Case.face e a.slot
  let xs := (List.finRange A.n).reverse
  unfold Case.prepare at *
  cases l : g.length == I.n <;> simp [l,bind,Except.bind,pure,Except.pure] at hx
  cases er : xs.mapM (Case.load k g a) with
  | error =>
    change ((List.finRange _).reverse.mapM _) = _ at er
    simp [er] at hx
  | ok ys =>
    obtain ⟨eq,m,hm⟩ := map_ok (fun n => Case.load n g a)
      (fun i => (modes A.ctx i).live) (fun i _ => load_ok a i) er
    unfold xs A at *
    simp [er] at hx
    subst x
    refine ⟨rfl,⟨?_,?_⟩,m,?_⟩
    · have := congrArg List.length eq
      change ys.reverse.length = A.n
      simpa [A] using this
    · intro i
      have rev := congrArg List.reverse eq
      simp only [List.reverse_reverse,← List.map_reverse] at rev
      have hi := congrArg (fun vs => vs[i.val]?) rev
      change Fin A.n at i
      have lt : i.val < (List.finRange A.n).length := by simp
      dsimp only at hi
      rw [List.getElem?_map,List.getElem?_map,List.getElem?_eq_getElem lt] at hi
      change live (read ys.reverse i.val) = (modes A.ctx i).live
      unfold read
      cases he : ys.reverse[i.val]? <;> simp [he] at hi
      exact hi
    · intro n hn
      simp [hm n hn,bind,Except.bind,pure,Except.pure]

-- The compiler may use more depth than direct dispatch. Both runs stabilize.
theorem dispatch_correct (prog : Case.Program e) (a : ModuleBoundary.Case.Call I e)
    (vm : Compiled e (.done (port e))) (link : vm.code = terminal e prog)
    (ref : Case.run k prog g a = .ok v) :
    ∃ w m, Related v w ∧ ∀ n ≥ m,
      Case.run n prog g a = .ok v ∧
      Join.run n vm g a = .ok w := by
  unfold Case.run at ref
  cases hx : Case.prepare k g a with
  | error => simp [hx,bind,Except.bind] at ref
  | ok x =>
    simp [hx,bind,Except.bind,Case.dispatch] at ref
    obtain ⟨_,valid,m,hm⟩ := prepared a hx
    have direct := of_eval ref
    obtain ⟨w,hw,r⟩ := terminal_correct prog x valid direct
    obtain ⟨b,hb⟩ := hw.eventually
    obtain ⟨l,hl⟩ := direct.eventually
    refine ⟨w,m+b+l,r,fun n hn => ?_⟩
    simp [Case.run,Join.run,link,Case.dispatch,hm n (by omega),hb n (by omega),
      hl n (by omega),bind,Except.bind]

theorem compile_correct (a : ModuleBoundary.Case.Call I e)
    {prog : Case.Program e} {vm : Compiled e (.done (port e))}
    (source : Case.compile e = .ok prog)
    (target : Join.compile e (.done (port e)) = .ok vm)
    (ref : Case.run k prog g a = .ok v) :
    Accepted I.ctx a.body a.output a.plan ∧
    ∃ w m, Related v w ∧ ∀ n ≥ m,
      Case.run n prog g a = .ok v ∧ Join.run n vm g a = .ok w := by
  refine ⟨a.preserve,dispatch_correct prog a vm ?_ ref⟩
  simp [Join.compile,source,Join.Path.lower,bind,Except.bind,pure,Except.pure] at target
  subst vm
  rfl

end YutaRun.Meaning
