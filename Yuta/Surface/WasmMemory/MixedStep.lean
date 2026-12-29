import Yuta.Surface.WasmMemory.Block
import Yuta.Surface.WasmMemory.MixedGate
namespace Surface.Wasm.Memory.Path.LinearIR.Rows.Multi.Mixed
open Borrow
variable {D : Schema} {h t : Heap} {ns bs : Bank} {ks : List IR.Kind} {vs : List Value}
  {i j n : Nat} {s : State} {Γ : List Fact} {args : List Operand} {f : IR.Sig}
  {out : Workers.Outcome}
variable {scope : Scope} {m : Image} {pt : Workers.Point} {l : List Task} {ds : List Nat} {Δ : List Fact}

def OK (run post : Workers.Outcome → Prop) :=
  (∃ out, run out) ∧ ∀ out, run out → post out

def SafeAt (m : Image) (scope : Scope) (n : Nat) :=
  ∀ {pt h ns ks}, Ready m scope pt h ns ks → OK (Eval m n pt) (Borrow.Answer m.D h ns ks)

theorem advance {z : State} (ih : SafeAt m scope n) (hit : m.D.signatures[i]? = some f)
    (ordinary : m.w.fns[i]?.join = none) (reg : Reg m h)
    (g : Growth h ns z.heap bs) (inside : Borrow.Inside m.D f z l bs)
    {fuel} (ok : check scope m i fuel false l = true) :
    OK (Eval m n (.run i z l)) (Borrow.Answer m.D h ns f.result) := by
  have next : Reg m z.heap := by
    unfold Reg Workers.Registered
    rw [g.sizes,g.start]; exact reg
  have done := ih (.running hit ordinary inside next ok (by simp))
  exact ⟨done.1,fun out ev => Borrow.Answer.prepend g (done.2 out ev)⟩

theorem afterCall (ih : SafeAt m scope n) (hit : m.D.signatures[i]? = some f)
    (ordinary : m.w.fns[i]?.join = none) (reg : Reg m s.heap)
    (a : Borrow.Valid m.D s ns Γ) (child : Ready m scope (.enter j s.heap vs) s.heap ns ks)
    (bind : Bind Γ ds ks Δ) (code : Borrow.Code m.D f Δ l)
    {fuel} (ok : check scope m i fuel false l = true) :
    OK (Follow (Eval m n) (.call i s ds l j vs)) (Borrow.Answer m.D s.heap ns f.result) := by
  have next : ∀ result, Eval m n (.enter j s.heap vs) result →
      OK (fun out => match result with
        | .error why => out = .error why
        | .ok (u,ys) => Eval m n (.run i (resumeAt s ds u ys) l) out)
        (Borrow.Answer m.D s.heap ns f.result) := by
    intro result ev
    have ans := (ih child).2 _ ev
    cases result with
    | error => exact ⟨⟨_,rfl⟩,by rintro _ rfl; exact ans⟩
    | ok pair =>
      obtain ⟨u,ys⟩ := pair
      obtain ⟨bs,g,typed⟩ := ans
      have b := a.change (t := {barrier s with heap := u}) g rfl rfl
      exact advance (bs := bs) ih hit ordinary reg (by rw [resume_heap]; exact g)
        ⟨_,bind.assign b typed,code⟩ ok
  constructor
  · obtain ⟨result,ev⟩ := (ih child).1
    obtain ⟨out,run⟩ := (next result ev).1
    exact ⟨out,result,ev,run⟩
  · rintro out ⟨result,ev,run⟩
    exact (next result ev).2 out run

theorem stopped {why} (allowed : Workers.Allowed why) :
    OK (Follow (Eval m n) (.stop (.error why))) (Borrow.Answer D h ns ks) :=
  ⟨⟨_,rfl⟩,by rintro _ rfl; exact allowed⟩

theorem gate_prepend {code : List Ins} {rest : List Task} {fuel : Nat}
    (prefixOk : blockOK (gateIns scope m i) code = true)
    (ok : check scope m i fuel false rest = true) :
    check scope m i (fuel + code.length) false (code.map Task.ins ++ rest) = true := by
  induction code with
  | nil => exact ok
  | cons ins code ih =>
    cases ins <;> simp only [blockOK,gateIns,Bool.and_eq_true] at prefixOk <;>
      simp only [List.map_cons,List.cons_append,List.length_cons,Nat.add_succ,check,Bool.and_eq_true] <;>
      first | exact ih prefixOk.2 | exact ⟨prefixOk.1,ih prefixOk.2⟩ | exact ⟨prefixOk.1.2,ih prefixOk.2⟩

theorem step (c : CheckedOn m scope) (ih : SafeAt m scope n) (hit : m.D.signatures[i]? = some f)
    (ordinary : m.w.fns[i]?.join = none) (reg : Reg m s.heap)
    (a : Borrow.Valid m.D s ns Γ) (code : Borrow.Code m.D f Γ l)
    {fuel front} (ok : check scope m i fuel front l = true)
    (first : front = true → s.heap.entry = s.heap.top) :
    OK (Follow (Eval m n) (act m i s l)) (Borrow.Answer m.D s.heap ns f.result) := by
  cases fuel with
  | zero => simp [check] at ok
  | succ fuel =>
    cases code with
    | set fresh rule next =>
      simp only [act,check] at ok ⊢
      have post := rule.safe (c := ctx m i) fresh a rfl
      split
      · next eq =>
        obtain ⟨bs,g,b⟩ := Borrow.resume post eq next
        exact advance ih hit ordinary reg g b ok
      · next eq => rw [eq] at post; exact stopped post
    | join typed keep bind next =>
      simp only [act,check] at ok ⊢
      exact advance (bs := ns) ih hit ordinary reg (by rw [(assign_eq _ _ _).1]; exact .refl a.world)
        ⟨_,bind.assign (a.restrict keep) (operands typed a),next⟩ ok
    | direct route bind next =>
      simp only [act,check,Bool.and_eq_true] at ok ⊢
      exact afterCall ih hit ordinary reg a (direct c a reg ok.1.1 ok.1.2 (by simp) route) bind next ok.2
    | ptr route bind next =>
      simp only [act,check] at ok ⊢
      obtain ⟨q,eq,b⟩ := indirect c a reg (Bool.and_eq_true_iff.mp ok).1 route
      rw [eq]; exact afterCall ih hit ordinary reg a b bind next (Bool.and_eq_true_iff.mp ok).2
    | @choose _ w cs ds l pick narrow arms =>
      simp only [act,check] at ok ⊢
      split
      · next eq =>
        have openRow := narrow _ (List.getElem?_eq_some_iff.mp eq).choose
        exact advance (bs := ns) ih hit ordinary reg (by cases w <;> exact .refl a.world)
          ⟨_,openRow.enter a _,arms _ _ _ eq⟩
          (gate_prepend (arm_ok (Bool.and_eq_true_iff.mp ok).1 eq)
            (fuel := fuel+1) (by exact (Bool.and_eq_true_iff.mp ok).2))
      · exact stopped (trap_allowed _)
    | @branch _ w cs pick narrow arms =>
      simp only [act,check] at ok ⊢
      split
      · next eq =>
        have openRow := narrow _ (List.getElem?_eq_some_iff.mp eq).choose
        exact advance (bs := ns) ih hit ordinary reg (by cases w <;> exact .refl a.world)
          ⟨_,openRow.enter a _,arms _ _ eq⟩
          (List.all_eq_true.mp ok _ (List.mem_of_getElem? eq))
      · exact stopped (trap_allowed _)
    | give typed =>
      simp only [act,check] at ok ⊢
      exact ⟨⟨_,rfl⟩,by rintro _ rfl; exact ⟨_,.refl a.world,operands typed a⟩⟩
    | again plain typed =>
      simp only [act,check] at ok ⊢
      exact ih (.plain (Bool.and_eq_true_iff.mp ok).1 hit ordinary a.world a.small reg (operands typed a)
        (fun e => False.elim (plain e)) (fun e => False.elim (by simp [e] at ok)))
    | tail route =>
      simp only [act,check] at ok ⊢
      exact ih (direct c a reg (Bool.and_eq_true_iff.mp ok).1 (Bool.and_eq_true_iff.mp ok).2 first route)
    | indirect route =>
      simp only [act,check] at ok ⊢
      obtain ⟨q,eq,b⟩ := indirect c a reg ok route
      rw [eq]; exact ih b

end Surface.Wasm.Memory.Path.LinearIR.Rows.Multi.Mixed
