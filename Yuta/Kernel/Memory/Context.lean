import Yuta.Kernel.Memory.Checked

/-! Link a block table by appending to it. A stack derivation keeps
working with an arbitrary caller stack and continuation underneath. -/
namespace Yuta.Memory.Model
variable {bs : Blocks} {c d : Config}

def Config.under (c : Config) (stack : List Slot) (code : List Op) : Config :=
  ⟨c.history,c.stack ++ stack,c.code ++ code⟩

theorem later {i : Nat} {body} (h : bs[i]? = some body) (extra : Blocks) :
    (bs ++ extra)[i]? = some body := by
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).choose,h]

theorem Use.under {op k fs xs ys body} (u : Use bs op k fs xs ys body)
    (extra : Blocks) (stack : List Slot) :
    Use (bs ++ extra) op k fs (xs ++ stack) (ys ++ stack) body := by
  cases u with
  | call m j => simp only [List.cons_append,List.append_assoc]; exact .call m (later j _)
  | erased m j => rw [List.append_assoc]; exact .erased m (later j _)
  | pair len => rw [List.append_assoc]; exact .pair len
  | node tag j => rw [List.append_assoc]; exact .node tag (later j _)

theorem Rule.under (r : Rule bs c d) (extra : Blocks) (stack : List Slot) (code : List Op) :
    Rule (bs ++ extra) (c.under stack code) (d.under stack code) := by
  cases r <;> simp only [Config.under,List.cons_append,List.append_assoc]
  case unit => exact .unit
  case swap => exact .swap
  case move => exact .move
  case copy => exact .copy
  case drop ok => exact .drop ok
  case bind ok => exact .bind ok
  case new b l m => exact .new b l m
  case openBox f u => exact .openBox f (u.under _ _)

theorem Trace.under (r : Trace bs c d) (extra : Blocks) (stack : List Slot) (code : List Op) :
    Trace (bs ++ extra) (c.under stack code) (d.under stack code) := by
  induction r with
  | nil => exact .nil
  | cons q _ ih => exact .cons (q.under _ _ _) ih

def identityBlock : List Op := [.load 0,.drop 1]

def wrap (p : Program) : Program :=
  ⟨p.entry ++ [.closure linear p.blocks.length [],.app],p.blocks ++ [identityBlock]⟩

theorem Finishes.wrap {p : Program} {a v} (r : Finishes p a v) :
    Finishes (Model.wrap p) (a ++ [(.fn linear p.blocks.length,[])]) v := by
  have tr := Trace.under r [identityBlock] [] [.closure linear p.blocks.length [],.app]
  unfold Finishes Model.wrap
  refine tr.trans ?_
  refine .cons (.new (args := []) (xs := [⟨linear,v⟩]) (.closure (ms := [])) rfl
    (by simp)) ?_
  refine .cons (.openBox (k := .fn linear p.blocks.length) (fs := []) (body := identityBlock)
    (by simp [paint]) (.call rfl (by simp))) ?_
  refine .cons (.move (pre := []) (xs := []) (v := v)) ?_
  exact .cons (.drop (pre := [⟨linear,v⟩]) (xs := []) (v := tomb v) (.inr rfl)) .nil

end Yuta.Memory.Model

namespace Yuta.Memory
open Model UK2 UK3 Param

theorem wrappedProgram (e : Frag) :
    (Frag.call (.fn linear (.var 0)) [e]).program = wrap e.program := by
  simp [Frag.program,Frag.call,Frag.args,Frag.fn,Frag.shift,Frag.var,Frag.loc,Frag.fresh,
    Frag.captures,Frag.compact,Frag.extend,Frag.positions,Frag.gather,Frag.cleanup,
    wrap,identityBlock,StateT.run,StateT.bind,StateT.pure,bind,pure,List.append_assoc]
  cases e.code [] []
  rfl

def IdentityStep (t x : Expr) := ∃ k A, t = .app (.lam k linear A (.var 0)) x

theorem IdentityStep.beta {t x} (s : IdentityStep t x) : Star t x := by
  obtain ⟨_,_,rfl⟩ := s
  have q : UK2.subst [x] (.var 0) = x := by simp [UK2.subst,mapVars,lift_zero]
  exact .cons (.beta (.same _) (.same _)) (by rw [q]; exact .refl)

theorem IdentityStep.lower {s t x p} (step : IdentityStep t x) (gen : Compiles s t p) :
    ∃ q, Compiles s x q ∧ p = wrap q := by
  obtain ⟨k,A,rfl⟩ := step
  obtain ⟨e,er,rfl⟩ := gen
  cases er with
  | app j view f args =>
    rw [flatAct] at j
    obtain ⟨_,_,v⟩ := j.form
    obtain ⟨_,eq,_⟩ := (v.trans view).pi
    cases eq
    cases f with
    | lam b =>
      cases b
      cases args with
      | skip off => contradiction
      | keep _ x rest =>
        cases rest
        exact ⟨_,⟨_,x,rfl⟩,wrappedProgram _⟩

-- This class is syntactic. The base may be any closed normal value,
-- including higher-order functions, dependent pairs and constructors.
inductive Chain : Expr → Expr → Prop where
  | base : Compute.settled x = true → Chain x x
  | call : IdentityStep t x → Chain x w → Chain t w

theorem Chain.lower {s t w p} (ch : Chain t w) (gen : Compiles s t p) :
    Star t w ∧ Compute.settled w = true ∧ ∃ q, Compiles s w q ∧
      ∀ a v, Finishes q a v → ∃ b, Finishes p b v := by
  induction ch generalizing p with
  | base nf => exact ⟨.refl,nf,_,gen,fun _ _ h => ⟨_,h⟩⟩
  | call step _ ih =>
    obtain ⟨_,x,rfl⟩ := step.lower gen
    obtain ⟨star,nf,q,g,go⟩ := ih x
    refine ⟨step.beta.trans star,nf,q,g,fun a v done => ?_⟩
    obtain ⟨_,f⟩ := go a v done
    exact ⟨_,f.wrap⟩

open OneContext in
theorem checkedChain {D : Fams} {is : List OneContext.Item} {t a u w p}
    (T : OneContext.Table D) (b : Built D is) (full : Whole is)
    (ok : TermOK D (scope is) t a u)
    (ch : Chain ((scope is).at_ t) w) (gen : Compiles D.sig ((scope is).at_ t) p) :
    Scheduled p ∧ Star ((scope is).at_ t) w ∧
      (∃ k, ∀ m ≥ k, computeAt m ((scope is).at_ t) = .ok w) ∧
      ∃ q v n h m h', Compiles D.sig w q ∧
        run n (init p) = .done h v ∧ run m (init q) = .done h' v := by
  obtain ⟨star,nf,q,g,go⟩ := ch.lower gen
  obtain ⟨hist,v,tr⟩ := checkedValue T b full ok star nf g
  obtain ⟨_,f⟩ := go hist v tr
  obtain ⟨n,h,z,_⟩ := f.terminates
  obtain ⟨m,h',z',_⟩ := tr.terminates
  refine ⟨f.scheduled,star,?_,q,v,n,h,m,h',g,z,z'⟩
  obtain ⟨k,r,j⟩ := Compute.ends (T.ready.strong (b.stands T).formed ok.typed)
  obtain ⟨red,settled⟩ := Compute.correct (j k (Nat.le_refl _))
  have eq := Compute.unique (show Join w r from confluence star red) nf settled
  exact ⟨k,eq.symm ▸ j⟩

end Yuta.Memory
