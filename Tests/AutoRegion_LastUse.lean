import Yuta.Kernel_Consumption
import Tests.AutoRegion_Safety
import Yuta.Ownership_Routing

/-! The source level end of a use. No occurrence count, liveness pass,
or execution trace. Demands are taken from the original Admit derivation. -/
namespace AutoRegion
open Yuta.Term Yuta.Metatheory Yuta.Admission YutaUsage Infer Surface.Machine

def coreBody : Expr → Expr
  | .lam _ _ _ t => coreBody t
  | t => t

-- Relate declaration order to de Bruijn order in one and the same body.
theorem Bound.bodyFits {d s t ms} (bound : Bound d s t ms) {u} (proof : Admit d s true t u) :
    ∃ ctx v, Admit d ctx true (coreBody t) v ∧
      (∀ j, u j = v (j + ms.length)) ∧
      ∀ i m, ms[i]? = some m → Fits m (v (ms.length - 1 - i)) := by
  induction bound generalizing u with
  | @stop s t cert stop =>
    have eq : coreBody t = t := by
      cases t <;> first | rfl | exact absurd rfl (stop _ _ _ _)
    exact ⟨s,u,eq.symm ▸ proof,by simp,by simp⟩
  | @more s k m a t ms _ _ _ ih =>
    cases proof with
    | useLam _ _ body budget =>
      obtain ⟨ctx,v,h,shift,fit⟩ := ih body
      refine ⟨ctx,v,h,?_,?_⟩
      · intro j
        simp only [tail,shift,List.length_cons]
        congr 1
        omega
      · intro i x atI
        cases i with
        | zero =>
          simp at atI
          subst x
          have paid := (budget rfl).1
          rw [shift] at paid
          simpa using paid
        | succ i =>
          have f := fit i x (by simpa using atI)
          simpa [Nat.sub_sub,Nat.add_comm] using f

def ReuseSlot (r : Reuse) := r.modes.length - 1 - r.index

theorem selectedLast (r : Reuse) {d s t} (cert : Certified d s t)
    (callee : params t = r.modes) :
    ∃ ctx u, Admit d ctx true (coreBody t) u ∧
      (u (ReuseSlot r)).get 1 = .once ∧ Last u (ReuseSlot r) := by
  have b := exactParams t cert
  rw [callee] at b
  obtain ⟨_,proof⟩ := cert
  obtain ⟨ctx,u,body,_,fit⟩ := b.bodyFits proof
  have one := (fit _ _ r.selected).runtimeExact rfl
  exact ⟨ctx,u,body,one,lastOfOnce one⟩

-- The table uses declaration order, the checked module uses newest first.
theorem selectedEntry (r : Reuse) {d items item t} (built : Built d items)
    (_range : r.callee < items.length)
    (found : items[items.length - 1 - r.callee]? = some item)
    (body : item.body = some t) (live : item.mode.live = true)
    (modes : params t = r.modes) :
    ∃ ctx u, Admit d ctx true (coreBody t) u ∧
      (u (ReuseSlot r)).get 1 = .once ∧ Last u (ReuseSlot r) := by
  obtain ⟨_,_,u,ad,_⟩ := (entryOK built found).body t body
  rw [live_consumes live] at ad
  exact selectedLast r ⟨u,ad⟩ modes

-- End-to-end source lemma for a match on the chosen argument, such as
-- Flow.flip. No user-supplied decomposition of the branch bill is required.
theorem selectedArms (r : Reuse) {d items item t key p m bs}
    (built : Built d items) (range : r.callee < items.length)
    (found : items[items.length - 1 - r.callee]? = some item)
    (body : item.body = some t) (live : item.mode.live = true)
    (modes : params t = r.modes)
    (shape : coreBody t = .elim key p m bs (.var (ReuseSlot r))) :
    ∃ ctx, ∀ arm ∈ bs, ∃ v, Admit d ctx true arm v ∧
      ∀ bits g sub, Frame d true bits g ctx sub (Asked ctx arm v) →
        Frame d true bits (g.set (ReuseSlot r) .absent) ctx sub (Asked ctx arm v) := by
  obtain ⟨ctx,u,ad,_,last⟩ := selectedEntry r built range found body live modes
  rw [shape] at ad
  refine ⟨ctx,?_⟩
  intro arm mem
  obtain ⟨v,ok,dead⟩ := elimLast ad last arm mem
  exact ⟨v,ok,fun _ _ _ fr => forgetSlot fr dead⟩

-- An exact input may be forwarded into an exact field. A reusable
-- field would charge many. The remaining fields cannot use that name.
theorem storedOnce {d s m ms i xs u}
    (args : Hands d s true (m::ms) (.var i::xs) u) (one : (u i).get 1 = .once)
    (live : m.live = true) :
    m.runtime = .once ∧ ∃ rest, Hands d s true ms xs rest ∧ (rest i).get 1 = .none := by
  cases args with
  | useCons head _ rest =>
    rw [Demand.input,live_consumes live] at head
    have paid := used.scale live (varPaid head)
    have split := (routeOnce one).resolve_right fun h => paid h.1
    exact ⟨(LinearMemory.cross split.1).1,_,rest,split.2⟩

-- The identity body has exact demand but still forwards its argument.
example (d : Fams) (s : Yuta.Admission.Scope) (slot : 0 < s.names.length) :
    Admit d s true (.var 0) (delta 0) ∧ (delta 0 0).get 1 = .once ∧
    disjoint (instantiate 2 [0] [⟨{src := single (site 1)},true,[1]⟩] []) [1] = false :=
  ⟨.useVar slot,by decide,by decide⟩

#print axioms storedOnce
#print axioms selectedArms

#print axioms splitLast
#print axioms elimLast
#print axioms afterUse
end AutoRegion
