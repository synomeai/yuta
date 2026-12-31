import TicketSplit

/-! A proof-only projection of original producer expressions.
The executable implementation still uses the existing Fused output.
A ticket is a guarantee of freshness, not a census of heap allocations. -/
namespace TicketContext
open UK2 UK3 Param OneContext Yuta.Memory Yuta.Memory.Model
open BindingFlow (Produced Source produce)
open BindingRelease (ScopeCode issued locations)
open TicketSplit (pay env tag)
open Arena Arena.Pop

-- Freshness of the returned shell. No use count or binder mode is a
-- substitute for the introduction rule that produced it.
noncomputable def born : Expr → Bool
  | .lam .. | .pack .. | .intro .. => true
  | .split _ _ body => born body
  | _ => false

theorem origin {d g t tr u} (h : Paid d g t tr u) :
    born t = (BindingFlow.birth.eval tr : Bool) := by
  induction h using Paid.rec
    (motive_2 := fun _ _ _ _ _ _ => True)
    (motive_3 := fun _ _ _ _ _ _ _ => True) with
  | split _ _ _ _ _ _ _ ih => exact ih
  | imm tree => cases tree <;> rfl
  | _ => first | rfl | trivial

theorem projection {s g t tr u} (c : Source s g t) (p : Paid (flat s) g t tr u) :
    (produce c).fresh = born t := by
  unfold produce
  rw [← c.atId p.tree, (BindingFlow.result tr).2.2, origin p]

theorem checked {D S} {tab : Tabled D} {ctx : Fused.Context BindingFlow.target D S}
    {t a q} (money : ReadSub.Funded D S)
    (hit : BindingRelease.checkAt tab ctx t a = some q) :
    q.fresh = born (S.at_ t) := by
  obtain ⟨_,_,c,_,p,rfl⟩ := BindingRelease.checkAtOK money hit
  exact projection c p

-- Newest first. Each term was checked in the context of its older siblings.
-- None denotes the pre-existing BindingRelease.hole for an erased position.
abbrev Producers := List (Option Expr)
noncomputable def keys : Producers → List Nat
  | [] => []
  | t::ts =>
    let prior := (keys ts).map Nat.succ
    if t.any born then 0::prior else prior

def Sources (s : Sig) : Ctx → Producers → ScopeCode → Prop
  | [], [], [] => True
  | _::g, some t::ts, q::qs =>
    (∃ u tr, ∃ c : Source s g t,
      Spends (flat s) g t u ∧ Paid (flat s) g t tr u ∧ produce c = q) ∧ Sources s g ts qs
  | _::g, none::ts, q::qs => q = BindingRelease.hole ∧ Sources s g ts qs
  | _,_,_ => False

variable {s : Sig} {g : Ctx} {ts : Producers} {qs : ScopeCode}

theorem extend {D S} {tab : Tabled D} {ctx : Fused.Context BindingFlow.target D S}
    {t a q} (money : ReadSub.Funded D S)
    (hit : BindingRelease.checkAt tab ctx t a = some q)
    (old : Sources D.sig S.ctx ts qs) (b : Binder) :
    Sources D.sig (b::S.ctx) (some (S.at_ t)::ts) (q::qs) :=
  ⟨BindingRelease.checkAtOK money hit,old⟩

theorem derived (h : Sources s g ts qs) : issued qs = keys ts := by
  induction g generalizing ts qs with
  | nil => cases ts <;> cases qs <;> simp [Sources] at h <;> rfl
  | cons b g ih =>
    cases ts with
    | nil => simp [Sources] at h
    | cons t ts =>
      cases qs with
      | nil => simp [Sources] at h
      | cons q qs =>
        cases t with
        | none =>
          obtain ⟨rfl,old⟩ := h
          change (issued qs).map Nat.succ = (keys ts).map Nat.succ
          rw [ih old]
        | some t =>
          obtain ⟨⟨_,_,c,_,p,rfl⟩,old⟩ := h
          rw [issued,keys,projection c p,ih old]
          rfl


noncomputable def context (ts : Producers) := env (keys ts)

theorem allRights (h : Sources s g ts qs) :
    Conserve.rights tag (context ts) = issued qs := by
  rw [derived h]
  exact (TicketSplit.exact (fun _ => true) (keys ts)).2.2

theorem alias (i : Nat) :
    keys (some (.var i)::ts) = (keys ts).map Nat.succ := rfl

theorem distinct (ps : Producers) : (keys ps).Nodup := by
  induction ps with
  | nil => exact List.nodup_nil
  | cons t ps ih =>
    have step : ((keys ps).map Nat.succ).Nodup := ih.map Nat.succ (fun _ _ ne eq => ne (Nat.succ.inj eq))
    rw [keys]
    dsimp only
    split
    · exact List.nodup_cons.mpr ⟨by simp,step⟩
    · exact step

open InlineRelease (chosen Guard)
open TicketSplit (gate)
open Arena.Conserve (rights due residual)

theorem partition (h : Sources s g ts qs) (keep later : Guard) :
    let ids := (keys ts).filter fun j => keep (ContextRelease.routes qs j)
    let p := fun j => !(later (ContextRelease.routes qs j))
    let u := pay p ids
    chosen qs (gate keep later).1 = due tag u (env ids) ∧
    chosen qs (gate keep later).2 = rights tag (residual u (env ids)) ∧
    (chosen qs (gate keep later).1 ++ chosen qs (gate keep later).2).Perm ids := by
  intro ids p u
  have eq : chosen qs keep = ids := by unfold chosen; rw [derived h]
  have sp := TicketSplit.specialize qs keep later
  dsimp only at sp
  rw [eq] at sp
  exact sp

theorem live {vs a r rest store} (h : Sources s g ts qs)
    (ok : BindingRelease.Valid qs vs a r rest store) :
    ((keys ts).map (locations vs)).Nodup ∧ ∀ j ∈ keys ts,
      Pop.Has store (locations vs j) ∧
      StockRoute.Born a r (BindingRelease.rights qs) j (locations vs j) ∧
      Arena.Below rest (locations vs j) := by
  rw [← derived h]
  exact ⟨ok.distinct,ok.live⟩


open ReadSub Arena.OriginDrop Arena.Live
theorem allocated {D : Fams} {e b σ r cost mask u tr a bs rest store H L vs}
    (c : Source D.sig g e)
    (input : Stock D.sig b g σ r cost mask)
    (ok : StockRoute.Ready (D := D) (BindingFlow.codeOf c) u tr σ b
      (selectEnv mask r) a bs rest store H L)
    (prior : BindingRelease.Valid qs vs a r rest store)
    (yes : born e = true) :
    ∃ (z : History) (post : Store) (h : Owner.Memory) (l : Owner.Tickets)
      (i gen N : Nat), Owner.Tracks post h l ∧ a.length ≤ i ∧ l i = some gen ∧
      ∀ n ≥ N, BindingRelease.evaluate (produce c) (selectEnv mask r) bs rest store n =
        some (Pop.frame post (resumed z (.ptr i) rest [])) := by
  obtain ⟨_,v,_,z,post,h,l,_,N,_,_,_,own,_,run,new,_⟩ :=
    BindingRelease.bind c input ok prior
  obtain ⟨i,gen,rfl,age,ticket,_⟩ := new ((projection c ok.paid).trans yes)
  exact ⟨z,post,h,l,i,gen,N,own,age,ticket,run⟩

end TicketContext

namespace TicketContext
open UK2 UK3 Yuta.Memory

-- Pointwise characterization independent of compilation and the store.
theorem position (ts : Producers) (i : Nat) :
    i ∈ keys ts ↔ ∃ t, ts[i]? = some (some t) ∧ born t = true := by
  induction ts generalizing i with
  | nil => simp [keys]
  | cons t ts ih =>
    cases t with
    | none => cases i <;> simp [keys,ih]
    | some t => cases b : born t <;> cases i <;> simp [keys,b,ih]

theorem paidAt {ts : Producers} {i : Nat} {d g t tr u}
    (atPos : ts[i]? = some (some t)) (p : Paid d g t tr u) :
    i ∈ keys ts ↔ (BindingFlow.birth.eval tr : Bool) = true := by
  rw [position,atPos,← origin p]
  simp <;> rfl

end TicketContext
