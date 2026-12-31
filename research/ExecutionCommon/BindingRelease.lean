import BindingFlow

/-! Scope exit from the existing product interpretation. The indices are
de Bruijn positions, not physical addresses. No heap search or alias test. -/
namespace BindingRelease
open UK2 UK3 OneContext Yuta.Memory Yuta.Memory.Model Arena Arena.Pop Arena.Live
open ReadSub StockRoute BindingFlow Arena.OriginDrop

-- A compiler environment. There is no caller-provided list of owners.
abbrev ScopeCode := List Produced
def rights (xs : ScopeCode) := xs.map fun q => q.code.rights
def issued : ScopeCode → List Nat
  | [] => []
  | q::xs =>
    let older := (issued xs).map Nat.succ
    if q.fresh then 0::older else older

def generate (q : Output) (xs : ScopeCode) (r : Rho) (bs : Blocks) (rest : Stack) :=
  staticPlan q r bs rest (rights xs) (issued xs)

-- A machine operand for each binder. No address is consulted to decide
-- whether an instruction is emitted. Unused positions cannot be released.
def address : Value → Nat
  | .ptr i => i
  | _ => 0
def locations (vs : List Value) (j : Nat) := address (vs[j]?.getD .unit)

variable {xs : ScopeCode} {vs : List Value} {a z : History} {r : Rho} {rest : Stack}
  {store : Store} {H : Owner.Memory} {L : Owner.Tickets}
  {s : Param.Sig} {g : Ctx} {σ : UK3.Sub} {u : Uses} {x e : Expr} {b : Book}

-- Only proof data. The continuation predates the whole scope.
structure Valid (xs : ScopeCode) (vs : List Value) (a : History) (r : Rho)
    (rest : Stack) (store : Store) : Prop where
  older : Arena.Below rest a.length
  distinct : ((issued xs).map (locations vs)).Nodup
  live : ∀ j ∈ issued xs, Has store (locations vs j) ∧
    Born a r (rights xs) j (locations vs j) ∧ Arena.Below rest (locations vs j)

theorem empty (older : Arena.Below rest a.length) : Valid [] [] a r rest store :=
  ⟨older,by simp [issued],by simp [issued]⟩

theorem finish {D : Fams} {t tree bs} {c : Code D.sig g t}
    (ok : StockRoute.Ready (D := D) c u tree σ b r a bs rest store H L)
    (v : Valid xs vs a r rest store) :
    Safe (generate (emit c) xs r bs rest) (locations vs) D.sig (UK3.run σ t) store rest :=
  staticOK ok v.distinct v.live

theorem advance {q : Produced} {v : Value} {r' : Rho} {post : Store}
    (old : Valid xs vs a r rest store) (pre : a <+: z)
    (pres : ∀ i, Has store i → Has post i)
    (step : ∀ j i, Born a r (rights xs) j i → Born z r' (rights (q::xs)) (j+1) i)
    (new : q.fresh = true → ∃ i, v = .ptr i ∧ a.length ≤ i ∧ Has post i ∧
      Born z r' (rights (q::xs)) 0 i) :
    Valid (q::xs) (v::vs) z r' rest post := by
  have prior : ((issued xs).map Nat.succ).map (locations (v::vs)) =
      (issued xs).map (locations vs) := by
    rw [List.map_map]; rfl
  refine ⟨fun j h => Nat.lt_of_lt_of_le (old.older j h) pre.length_le,?_,?_⟩
  · rw [issued]; split
    · rename_i yes
      obtain ⟨i,rfl,lt,_⟩ := new yes
      rw [List.map_cons,prior,List.nodup_cons]
      refine ⟨?_,old.distinct⟩
      intro h
      obtain ⟨j,m,eq⟩ := List.mem_map.mp h
      change locations vs j = i at eq
      exact Nat.not_lt_of_ge lt (eq ▸ (old.live j m).2.1.origin.1)
    · rw [prior]; exact old.distinct
  · intro j mem
    have tail : j ∈ (issued xs).map Nat.succ →
        Has post (locations (v::vs) j) ∧
        Born z r' (rights (q::xs)) j (locations (v::vs) j) ∧
        Arena.Below rest (locations (v::vs) j) := by
      intro hm
      obtain ⟨k,m,rfl⟩ := List.mem_map.mp hm
      obtain ⟨live,born,lo⟩ := old.live k m
      exact ⟨pres _ live,step _ _ born,lo⟩
    rw [issued] at mem
    split at mem
    · rename_i yes
      rcases List.mem_cons.mp mem with rfl|m
      · obtain ⟨i,rfl,lt,live,born⟩ := new yes
        exact ⟨live,born,fun k e => Nat.lt_of_lt_of_le (old.older k e) lt⟩
      · exact tail m
    · exact tail mem


-- Evaluate a producer without releasing earlier bindings. At the common
-- exit all candidates are filtered using the result's read requirements.
def initial (q : Produced) (env : Rho) (bs : Blocks) (rest : Stack) (store : Store) :=
  Pop.frame store (startAt q.code [] env bs rest)

def evaluate (q : Produced) (env : Rho) (bs : Blocks) (rest : Stack) (store : Store) :=
  OriginDrop.run (StockRoute.program q.code env bs).blocks (initial q env bs rest store)

-- A binding consumes exactly its linear budget. Sharing carries no
-- private token; the region still has its allocation ticket.
theorem bind {D : Fams} {tr bs cost mask}
    (c : BindingFlow.Source D.sig g e)
    (input : Stock D.sig b g σ r cost mask)
    (ok : StockRoute.Ready (D := D) (codeOf c) u tr σ b (selectEnv mask r) a bs rest store H L)
    (prior : Valid xs vs a r rest store) :
    ∃ (b' : Book) (v : Value) (w : Expr) (z : History) (post : Store)
      (h : Owner.Memory) (l : Owner.Tickets) (f : Nat → List Nat) (N : Nat),
      Star (UK3.run σ e) w ∧ Points b' v w ∧ SoundBook D.sig b' ∧
      Owner.Tracks post h l ∧ Flow.Law (shareAt D.sig b'.ty) z f ∧
      (∀ n ≥ N, evaluate (produce c) (selectEnv mask r) bs rest store n =
        some (Pop.frame post (resumed z v rest []))) ∧
      ((produce c).fresh = true → ∃ i gen, v = .ptr i ∧ a.length ≤ i ∧
        l i = some gen ∧ (i ∈ Flow.issued (shareAt D.sig b'.ty) z.length ∨
          i ∈ Conserve.region (shareAt D.sig b'.ty) z.length)) ∧
      ∀ (m : YutaUsage.Grant) (A : Expr) (bill : Uses) (read : Yuta.Memory.ReadsAt),
        Bound D.sig b' m w (some ⟨m,v⟩) → Yuta.Memory.Mask bill read →
        YutaUsage.Fits m (bill 0) →
        Stock D.sig b' g σ (selectEnv mask r) (tail bill) (fun k => read (k+1)) →
        Param.Types D.sig [] w (UK3.run σ A) →
        let env := some (Slot.mk m v)::selectEnv mask r
        let ctx := Binder.mk m A::g
        Stock D.sig b' ctx (Compute.push σ w) env bill read ∧
        Param.Maps D.sig (Compute.push σ w) ctx [] ∧
        Conserve.due f bill env = Flow.held f [⟨m,v⟩] ++
          Conserve.due f (tail bill) (selectEnv mask r) ∧
        Valid (produce c::xs) (v::vs) z env rest post := by
  let env := selectEnv mask r
  let p := StockRoute.program (emit (codeOf c)) env bs
  have win : Window p bs (OriginDrop.code tr env bs).2 := by
    unfold p
    rw [emitted (codeOf c) ok.paid]
    simp only [StockRoute.program,plan,usage]
    exact fun _ _ _ => rfl
  have sound := ok.sound
  rw [emitted (codeOf c) ok.paid] at sound
  simp only [startAt,usage] at sound
  change Sound (entry a tr env bs rest) store at sound
  obtain ⟨b',v,w,z,ext,sb,red,pt,link,path,ev,_⟩ :=
    bodyWitness ok.tab ok.paid ok.stock ok.maps ok.book ok.checked win sound ok.link ok.order ok.caller
  have ord : Ordered z := (invariant path.trace (validOf sound ok.order)).1
  obtain ⟨f,law⟩ := Flow.derive ord link.records
  obtain ⟨post,h,l,N,last,auth,keep,run⟩ := runAll path.trace sound ok.tracks rfl
  have held : ∀ i, v = .ptr i → Has post i := by
    intro i eq
    obtain ⟨row,get,_⟩ := (exactGuard last).lookup i
      (.root (List.mem_map.mpr ⟨ret v,.head _,eq⟩))
    exact ⟨row,get⟩
  refine ⟨b',v,w,z,post,h,l,f,N,red,pt,sb,auth,law,?_,?_,?_⟩
  · intro n le
    have same : initial (produce c) env bs rest store = Pop.frame store (entry a tr env bs rest) := by
      change Pop.frame store (startAt (emit (codeOf c)) [] env bs rest) = _
      rw [emitted (codeOf c) ok.paid]
      simp only [startAt,usage]; rfl
    unfold evaluate
    rw [show selectEnv mask r = env from rfl,same]
    exact run n le
  · intro yes
    obtain ⟨i,eq,lt⟩ := producedFresh c ok.paid ev yes
    obtain ⟨gen,ticket⟩ := (auth.2 i).mp (held i eq)
    have small : i < z.length := by rw [link.size]; exact pt.2 i eq
    refine ⟨i,gen,eq,ok.link.size ▸ lt,ticket,?_⟩
    by_cases sh : shareAt D.sig b'.ty i
    · right; simp [Conserve.region,sh,small]
    · left; simp [Flow.issued,sh,small]
  · intro m A bill read arg maskOK fits caps typed
    obtain ⟨stock,maps,_,_⟩ := StockRoute.bind (ns := rights xs) (codeOf c) ok.paid input ev
      ok.link.size link.size path.grows ok.order ord link arg maskOK fits caps ok.maps typed
    refine ⟨stock,maps,Conserve.binder arg fits law.shared,?_⟩
    apply advance prior path.grows
    · intro i old
      rw [auth.2,keep _ old]
      exact (ok.tracks.2 _).mp old
    · intro j i prev
      exact Born.step (codeOf c) prev ok.paid input ev ok.link.size path.grows ok.order ord link
    · intro yes
      obtain ⟨i,eq,lt⟩ := producedFresh c ok.paid ev yes
      exact ⟨i,eq,ok.link.size ▸ lt,held i eq,Born.here ord input arg eq lt link.size⟩


-- Remove all selected generation tickets, including ones held by the region.
theorem cancelled (ids : List Nat) (l : Owner.Tickets) (i : Nat) :
    Uniqueness.returnRights ids l i = if i ∈ ids then none else l i := by
  induction ids generalizing l with
  | nil => simp [Uniqueness.returnRights]
  | cons j js ih =>
    change Uniqueness.returnRights js (Research.Ownership.put l j none) i = _
    rw [ih]
    simp only [Research.Ownership.put,List.mem_cons]
    by_cases eq : i = j <;> simp [eq]

-- The scope theorem does not require a balance on an arbitrary caller.
-- When the caller is part of a balanced run, also recover the Flow audit.
theorem discharge {D : Fams} {t tree bs} {c : Code D.sig g t}
    (ok : StockRoute.Ready (D := D) c u tree σ b r a bs rest store H L)
    (prior : Valid xs vs a r rest store) :
    let q := generate (emit c) xs r bs rest
    let ids := q.ids.map (locations vs)
    ∃ post v z w b' N,
      Star (UK3.run σ t) w ∧ Points b' v w ∧
      Sound (resumed z v rest []) post ∧
      (∀ n ≥ N, q.run (locations vs) store n = some (Pop.frame post (resumed z v rest []))) ∧
      ∀ i ∈ ids, ¬Has post i ∧
        (∀ d, Trace q.program.blocks (resumed z v rest []) d → ¬Visible d i) ∧
        ∀ share f past, Flow.Law share z f → Arena.Valid (resumed z v rest []) →
          Conserve.AllOnce share f (resumed z v rest []) past → i < z.length →
          (¬share i → i ∈ past) ∧ (share i → i ∈ Conserve.region share z.length) := by
  intro q ids
  obtain ⟨b',v,w,z,pre,h,l,N,red,pt,_,sound,auth,future,run⟩ := finish ok prior
  refine ⟨_,v,z,w,b',N,red,pt,sound,run,?_⟩
  intro i mem
  refine ⟨?_,future i mem,?_⟩
  · intro hit
    obtain ⟨gen,live⟩ := (auth.2 i).mp hit
    rw [cancelled,ite_eq_left mem] at live
    contradiction
  · intro share f past law valid count lt
    exact ⟨fun priv => (Flow.lastRead (Conserve.allIff.mp count) law valid
      (List.prefix_refl _) lt priv).mpr (future i mem _ .nil),
      fun shared => by simp [Conserve.region,shared,lt]⟩

-- An erased binder keeps its de Bruijn position, never a claim.
def hole : Produced := ⟨.imm,fun _ => zero⟩
theorem skip (old : Valid xs vs a r rest store) :
    Valid (hole::xs) (.unit::vs) a (none::r) rest store :=
  advance old (List.prefix_refl _) (fun _ h => h)
    (fun _ _ h => Born.skip h) (by intro h; contradiction)

-- Entry for open producer expressions. Reuse WalkWith and the same funded
-- substitution that ReadSub obtains from the checked module.
open Param
def checkAt {D : Fams} {S : Scope} (tab : Tabled D)
    (ctx : Fused.Context BindingFlow.target D S) (t a : Expr) : Option Produced :=
  match Fused.check (src := BindingFlow.target) tab ctx.known ctx.env t a with
  | .no _ => none
  | .yes o => some (produce o.term)

theorem checkAtOK {D S} {tab : Tabled D} {ctx : Fused.Context BindingFlow.target D S}
    {t a q} (money : Funded D S) (hit : checkAt tab ctx t a = some q) :
    ∃ u tr, ∃ c : BindingFlow.Source D.sig S.ctx (S.at_ t),
      Spends (flat D.sig) S.ctx (S.at_ t) u ∧
      Paid (flat D.sig) S.ctx (S.at_ t) tr u ∧ produce c = q := by
  unfold checkAt at hit
  split at hit
  · contradiction
  · rename_i o _
    cases hit
    obtain ⟨F,pay,budget⟩ := money
    have T := tab.table.2
    obtain ⟨bill,sp,_⟩ := o.checked.admit.pays T.ready rfl ⟨_,o.checked.typed⟩ pay
      (Usage.upperBudget (budget_iff.mpr o.checked.budget))
      (Usage.upperBudget (budget_iff.mpr (budget _ o.checked.budget)))
    obtain ⟨tr,paid⟩ := erasePaid (by simp [flat,T.closed]) sp
    exact ⟨bill,tr,o.term,sp,paid,rfl⟩

#print axioms bind
#print axioms finish
#print axioms discharge
#print axioms skip
#print axioms checkAtOK
end BindingRelease

