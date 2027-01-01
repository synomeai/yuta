import Yuta.Ownership_ExecutionIssuedParallel

namespace Yuta.Admission.SeqIssue
open Yuta.Term Yuta.Metatheory Yuta.Typing Surface.Machine WalkWith Yuta.Decision.Total.Via IssuedOnly
open Research.Ownership (Addr Rights Heap active)
open YutaUsage (Grant Q)
open Yuta.Decision.Total (Rule yields Via)
variable {D : Fams} {S : Scope} {t : Expr}
variable (L : Rights) (owner : Addr → Option Nat)

/-- Logical invariant only. The list contains actual per-child subheaps.
Intermediate tails need not exhaust the outer linear budget. -/
def Covers (u : Uses) (rs : List Rights) : Prop :=
  ∀ p, (∀ j, owner p = some j → (u j).get 1 ≠ .many) →
    rs.filterMap (fun r => r p) = (Ledger.piece L owner u p).toList

theorem nil : Covers L owner zero [] := by
  intro p _
  cases e : owner p <;> simp [Ledger.piece,e,zero,show (0 : Count).get 1 = 0 from rfl]

theorem cons {v : Uses} {rs} (u : Uses) (h : Covers L owner v rs) :
    Covers L owner (plus u v) (Ledger.piece L owner u :: rs) := by
  intro p cap
  have sub : ∀ j, owner p = some j → (v j).get 1 ≠ .many := by
    intro j e
    have k := cap j e
    change (u j).get 1 + (v j).get 1 ≠ .many at k
    revert k
    cases (u j).get 1 <;> cases (v j).get 1 <;> decide
  rw [List.filterMap_cons,h p sub]
  cases e : owner p with
  | none => simp [Ledger.piece,e]
  | some j =>
    have k := cap j e
    change (u j).get 1 + (v j).get 1 ≠ .many at k
    simp only [Ledger.piece,e,plus,show (u j + v j).get 1 = (u j).get 1 + (v j).get 1 from rfl]
    cases L p <;>
    cases a : (u j).get 1 <;> cases b : (v j).get 1 <;>
      rw [a,b] at k <;> first | contradiction | rfl

abbrev bill {α : Type} (z : {p : Uses × α × List Rights // Covers L owner p.1 p.2.2}) := z.val.1
abbrev Out (α : Type) (p : Rule Uses) := Via (bill (α := α) L owner) p

def two {α : Type} (u v : Uses) (c : α) :
    Out L owner α (yields (plus u v)) :=
  done ⟨(plus u v,c,[Ledger.piece L owner u, Ledger.piece L owner v]),
    cons L owner u (by simpa only [plusZero] using cons L owner v (nil L owner))⟩ rfl

variable (ok : Ready D.sig) (w : Formed D.sig S.ctx)
abbrev Written (D : Fams) (S : Scope) (x : Expr) := Direct.Output D.sig S x

/-- Observe an already checked child in either kernel representation.
No walk over its syntax. -/
def premise (g : Good D S t) (live : Bool) : Via id (Admit D S live t) :=
  let child : Walk D S t := .yes g
  ⟨child.bill live,fun _ => by
    rw [Option.map_id,id_eq,child.bill_iff]
    exact and_iff_right g.has⟩

def pack {a x y b c A B} (j : Join (S.at_ a) (.sigma b c A B))
    (ty : Good D S a) (l : Visit D S x) (r : Visit D S y) (live : Bool) :
    Out L owner (Written D S (.pack a x y)) (Admit D S live (.pack a x y)) :=
  recast (seq (premise ty false) fun _ _ _ =>
    seq (premise l.good (live && b.consumes)) fun _ u _ =>
    seq (premise r.good (live && c.consumes)) fun _ v _ =>
    guardR (givesAt ok w b l.eq ⟨_,l.typed⟩) fun _ =>
    guardR (givesAt ok w c r.eq ⟨_,r.typed⟩) fun _ =>
    two L owner (times b.weight u) (times c.weight v)
      (Direct.pack j l.code.get r.code.get)) (by
    intro z
    constructor
    · rintro ⟨_,p,_,q,_,s,g,h,e⟩
      unfold yields at e; subst e
      exact .usePack j p q s g h
    · intro h
      cases h with
      | usePack j' p q s g h =>
        obtain ⟨rfl,rfl,_⟩ := (j.symm.trans j').sigma
        exact ⟨_,p,_,q,_,s,g,h,rfl⟩)

def app {f x k b A B} (no : IsLambda f = false)
    (j : Types D.sig S.ctx (S.at_ f) (.pi k b A B))
    (l : Visit D S f) (r : Visit D S x) (live : Bool) :
    Out L owner (Written D S (.app f x)) (Admit D S live (.app f x)) :=
  recast (seq (premise l.good live) fun _ u _ =>
    seq (premise r.good (live && b.consumes)) fun _ v _ =>
    guardR (givesAt ok w b r.eq ⟨_,r.typed⟩) fun _ =>
    two L owner u (times b.weight v)
      (Direct.app no j l.code.get r.code)) (by
    intro z
    constructor
    · rintro ⟨_,p,_,q,g,e⟩
      unfold yields at e; subst e
      exact .useApp no j p q g
    · intro h
      cases h with
      | useRedex => cases no
      | useApp _ j' p q g =>
        obtain ⟨_,rfl,_⟩ := (Yuta.Typing.typeUnique j j').pi
        exact ⟨_,p,_,q,g,rfl⟩)

def hands (live : Bool) : (ms : List Grant) → {xs : List Expr} → Each (Visit D S) xs →
    Out L owner (Each (Written D S) xs) (Hands D S live ms xs)
  | [],_,.nil => recast (done (x := zero) ⟨(zero,.nil,[]),nil L owner⟩ rfl) fun z =>
      ⟨fun e => by unfold yields at e; subst e; exact .useNil,fun h => by cases h; rfl⟩
  | [],_,.cons _ _ | _::_,_,.nil => impossible fun _ h => nomatch h
  | b::ms,_,.cons x xs => recast (seq (premise x.good (live && b.consumes)) fun _ u _ =>
      guardR (givesAt ok w b x.eq ⟨_,x.typed⟩) fun _ =>
      seq (hands live ms xs) fun rest v e =>
      done (x := plus (times b.weight u) v)
        ⟨(plus (times b.weight u) v, .cons x.code.get rest.val.2.1,
          Ledger.piece L owner (times b.weight u) :: rest.val.2.2),
          cons L owner _ (by subst v; exact rest.property)⟩ rfl) fun z =>
      ⟨fun ⟨_,p,g,_,q,e⟩ => by unfold yields at e; subst e; exact .useCons p g q,
       fun h => by cases h with | useCons p g q => exact ⟨_,p,g,_,q,rfl⟩⟩

def node {k i xs f row} (found : D.sig.find k = some f) (tag : f.shape.rows[i]? = some row)
    (vs : Each (Visit D S) xs) (live : Bool)
    (filled : Decidable (Filled D.sig S.ctx (D.need k) (xs.map S.at_))) :
    Out L owner (Written D S (.intro k i xs)) (Admit D S live (.intro k i xs)) :=
  recast (seq (hands L owner ok w live ((row.fields.map (Field.binding k)).map Binder.mode) vs)
    fun args u e => guardR filled fun _ =>
      done (x := u) ⟨(u,Direct.node found tag args.val.2.1,args.val.2.2),
        by subst u; exact args.property⟩ rfl) (by
    intro z
    constructor
    · rintro ⟨_,p,g,e⟩
      unfold yields at e; subst e
      exact .useIntro found tag p g
    · intro h
      cases h with
      | useIntro a b p g =>
        cases Option.some.inj (found.symm.trans a)
        cases Option.some.inj (tag.symm.trans b)
        exact ⟨_,p,g,rfl⟩)

/-- Close only a complete frame. No ticket is committed during speculation. -/
def close {α} (v : Out L owner α (Admit D S true t)) :
    Out L owner α (fun u => Admit D S true t u ∧ Budget S.frame u) :=
  recast (seq v fun p u e => guardR (budgetR S.frame u) fun _ =>
    done (x := u) p e.symm) fun _ =>
      ⟨fun ⟨_,a,b,e⟩ => by unfold yields at e; subst e; exact ⟨a,b⟩,
        fun ⟨a,b⟩ => ⟨_,a,b,rfl⟩⟩

theorem agrees {α} (v : Out L owner α (Admit D S true t))
    (q : Visit D S t) :
    (close L owner v).run.isSome = q.issue.isSome := by
  apply Bool.eq_iff_iff.mpr
  rw [Visit.issue_iff]
  have e := (close L owner v).iff_run
  simp only [← e,Option.isSome_iff_exists]
  cases (close L owner v).run <;> simp

theorem exactTickets {α} (v : Out L owner α (Admit D S true t))
    {p} (hit : (close L owner v).run = some p)
    (valid : ∀ a j, owner a = some j → S.names[j]? = some (.linear))
    {rs} (perm : p.val.2.2.Perm rs) (a : Addr) :
    rs.filterMap (fun r => r a) = (Ledger.privatePart L owner a).toList := by
  have cap := ((close L owner v).iff_run _ |>.mp (by rw [hit]; rfl)).2
  have one : ∀ j, owner a = some j → (p.val.1 j).get 1 = .once := by
    intro j e
    have z := (cap j ⟨.linear,.univ 0⟩ (by simp [Scope.frame,valid a j e])).exact rfl
    change p.val.1 j = _ at z
    rw [z]; rfl
  have h := p.property a (fun j e => by rw [one j e]; decide)
  have m := perm.filterMap (fun r => r a)
  rw [h] at m
  cases e : owner a with
  | none => simp [Ledger.piece,Ledger.privatePart,e] at m ⊢; exact m
  | some j =>
    simp [Ledger.piece,Ledger.privatePart,e,one j e,show (0 : Q) = .none from rfl] at m ⊢
    cases f : L a <;> simp [f] at m ⊢ <;> first | exact m | exact m.symm

theorem generated (v : Out L owner (Written D S t) (Admit D S true t))
    {p} (hit : (close L owner v).run = some p) (l rev n g) :
    let c := p.val.2.1.code l
    Emits D.sig S l t c ∧ Fork.parallelAt rev n g c = evalAt n g c ∧
    Admit D S true t p.val.1 ∧ Budget S.frame p.val.1 :=
  ⟨p.val.2.1.emits _, Fork.parallel_eq ..,
   ((close L owner v).iff_run _).mp (by rw [hit]; rfl)⟩

/-- The typed boundary is separate from the usage premise. Force neither
the parent nor its instruction on type failure. -/
def checked {a : Expr} (ty : TypeOf D.sig S.ctx a)
    (ans : Answer D.sig S.ctx (S.at_ t))
    (make : Unit → Out L owner (Written D S t) (Admit D S true t)) :
    Out L owner (Written D S t)
      (fun u => Types D.sig S.ctx (S.at_ t) a ∧ Admit D S true t u ∧ Budget S.frame u) :=
  guardR (against ok w ty ans) fun _ => close L owner (make ())

theorem typed_iff {a} (ty : TypeOf D.sig S.ctx (S.at_ a))
    (shown : ∃ u, Admit D S false a u)
    (ans : Answer D.sig S.ctx (S.at_ t))
    (make : Unit → Out L owner (Written D S t) (Admit D S true t)) :
    (checked L owner ok w ty ans make).run.isSome = true ↔ CheckedTerm D S t a := by
  let v := checked L owner ok w ty ans make
  change v.run.isSome = true ↔ _
  constructor
  · intro hit
    obtain ⟨p,e⟩ := Option.isSome_iff_exists.mp hit
    obtain ⟨j,h,b⟩ := (v.iff_run _).mp (by rw [e]; rfl)
    exact ⟨ty,shown,_,j,h,b⟩
  · rintro ⟨_,_,u,h⟩
    have e := (v.iff_run u).mpr ⟨h.typed,h.admit,h.budget⟩
    cases q : v.run with
    | some => rfl
    | none => rw [q] at e; contradiction

#print axioms pack
#print axioms app
#print axioms node
#print axioms typed_iff
#print axioms generated
#print axioms exactTickets
end Yuta.Admission.SeqIssue

namespace Yuta.Admission.SeqIssue
open Yuta.Term Yuta.Metatheory Yuta.Typing Surface.Machine WalkWith IssuedOnly
open Yuta.Decision.Total (Via)
open Research.Ownership (Addr Rights)
open YutaUsage (Grant)
variable {D : Fams} {S : Scope} {L : Rights} {owner : Addr → Option Nat}

/-- The actual order is left/right even though conservation alone would
also hold for a swapped allocation. -/
theorem two_order {α} (x y : Uses) (c : α) :
    (two L owner x y c).run.map Subtype.val =
      some (plus x y,c,[Ledger.piece L owner x, Ledger.piece L owner y]) := rfl

private theorem seq_run {α β γ δ : Type} {f : β → α} {g : δ → γ}
    {p : α → Prop} {q : α → γ → Prop} (a : Via f p)
    (b : (y : β) → (x : α) → x = f y → Via g (q x)) :
    (a.seq b).run = a.run.bind (fun y => (b y (f y) rfl).run) := by
  cases a with | mk r _ => cases r <;> rfl

/-- Every successful field step assigns the weighted demand to this
child and passes the suffix unchanged, including its code order. -/
theorem field_order (ok : Ready D.sig) (w : Formed D.sig S.ctx) (live : Bool)
    {x xs} (b : Grant) (ms : List Grant) (v : Visit D S x) (vs : Each (Visit D S) xs)
    {p} (h : (hands L owner ok w live (b::ms) (.cons v vs)).run = some p) :
    ∃ u tail, Admit D S (live && b.consumes) x u ∧
      (hands L owner ok w live ms vs).run = some tail ∧
      p.val.1 = plus (times b.weight u) tail.val.1 ∧
      p.val.2.1 = .cons v.code.get tail.val.2.1 ∧
      p.val.2.2 = Ledger.piece L owner (times b.weight u) :: tail.val.2.2 := by
  rw [hands] at h
  simp only [Via.recast,seq_run,Option.bind_eq_some_iff] at h
  obtain ⟨u,hu,h⟩ := h
  unfold Via.guardR Via.under at h
  split at h
  · simp only [seq_run,Option.bind_eq_some_iff,Via.done,Option.some.injEq] at h
    obtain ⟨r,hr,e⟩ := h
    cases e
    exact ⟨u,r,((premise v.good _).iff_run u).mp (by rw [hu]; rfl),hr,rfl,rfl,rfl⟩
  · cases h

#print axioms field_order
end Yuta.Admission.SeqIssue
