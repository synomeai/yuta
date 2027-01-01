import Tests.ContextExchange
import Yuta.Surface_Entry
import Yuta.Surface_Observation

/-! **The premises of the main theorems can be met.** Each `def` below ends with
the theorem applied to closed declarations, so its type is the conclusion, with
no premise left. A premise that a decision procedure settles is taken from the
proof that the procedure returns; `#guard` runs it and says that there is one.
What is not decided is proved here. -/
namespace Tests.Witnesses
open Yuta.Term Yuta.Term.Expr Yuta.Metatheory YutaUsage Yuta.Typing Yuta.Admission Yuta.Admission.Many
open Tests.ContextExchange

/-! ### A module with holes -/

structure Checked (D : Fams) (is : List Yuta.Admission.Item) extends Prepared D is where
  known : Known D (scope is)

def checked {D : Fams} (ok : Ready D.sig) : (is : List Yuta.Admission.Item) → Option (Checked D is)
  | [] => some ⟨.nil,.empty⟩
  | i::is => do
    let c ← checked ok is
    match Yuta.Admission.step ok c.known i with
    | .no _ => none
    | .yes valid _ eq known saved =>
      some ⟨c.toPrepared.cons valid (saved rfl),show Known D ((scope is).add i) from eq ▸ known⟩

def accepted {D : Fams} (ok : Ready D.sig) {S} (n : Known D S) (t a : Expr) : Option (PLift (∃ u, TermOK D S t a u)) :=
  match termR ok n t a with
  | .isTrue h => some ⟨h.2.2⟩
  | .isFalse _ => none

def same {α} [BEq α] [LawfulBEq α] (x y : α) : Option (PLift (x = y)) :=
  if h : (x == y) = true then some ⟨eq_of_beq h⟩ else none

/-- One term of the empty context: what `Moved` asks for one variable. -/
structure Fits_ (D : Fams) (m : Grant) (t a : Expr) : Prop where
  typed : Types D.sig [] t a
  shown : Shown D [] t
  gives : Gives D.sig [] m t


def fits {D : Fams} (T : Yuta.Admission.Table D) (m : Grant) (t a : Expr) : Option (PLift (Fits_ D m t a)) := do
  let ⟨h⟩ ← accepted T.ready (Known.empty (D := D)) t a
  -- Neither has a `(λ x. e) t`, which would stand for its result.
  let ⟨et⟩ ← same (({} : Scope).at_ t) t
  let ⟨ea⟩ ← same (({} : Scope).at_ a) a
  have j : Types D.sig [] t a := by obtain ⟨_,h⟩ := h; have := h.typed; rwa [et,ea] at this
  have s : Shown D [] t := by
    obtain ⟨_,h⟩ := h
    have := h.admit.shown T.ready (Built.stands T .nil) ⟨_,h.typed⟩
    rwa [et] at this
  match givesR T.ready .nil m ⟨_,j⟩ with
  | .isTrue g => some ⟨j,s,g⟩
  | .isFalse _ => none

/-- `s` fills the context `g` with closed terms. -/
def moved {D : Fams} (T : Yuta.Admission.Table D) (s : Sub) : (g : Ctx) → (n : Nat) →
    Option (PLift (∀ i b, g[i]? = some b → Fits_ D b.mode (s (n+i)) (run s (lift (n+i+1) b.ty))))
  | [],_ => some ⟨fun _ _ h => by simp at h⟩
  | b::g,n => do
    let ⟨h⟩ ← fits T b.mode (s n) (run s (lift (n+1) b.ty))
    let ⟨k⟩ ← moved T s g (n+1)
    some ⟨fun i c e => match i,e with
      | 0,e => by cases e; exact h
      | i+1,e => by have := k i c e; rwa [Nat.add_right_comm] at this⟩

theorem movedOf {D : Fams} {s g} (h : ∀ i b, g[i]? = some b → Fits_ D b.mode (s (0+i)) (run s (lift (0+i+1) b.ty))) : Moved D s g [] := by
  simp only [Nat.zero_add] at h
  refine ⟨fun i b e => (h i b e).typed,.nil,fun i m => ?_,fun i l => (h i _ (List.getElem?_eq_getElem l)).shown⟩
  unfold marks at m
  split at m
  · rename_i b e; exact (h i b e).gives (by simpa using m)
  · cases m

deriving instance ReflBEq, LawfulBEq for Yuta.Term.Binder
deriving instance ReflBEq, LawfulBEq for Yuta.Term.Field
deriving instance ReflBEq, LawfulBEq for Yuta.Term.Row
deriving instance ReflBEq, LawfulBEq for Yuta.Term.Family
deriving instance ReflBEq, LawfulBEq for Yuta.Typing.Decl

theorem founds {D : Fams} (l : Log D) : Declared D.sig ∧ Yuta.Admission.Table D := l.tabled.table

/-- `Many.modules`, and with it `Many.interchange` and `Many.abstraction`: the
counters modulo 2 and modulo 4 give the client one answer. -/
def exchange : Option (PLift (∃ (D : Fams) (v : _), ∀ i, Shows D.sig.fams v (erase (((scope items).map (code i) []).at_ client)))) := do
  let ⟨D,l⟩ ← table
  have T := (founds l).2
  let c ← checked T.ready items
  let ⟨ok⟩ ← accepted T.ready c.known client B
  let ⟨f⟩ ← moved T (code false) (scope items).ctx 0
  let ⟨t⟩ ← moved T (code true) (scope items).ctx 0
  let ⟨b⟩ ← same (D.sig.fams.find "B") (some bits)
  if first : firstOrder D.sig.fams "B" = true then
      some ⟨by
        obtain ⟨_,ok⟩ := ok
        obtain ⟨v,h,_⟩ := oneAnswer T (founds l).1 b c.built (fun i => by cases i <;> exact movedOf ‹_›) first ok
        exact ⟨D,v,h⟩⟩
  else none
#guard exchange.isSome

/-! ### Filling, safety and canonical forms -/

/-- The counter with its state filled by `B`, the rest still holes. -/
def filled : Option (PLift (∃ D : Fams, ∃ t u, TermOK D (scope (items.take 3 ++ [⟨.copied,univ 0,some B⟩])) t B u)) := do
  let ⟨D,l⟩ ← table
  have T := (founds l).2
  let c ← checked T.ready items
  let ⟨ok⟩ ← accepted T.ready c.known client B
  match itemR T.ready (Known.empty (D := D)) ⟨.copied,univ 0,some B⟩ with
  | .isTrue h => some ⟨by
      obtain ⟨u,ok⟩ := ok
      -- `Built.fill` and `TermOK.fill`.
      have b : Built D (items.take 3 ++ ⟨.copied,univ 0,none⟩::[]) := c.built
      have := (b.fill T h).1
      exact ⟨D,client,u,TermOK.fill T b h ok⟩⟩
  | .isFalse _ => none
#guard filled.isSome

/-- `zero := tag 0`, then `next : B → B`, all with bodies. -/
def closed_ : List Yuta.Admission.Item := [⟨many,.pi .many many B B,some (code false 1)⟩,⟨many,B,some (tag "B" 0)⟩]
def closedClient : Expr := .app (.var 0) (.var 1)

theorem whole : Whole closed_ := by simp [Whole,closed_]

/-- `Built.canonical`; `Built.safe` with the same premises. -/
def value : Option (PLift (∃ (D : Fams) (v : Expr), Star ((scope closed_).at_ closedClient) v ∧ Value D.sig ((scope closed_).at_ B) v)) := do
  let ⟨D,l⟩ ← table
  have T := (founds l).2
  let c ← checked T.ready closed_
  let ⟨ok⟩ ← accepted T.ready c.known closedClient B
  some ⟨by
    obtain ⟨_,ok⟩ := ok
    have := c.built.safe T ok .refl
    obtain ⟨v,h⟩ := Built.canonical T (founds l).1 whole ok
    exact ⟨D,v,h⟩⟩
#guard value.isSome

/-- `Built.consistent`: `V` is a declared type without constructors, over the same module. -/
def nothing : Yuta.Typing.Decl := ⟨"V",0,some [],[],[]⟩
def empty : Option (PLift (∃ D : Fams, Built D closed_ ∧ ∀ t u, ¬ TermOK D (scope closed_) t (.fam "V" []) u)) := do
  let ⟨_,l⟩ ← table
  let .isTrue ok := dataR (founds l).1 nothing [] | none
  let l := l.push nothing [] ok
  have T := (founds l).2
  let c ← checked T.ready closed_
  let ⟨f⟩ ← same ((_ : Fams).sig.find "V") (some (declStill nothing))
  some ⟨⟨_,c.built,fun _ _ => Built.consistent T (founds l).1 whole f rfl⟩⟩
#guard empty.isSome

/-! ### Linking -/

/-- `linkAll` and `Linked.term`: the client of the counter over a module that
has a state, a start, a step and a test, each of which fills a hole. -/
def linked : Option (PLift (∃ (D : Fams) (l : Linked D items) (t a : Expr) (u : Uses), TermOK D (scope l.out.items) t a u)) := do
  let ⟨D,l⟩ ← table
  have T := (founds l).2
  let c ← checked T.ready items
  let ⟨ok⟩ ← accepted T.ready c.known client B
  let out ← [(⟨.copied,univ 0,some B⟩ : Yuta.Admission.Item),⟨many,B,some (tag "B" 0)⟩,⟨many,.pi .many many B B,some (code false 1)⟩,
    ⟨many,.pi .many many B B,some (code false 0)⟩].foldlM (fun (m : Module D) i => m.push T.ready i) Module.empty
  let k ← linkAll T out items c.toPrepared [some 3,some 2,some 1,some 0]
  -- No name of the other module has to be used, so each may stay unused.
  if free : ∀ i < k.out.scope.names.length, ∀ m, k.out.scope.names[i]? = some m → Fits m 0 then
    some ⟨by
      obtain ⟨u,ok⟩ := ok
      exact ⟨D,k,_,_,_,k.term T.ready ok fun i m _ e => free i (List.getElem?_eq_some_iff.mp e).1 m e⟩⟩
  else none
#guard linked.isSome

/-- `union` and `Built.grow`: the module stays accepted over a table that has the
families of another one as well. -/
def wider : Option (PLift (∃ D : Fams, Built D items ∧ (D.sig.find "V").isSome)) := do
  let ⟨_,l⟩ ← table
  let c ← checked (founds l).2.ready items
  let .isTrue ok := dataR (founds Log.nil).1 nothing [] | none
  let u ← union l (Log.nil.push nothing [] ok)
  if f : (u.fams.sig.find "V").isSome = true then
    some ⟨⟨_,c.built.grow u.right,f⟩⟩
  else none
#guard wider.isSome

/-! ### The kernel that `yuta` uses -/

open Surface (Kernel Made)
def N : Made := .data "N" true false ⟨[],[⟨[],[]⟩,⟨[.child Yuta.Term.lin []],[]⟩]⟩ none
def id_ : Made := .const "id" ⟨many,.pi .many many (fam "N" []) (fam "N" [])⟩ (some (.lam .many many (fam "N" []) (.var 0)))
def kernel : Option Kernel := do (← ({log := .nil, module := .empty} : Kernel).push N).push id_
def one_ : Expr := .app (.global "id") (intro "N" 1 [intro "N" 0 []])

/-- `Kernel.runs`, and with it `Machine.runs`. -/
def ran : Option (PLift (∃ (d : Kernel) (v : _), ∃ n, ∀ m ≥ n, d.loadAt m one_ = .ok v)) := do
  let d ← kernel
  if w : (d.module.items.all (·.body.isSome)) = true then
    if ok : d.accepts one_ (fam "N" []) = true then
      some ⟨by
        obtain ⟨v,_,h,_⟩ := d.runs (List.all_eq_true.mp w) ok
        exact ⟨d,v,h⟩⟩
    else none
  else none
#guard ran.isSome

/-- `Kernel.Tidy`, read off the lists. No family here needs an argument. -/
theorem tidy {d : Kernel} (l : d.level.toList.all (fun p => p.2 < d.module.items.length) = true)
    (n : d.needs.toList.all (fun p => p.2.args.isEmpty && p.2.types.isEmpty) = true) : d.Tidy := by
  refine ⟨fun k v h => ?_,fun k f h => ?_⟩
  · exact of_decide_eq_true (List.all_eq_true.mp l (k,v) (Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr (by rwa [Std.HashMap.get?_eq_getElem?] at h)))
  · have := List.all_eq_true.mp n (k,f) (Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr (by rwa [Std.HashMap.get?_eq_getElem?] at h))
    simp only [Bool.and_eq_true,List.isEmpty_iff] at this
    exact ⟨by simp [Surface.Needs.Closed,this],by simp [this]⟩

/-- `Kernel.entryPush`, and with it `Kernel.entryExtend`: `N`, then `id`. -/
def pushed : Option (PLift (∃ d e : Kernel, d.push id_ = some e ∧
    (e.entry (fam "N" []) = d.entry (fam "N" []) ∨ e.entry (fam "N" []) = lift 1 (d.entry (fam "N" []))))) := do
  let d ← ({log := .nil, module := .empty} : Kernel).push N
  match made : d.push id_ with
  | none => none
  | some e =>
    if h : (d.level.toList.all (fun p => p.2 < d.module.items.length) = true ∧ d.needs.toList.all (fun p => p.2.args.isEmpty && p.2.types.isEmpty) = true) ∧
        d.needs.contains "N" = true ∧ (d.level.contains "id" = false ∧ d.needs.contains "id" = false) then
      some ⟨⟨d,e,made,Kernel.entryPush (tidy h.1.1 h.1.2) (by simp [id_,Kernel.Has,h.2.2]) made ⟨.inr h.2.1,trivial⟩⟩⟩
    else none
#guard pushed.isSome

end Tests.Witnesses
