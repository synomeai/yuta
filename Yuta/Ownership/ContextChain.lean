import Yuta.Ownership.ClosureRoute

/-! Context extensions indexed by residual demand, physical width and
continuation. The derivation is erased. Only the continuation executes. -/
namespace AutoRegion.Joint.Closure.IssuedRun
open Yuta.Term Yuta.Metatheory Surface.Machine
open Yuta.Admission
open DirectHeap (Input)
open IssuedMemory (Mem)
open Research.Ownership (Rights Join Valid)

abbrev Consumer := Scope → List Ptr → Heap → Action Result
abbrev Loader := Consumer → Action Result

def Resumes (l : Loader) (P : Scope) (ps : List Ptr) (h : Heap) :=
  ∀ (k : Consumer) y, Gives (k P ps h) y → Gives (l k) y

@[inline] def bindContext (width : Scope → Nat) (b : Binder) (t : Expr)
    (c : EntryCode) (k : Consumer) : Consumer := fun P ps h =>
  Route.bind P b (width P) t c ps h fun next y => k next (y.1::ps) y.2

abbrev Invariant := Store → Mem → Rights → Rights → Prop

def Stable (I : Invariant) : Prop :=
  ∀ {h m a f s m' total own rest frame},
    I h m a f → Transition h m a s m' total → Join own rest total →
    Join rest f frame → Valid m' own frame → I s m' own frame

variable {D : Fams} {I : Invariant} {S : Scope} {u : Uses} {l : Loader} {n : Nat}

/-- Semantic interpretation of the existing telescope. No second syntax
or induction over physical bindings is required. -/
def Chain (D : Fams) (I : Invariant) (S : Scope) (u : Uses) (n : Nat) (l : Loader) :=
  ∃ P : Scope, P.names.length = n ∧
    ∃ g ps s m a f, Resumes l P ps (s.map pack) ∧ I s m a f ∧ Input D S P u g ps s m a f

/-- The same substitution step serves cached declarations and local pieces.
The physical width may differ from the logical width for open terms. -/
theorem Chain.put {v : Uses} {t A : Expr} {b : Binder} {c : EntryCode} {width : Scope → Nat}
    (prevChain : Chain D I S (plus c.cost.den (tail v)) n l)
    (ready : Yuta.Typing.Ready D.sig) (stable : Stable I)
    (len : ∀ P : Scope, P.names.length = n → width P = S.names.length)
    (ty : Yuta.Typing.Types D.sig S.ctx (S.at_ t) A) (ad : Admit D S true t c.cost.den)
    (gen : Emits D.sig S (S.names.map (·.live)) t c.code)
    (root : ReturnSource t c.returnRoot) (table : c.relays = Relay.table t)
    (head : YutaUsage.Fits b.mode (v 0)) :
    Chain D I (S.put b.mode (S.at_ t)) v (n+1) (fun k => l (bindContext width b t c k)) := by
  obtain ⟨P,size,g,ps,s,mem,a,pool,run,base,prev⟩ := prevChain
  obtain ⟨x,q,out,mem',_,own,_,pool',src,_,_,tr,j,r,next,_,follow⟩ :=
    Route.advance (c := c) prev ready ty ad gen root table head
  have bill : Yuta.Metatheory.push (v 0) (tail v) = v := by funext i; cases i <;> rfl
  rw [bill] at next
  obtain ⟨valid,assigned,ok,stored,live,privateRoot,fields⟩ := next.fit
  refine ⟨Route.choose P b src,congrArg Nat.succ size,x::g,q::ps,out,mem',own,pool',?_,
    stable base tr j r valid,next.fr,next.perm,next.last,next.env,
    ⟨valid,assigned,ok,stored,live,privateRoot,fields⟩,next.back⟩
  intro k y hit
  refine run _ _ ?_
  simp only [bindContext,len P size]
  exact follow b.ty (fun next y => k next (y.1::ps) y.2) hit

end AutoRegion.Joint.Closure.IssuedRun
