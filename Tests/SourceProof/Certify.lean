import Tests.SourceProof.Translation
import Yuta.Surface.Certificate
import Tests.SourceProof.Halts

namespace Surface.Reread
open Yuta.Term Yuta.Term.Expr Yuta.Metatheory
open _root_.Yuta.Typing (Sig Declared Decl Types TypeOf)
open Yuta.Admission.Moves (Even El Ty Vals Shut Ev First Front SameTypes indicesFrom indicesAt fieldsAt resultAt)
open Yuta.Admission.Many (erase eraseJoin Each)
open Meaning (evalAt)
local macro "Sure" p:term:max : term => `(Option (Shown $p))

/-- The value that the source gives to `x`, with a proof that the kernel's term
of `x` stands for it, whatever a function in it is applied to. -/
def answer? {L : Sig} {srcs : List Spec} {ps : List Piece} (h : Certified L srcs ps) (n : Nat) (m x : String) :
    Option {a : Meaning.Val // ∃ p ∈ ps, ∃ f : FnInfo, ∀ K, At L (marksOf ps) srcs K a (p.map.glob f.key) (p.map.act f.ty)} := do
  let ⟨(p,f),nm⟩ ← meant? ps m x
  match ev : evalAt srcs n m [] (.name ⟨"",0,0⟩ x []) with
  | none => none
  | some a => some ⟨a,by
      obtain ⟨v,vw,nm⟩ := nm
      obtain ⟨q,mq,e,_⟩ := id vw
      refine ⟨q,mq,f,fun K => ?_⟩
      have := h.program.right h.declared h.closed vw nm ev K
      rw [SigMap.act,e] at this; exact this⟩

/-- The entry `k` of the linked kernel, with every body in its place. This is what runs (`Kernel.load`). -/
def entryOf (l : Kernel) (k : String) : Option Expr := (l.level.get? k).map fun i => l.module.scope.sub (l.module.items.length-1-i)
/-- For a linked program: the entry of `x` is the term that `answer?` speaks of. `linkedEntry` says this of every link. -/
def entry? (l : Kernel) (p : Piece) (f : FnInfo) : Sure (∃ x, entryOf l f.key = some x ∧ Ev x (p.map.glob f.key)) :=
  match entryOf l f.key with
  | none => none
  | some x => do let ⟨h⟩ ← even? x (p.map.glob f.key); some ⟨⟨x,rfl,h⟩⟩

def isRefl : Syn → Bool | .name _ "refl" [] => true | _ => false
/-- For `x` without parameters: its kernel term is what was read of its body. -/
def compared? {L : Sig} {srcs : List Spec} {ps : List Piece} (h : Certified L srcs ps) (m x : String) :
    Sure (∃ p ∈ ps, ∃ q ∈ ps, ∃ (f : FnInfo) (b : Syn) (own : View) (a whole : Expr) (e : Case) (r : Expr) (θ' : SigMap),
      Ev (p.map.glob f.key) (q.map.act whole) ∧ Ev (p.map.act f.ty) (q.map.act a) ∧ (∃ hs d, check hs deep b a own e = .ok (r,d)) ∧ Ext Plain q.map θ' ∧
      Meets L (q.map.act a) (q.map.act whole) (θ'.act r)) := do
  let ⟨(p,f),nm⟩ ← meant? ps m x
  match hb : Meaning.body srcs m x with
  | none => none
  | some (m',g) => match db : g.body with
    | none => none
    | some b =>
      if no : g.params.isEmpty = true ∧ isRefl b = false then some ⟨by
        obtain ⟨v,vw,nm⟩ := nm
        obtain ⟨p',mp,e,_⟩ := id vw
        obtain ⟨hs,own,a,whole,e',r,d,_,θ₀,_,θ',vo,ag,et,q,x,_,k⟩ := h.program.compared h.declared h.closed vw nm hb db (List.isEmpty_iff.mp no.1) fun p e => by rw [e] at no; cases no.2
        obtain ⟨q',mq,e₀,_⟩ := vo
        subst e₀
        rw [SigMap.act] at ag
        rw [e] at ag et
        exact ⟨p',mp,q',mq,f,b,own,a,whole,e',r,θ',ag,et,⟨hs,d,q⟩,x,k⟩⟩
      else none

/-! ### Functions that always have a value -/

/-- What `Program.total` says of `x`, a function with `n` parameters: at all
arguments there is a value, and it is the value of the kernel's term. -/
def Total (s : Sig) (M : Marks) (all : List Spec) (θ : SigMap) (m x : String) (f : FnInfo) (n : Nat) : Prop :=
  ∀ {ws us}, Suits s M all ws us (θ.act f.ty) → ws.length = n → ∀ p, ∃ N h o, evalAt all N m [] (.name p x []) = some h ∧ Meaning.applyAt all N h ws = some o ∧
    ∀ K, ∃ T, At s M all K o (us.foldl .app (θ.act (.global f.key))) T

/-- `Total`, from its premises, and the kernel's term when it is an argument. -/
def ofPlan? {s M all θ c} {views : Views₀} (plan : Structural.Plan) (D : Declared s) (full : s.holes = []) (P : Program s M all views)
    (S : Structural.structured all plan = true) (m x : String) (f : FnInfo) (nm : ∃ v, views θ c m v ∧ Names v x f) :
    Option {n : Nat // Total s M all θ m x f n ∧ (n = 0 → ∃ w, Shut (θ.act (.global f.key)) ∧ El s.fams (θ.act (.global f.key)) (θ.act f.ty) ∧
      ∀ K, At s M all K w (θ.act (.global f.key)) (θ.act f.ty))} :=
  match hb : Meaning.body all m x with
  | none => none
  | some (m',g) => match db : g.body, hp : plan m' g.name with
    | some _,some (_,_) => some ⟨g.params.length,
        nm.elim fun _ ⟨vw,nm⟩ => ⟨fun k len p => P.total D full S vw nm hb db hp k len p,fun e => P.argument D full S vw nm hb db hp (List.length_eq_zero_iff.mp e)⟩⟩
    | _,_ => none

/-- **The premises of `Program.total`, decided.** The answer has the number of parameters. -/
def total? {L : Sig} {srcs : List Spec} {ps : List Piece} (h : Certified L srcs ps) (m x : String) :
    Option {r : Piece × FnInfo × Nat // Total L (marksOf ps) srcs r.1.map m x r.2.1 r.2.2} := do
  let plan := Structural.findPlan srcs
  let ⟨S⟩ ← sure (Structural.structured srcs plan = true)
  let ⟨(p,f),nm⟩ ← meant? ps m x
  let ⟨n,t⟩ ← ofPlan? plan h.declared h.closed h.program S m x f nm
  some ⟨(p,f,n),t.1⟩

/-- The functions `ys`, without parameters, as arguments for a function of type `A`. -/
def suits? {s M all} (arg : String → Option {u : Expr × Expr // ∃ w, Shut u.1 ∧ El s.fams u.1 u.2 ∧ ∀ K, At s M all K w u.1 u.2}) :
    (ys : List String) → (A : Expr) → Sure (∃ ws us, ws.length = ys.length ∧ Suits s M all ws us A)
  | [],_ => some ⟨[],[],rfl,.nil⟩
  | y::ys,.pi _ _ X C => do
    let ⟨(u,Y),a⟩ ← arg y
    let ⟨e⟩ ← even? X Y
    let ⟨r⟩ ← suits? arg ys (Yuta.Term.subst [u] C)
    some ⟨by
      obtain ⟨w,sh,j,J⟩ := a
      obtain ⟨ws,us,len,k⟩ := r
      exact ⟨w::ws,u::us,by simp [len],.cons (.refl _) sh (j.conv e.symm) (fun K => (J K).conv (.refl _) e) k⟩⟩
  | _,_ => none

/-- `x` at the values of `ys`: every premise is met here, `Suits` too. -/
def applied? {L : Sig} {srcs : List Spec} {ps : List Piece} (h : Certified L srcs ps) (m x : String) (ys : List String) :
    Sure (∃ (θ : SigMap) (f : FnInfo) (us : List Expr) (N : Nat) (h o : Meaning.Val) (ws : List Meaning.Val), ws.length = ys.length ∧
      evalAt srcs N m [] (.name ⟨"",0,0⟩ x []) = some h ∧ Meaning.applyAt srcs N h ws = some o ∧
      ∀ K, ∃ T, At L (marksOf ps) srcs K o (us.foldl .app (θ.act (.global f.key))) T) := do
  let plan := Structural.findPlan srcs
  let ⟨S⟩ ← sure (Structural.structured srcs plan = true)
  let ⟨(p,f),nm⟩ ← meant? ps m x
  let ⟨n,t⟩ ← ofPlan? plan h.declared h.closed h.program S m x f nm
  let ⟨k⟩ ← suits? (fun y => do
    let ⟨(_,g),nm⟩ ← meant? ps m y
    let ⟨n,t⟩ ← ofPlan? plan h.declared h.closed h.program S m y g nm
    if e : n = 0 then some ⟨(_,_),t.2 e⟩ else none) ys (p.map.act f.ty)
  let ⟨e⟩ ← sure (ys.length = n)
  some ⟨by
    obtain ⟨ws,us,len,k⟩ := k
    obtain ⟨N,h,o,a,b,c⟩ := t.1 k (len.trans e) ⟨"",0,0⟩
    exact ⟨p.map,f,us,N,h,o,ws,len,a,b,c⟩⟩

end Surface.Reread
