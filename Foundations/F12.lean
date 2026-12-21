import Foundations.F11

namespace Yuta.F12
open Research K76 K81 K81.Ticket K84 K10 K10.Retry K10.Storage

-- First-order code tree: no continuations, K7 terms, reports or proof
-- fields in the emitted instructions. Both branches are compiled.
inductive IR where
  | stop (result : Result Receipt)
  | take (code : Option K7.Code) (next : IR)
  | branch (slot : Nat) (no yes : IR)

abbrev Source (i : Private) := Comp low (Out Private.boundary Receipt) i

def emit : Source i → IR
  | .ret (.back j r) => .stop ⟨j,r⟩
  | .ask (.take _ x) k => .take (K7.compile 20 ctx x.term) (emit (k ()))
  | .ask (.settle m) k => .branch m (emit (k false)) (emit (k true))

def checkAddr (code : Option K7.Code) (addr : Nat) : Bool :=
  match code.bind (K7.run 12 [.atom addr]) with
  | some (.pair (some (.atom b)) none) => decide (b = addr)
  | _ => false

def exec (dev : Device) (q : Request) (allow : Nat → Bool) :
    IR → Ledger → dev.State →
    Option (List (Option Bool) × (Result Receipt × Ledger) × dev.State)
  | .stop z,l,s => some ([],(z,l),s)
  | .take code next,l,s =>
    if checkAddr code l.key.address then
      (exec dev q allow next (take l) s).map (prepend none)
    else none
  | .branch m no yes,l,s =>
    if allow m then
      (exec dev q allow yes (settle l true) (dev.step s q true)).map (prepend (some true))
    else
      (exec dev q allow no (settle l false) (dev.step s q false)).map (prepend (some false))

theorem correct (dev : Device) (q : Request) (allow : Nat → Bool)
    (p : Source i) (ok : audit p = true) (l : Ledger) (s : dev.State) :
    exec dev q allow (emit p) l s =
      run (attach dev q (K9.vm Receipt allow)) p (l,s) := by
  induction p generalizing l s with
  | ret v => cases v; rfl
  | ask c k ih =>
    change Micro _ at c
    cases c with
    | take m arg =>
      obtain ⟨checked,rest⟩ := (Bool.and_eq_true .. |>.mp ok)
      have step : (K9.vm Receipt allow).step (Micro.take m arg) l =
          if checkAddr (K7.compile 20 ctx arg.term) l.key.address then
            some ⟨(),none,take l⟩ else none := by
        change (if inspect m arg && addressOK arg l.key.address then
          some (⟨(),none,take l⟩ : Σ _ : Unit, Option Bool × Ledger) else none) = _
        rw [checked,Bool.true_and]
        rfl
      erw [emit,exec,run]
      simp only [attach,step]
      split
      · exact congrArg (Option.map (prepend none)) (ih () rest _ _)
      · rfl
    | settle m =>
      obtain ⟨left,right⟩ := (Bool.and_eq_true .. |>.mp ok)
      have step : (K9.vm Receipt allow).step (Micro.settle m) l =
          some ⟨allow m,some (allow m),settle l (allow m)⟩ := rfl
      erw [emit,exec,run]
      simp only [attach,step]
      cases a : allow m
      · exact congrArg (Option.map (prepend (some false))) (ih false left _ _)
      · exact congrArg (Option.map (prepend (some true))) (ih true right _ _)

-- The compiler can run before the device, data, authority and future
-- responses are known. Code identity is indexed by the checked client.
structure Image (v : Retry.Verified) where
  code : IR
  fromClient : code = emit (lowered v.client)

def compile (v : Retry.Verified) : Image v := ⟨emit (lowered v.client),rfl⟩

theorem bootCorrect {p : F10.Linked} {d : F10.Placed p}
    (image : Image p.client) (b : F10.Boot d) (policy : Nat → Bool) :
    exec p.binding.device d.request policy image.code b.ledger b.state =
      F10.runAt b policy := by
  rw [image.fromClient,correct _ _ _ _ p.client.branches,F10.runAt,sameVM]

theorem endToEnd {p : F10.Linked} {d : F10.Placed p}
    (image : Image p.client) (b : F10.Boot d) (policy : Nat → Bool) :
    ∃ tr z final saved,
      exec p.binding.device d.request policy image.code b.ledger b.state =
        some (tr,(z,final),saved) ∧
      Inv (Shares.empty : Shares.Part 1) (.boundary z.1) final ∧
      final.key.address = d.need.key.address ∧
      p.binding.device.read saved = d.need.initial ++ writes d.request (tr.filterMap id) := by
  rw [bootCorrect]
  exact F10.safe b policy

-- Counterexample to trusting emitted code instead of checking the source.
def program (ref : Nat) := lower (translate fresh) (body true ref)
theorem erasedStale :
    audit (program 0) = false ∧ audit (program 1) = true ∧
      emit (program 0) = emit (program 1) := ⟨rfl,rfl,rfl⟩

-- A correct specialization of a branch for one sample is not portable.
def constantFirst : IR → IR
  | .take arg (.branch m _ yes) => .take arg (.branch m yes yes)
  | t => t

def sample (p : IR) (a : Bool) :=
  (exec Forward.device fixed.request (fun _ => a) p (start fixed.key) prior).map Prod.fst

def code := emit (program 1)
#guard sample (constantFirst code) true == sample code true
#guard sample (constantFirst code) false != sample code false

end Yuta.F12
