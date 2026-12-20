import research.K72
import research.K70Borrow

namespace Research.K74.Pure
open Yuta.K7 K70.Borrow

-- A pure two-input program over the same reusable carrier as K7.0.
def program : Term n := .pi .many .reuse key (.pi .many .reuse key key)
def predTy : Term n := .pi .many .reuse key (.univ 0)
def exec (p x y : Term n) := Term.app (.app p x) y
def correct (p : Term n) : Term n :=
  .pi .many .reuse key (.pi .many .reuse key (.pi .many .reuse predTy
    (arrow (.app (.var 0) (.var 2))
      (.app (.var 0) (exec (wk (wk (wk p))) (.var 2) (.var 1))))))
def verified : Term n := .sigma .reuse .ghostReuse program (correct (.var 0))

def fn (t : Term (n+2)) : Term n := .lam .many .reuse key (.lam .many .reuse key t)
def direct : Term n := fn (.var 1)
def viaId : Term n := fn (.app (.lam .once .linear key (.var 0)) (.var 1))
def wrong : Term n := fn (.var 0)
def identity (a : Term n) := Term.lam .many .linear a (.var 0)
def proofTerm : Term n := fn (.lam .many .reuse predTy (identity (.app (.var 0) (.var 2))))
def certify (p : Term n) := Term.pack verified p proofTerm
def useImpl : Term 1 := .split (.var 0) program (.var 1)
def useClosed (p : Term 0) : Term 0 := .split (certify p) program (.var 1)

-- A fixed client consumes the public package and discards only a reusable proof.
def input := Ctx.bind (.bind .nil .reuse key) .reuse key
def invoke (p : Term 0) : Term 2 := exec (wk (wk (useClosed p))) (.var 1) (.var 0)
def eval (p : Term 0) (x y : Nat) :=
  (compile 20 input (invoke p)).bind (run 18 [.atom y,.atom x])

-- Given both specifications, transport any predicate on the old output
-- to the new output. Symmetry follows by instantiating the old law with
-- z ↦ (F z ⊸ F x), then applying the resulting inverse.
def lawCtx := Ctx.bind (.bind (.bind (.bind .nil .reuse program) .reuse program)
  .reuse (correct (.var 1))) .reuse (correct (.var 1))
-- Old, new, hOld, hNew, x, y, F.
def onResult (i : Fin 7) : Term 7 :=
  .app (.var 0) (exec (.var i) (.var 2) (.var 1))
def inverse : Term 7 :=
  let back := Term.lam .many .reuse key
    (arrow (.app (.var 1) (.var 0)) (.app (.var 1) (.var 3)))
  .app (.app (exec (.var 4) (.var 2) (.var 1)) back)
    (identity (.app (.var 0) (.var 2)))
def forward : Term 7 := .app (exec (.var 3) (.var 2) (.var 1)) (.var 0)
def transport : Term 4 := fn (.lam .many .reuse predTy
  (.lam .many .linear (onResult 6) (.app (wk forward) (.app (wk inverse) (.var 0)))))
def target : Term 4 := .pi .many .reuse key (.pi .many .reuse key
  (.pi .many .reuse predTy (arrow (onResult 6) (onResult 5))))

end Research.K74.Pure

namespace Research.K74.State
open K70.Rights K71 K72

-- The public observation includes the failure path and the actual final claim.
structure Contract where
  pre : Allow → World → Prop
  post : Allow → World → Result World Phase → Prop

def Correct (s : Contract) (t : Program) : Prop :=
  ∀ a w, s.pre a w → valid w.phase t = true ∧ s.post a w (run spec a w t)

abbrev Verified (s : Contract) := Σ t : Program, PLift (Correct s t)

def Refines (s t : Contract) :=
  (∀ a w, t.pre a w → s.pre a w) ∧
  (∀ a w r, t.pre a w → s.post a w r → t.post a w r)

def weaken {s t : Contract} (h : Refines s t) (p : Verified s) : Verified t :=
  ⟨p.1,⟨fun a w pre =>
    let ok := p.2.down a w (h.1 a w pre)
    ⟨ok.1,h.2 a w _ pre ok.2⟩⟩⟩

-- Verification transfers the public postcondition to a witness for the
-- implementation trace. The abstract world need not be reconstructible.
theorem realize {s : Contract} (v : Verified s) {p : Provider S} (hp : Laws p)
    (a : Allow) (w : World) (h : s.pre a w) :
    ∃ r, s.post a w r ∧ r.state.phase = r.result ∧
      execute p.run a (p.erase w) (emit (erase v.1)) = forget p r := by
  obtain ⟨ok,law⟩ := v.2.down a w h
  exact ⟨_,law,post a w v.1 ok,(optimized _ _ _ _).trans (preserve hp a w v.1)⟩

-- Exact retry count is intentionally private. Denial must preserve the original loan.
def recovery (addr : Nat) : Contract where
  pre _ w := w.phase = .loan ∧ w.k.address = addr
  post a w r :=
    (if a .close addr then
      r.state = ⟨next w.k,.owned,w.v⟩ ∧ r.result = .owned
    else r.state = w ∧ r.result = .loan) ∧
    r.log ≠ [] ∧ ∀ e ∈ r.log, e.1 = .close ∧ e.2.1 = addr

def onceOK (addr : Nat) : Verified (recovery addr) :=
  ⟨lower (recover addr),⟨by
    rintro a ⟨k,p,v⟩ ⟨e,h⟩
    change p = .loan at e
    change k.address = addr at h
    subst p addr
    refine ⟨lowerValid _,?_⟩
    cases f : a .close k.address <;>
      simp [recovery,run,lower,recover,request,spec,f,pushEvent,after,input,output] <;> grind⟩⟩

def retryOK (addr : Nat) : Verified (recovery addr) :=
  ⟨lower (combined addr),⟨by
    rintro a ⟨k,p,v⟩ ⟨e,h⟩
    change p = .loan at e
    change k.address = addr at h
    subst p addr
    refine ⟨lowerValid _,?_⟩
    cases f : a .close k.address <;>
      simp [recovery,run,combined,K72.bind,retry,lower,recover,request,spec,f,pushEvent,after,input,output] <;> grind⟩⟩

theorem different (k : Key) (v : Nat) :
    let w : World := ⟨k,.loan,v⟩
    let a := deny .close
    (run spec a w (onceOK k.address).1).log ≠ (run spec a w (retryOK k.address).1).log := by
  simp [onceOK,retryOK,run,combined,K72.bind,retry,lower,recover,request,deny,pushEvent,after,input]

theorem rejectSkip (k : Key) : ¬ Correct (recovery k.address) (.ret .loan) := by
  intro ok
  exact (ok allowAll ⟨k,.loan,0⟩ ⟨rfl,rfl⟩).2.2.1 rfl

-- Satisfiability of the precondition is a separate check.
theorem vacuous (t : Program) : Correct ⟨fun _ _ => False,fun _ _ _ => False⟩ t :=
  fun _ _ h => False.elim h

-- Clients that promise exactly one call cannot silently switch to retry.
def exactlyOnce (addr : Nat) : Contract :=
  { recovery addr with post := fun a w r =>
      (recovery addr).post a w r ∧ r.log.length = 1 }

theorem onceRefines (addr : Nat) : Refines (exactlyOnce addr) (recovery addr) :=
  ⟨fun _ _ h => h,fun _ _ _ _ h => h.1⟩

theorem strictSingle (addr : Nat) : Correct (exactlyOnce addr) (onceOK addr).1 := by
  intro a w pre
  have h := (onceOK addr).2.down a w pre
  refine ⟨h.1,h.2,?_⟩
  simp only [onceOK,recover,request,lower,run]
  split <;> rfl

theorem strictRetry (k : Key) :
    ¬ Correct (exactlyOnce k.address) (retryOK k.address).1 := by
  intro law
  have h := (law (deny .close) ⟨k,.loan,0⟩ ⟨rfl,rfl⟩).2.2
  simp [retryOK,combined,K72.bind,retry,lower,recover,request,run,deny,pushEvent,after,input] at h

end Research.K74.State
