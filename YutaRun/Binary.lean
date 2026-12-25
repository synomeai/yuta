import YutaRun.Meaning
import YutaCheck.Family

/-! First-class binary sums through an abstract family in a scoped telescope.
The package supplies the only runtime operations. No source-level type equation
identifies the family with its selector representation. -/
namespace YutaRun.Binary
open YutaCore YutaUsage Family Meaning

abbrev lin := Mode.pass .linear
abbrev reuse := Mode.pass .reuse

def declaration : Decl := ⟨2,0,Fin.elim0,[
  ⟨3,.snoc .base lin (.var 1),Fin.elim0⟩,
  ⟨3,.snoc .base lin (.var 0),Fin.elim0⟩]⟩

-- Recognize a restricted signature by an exact witness, never by arity alone.
structure Signature where
  table : Table
  binary : ∀ k : Key table, decl k = declaration

-- One block per declaration, even when all public signatures coincide.
def signature (fuel count : Nat) : YutaCheck.Family.Checked Signature := do
  let h ← YutaCheck.Family.close fuel declaration
  let ds := List.replicate count declaration
  have same (k : Fin ds.length) : ds.get k = declaration :=
    (List.mem_replicate.mp (List.get_mem ds k)).2
  return ⟨⟨ds,fun k => (same k).symm ▸ h.down⟩,same⟩

variable {n m : Nat}
def arrow (b : Mode) (a r : Term n) : Term n := .pi .many b a (wk r)
def atType (f a b : Term n) : Term n := .app (.app f a) b

def introTy (f : Term n) (right : Bool) : Term n :=
  .pi .many .index (.univ 0) (.pi .many .index (.univ 0)
    (arrow lin (if right then .var 0 else .var 1)
      (atType (wk (wk f)) (.var 1) (.var 0))))

-- Shareable handlers, each with a linear payload. Return a one-shot
-- function when the two alternatives need a common linear environment.
def elimTy (f : Term n) : Term n :=
  .pi .many .index (.univ 0) (.pi .many .index (.univ 0) (.pi .many .index (.univ 0)
    (arrow reuse (arrow lin (.var 2) (.var 0))
      (arrow reuse (arrow lin (.var 1) (.var 0))
        (arrow lin (atType (wk (wk (wk f))) (.var 2) (.var 1)) (.var 0))))))

def extend (g : Ctx n) : Ctx (n+4) :=
  let f := Ctx.bind g .index (arrow .index (.univ 0) (arrow .index (.univ 0) (.univ 0)))
  let l := Ctx.bind f reuse (introTy (.var 0) false)
  let r := Ctx.bind l reuse (introTy (.var 1) true)
  .bind r reuse (elimTy (.var 2))

def scope : (k : Nat) → Ctx (4*k)
  | 0 => .nil
  | k+1 => extend (scope k)

abbrev width (s : Signature) := 4 * s.table.entries.length
def Signature.ctx (s : Signature) := scope s.table.entries.length

structure Ops (n : Nat) where
  head : Fin n
  left : Fin n
  right : Fin n
  elim : Fin n

def Signature.ops (s : Signature) (k : Key s.table) : Ops (width s) :=
  ⟨⟨4*k.val+3,by unfold width; omega⟩,⟨4*k.val+2,by unfold width; omega⟩,
   ⟨4*k.val+1,by unfold width; omega⟩,⟨4*k.val,by unfold width; omega⟩⟩

def Ops.up (o : Ops n) : Ops (n+1) :=
  ⟨o.head.succ,o.left.succ,o.right.succ,o.elim.succ⟩

def Ops.ty (o : Ops n) (a b : Term n) := atType (.var o.head) a b
def Ops.inject (o : Ops n) (right : Bool) (a b x : Term n) : Term n :=
  .app (atType (.var (if right then o.right else o.left)) a b) x
def Ops.cases (o : Ops n) (a b r l h x : Term n) : Term n :=
  .app (.app (.app (.app (atType (.var o.elim) a b) r) l) h) x

theorem tySub (o : Ops n) (a b : Term n) (σ : Sub n m) :
    sub σ (o.ty a b) = atType (σ o.head) (sub σ a) (sub σ b) := rfl

private theorem fixed {i : Fin n} {t v : Term n} (p : Path t v) :
    t = .var i → v = .var i := by
  induction p with
  | refl => exact id
  | trans _ _ l r => exact fun e => r (l e)
  | _ => intro e; cases e

private theorem head1 {i : Fin n} {a v : Term n} (h : Path (.app (.var i) a) v) :
    ∃ b, v = .app (.var i) b := by
  generalize e : Term.app (.var i) a = t at h
  induction h with
  | refl => exact ⟨_,e.symm⟩
  | trans _ _ l r => obtain ⟨_,x⟩ := l e; exact r x.symm
  | app f _ => cases e; rw [fixed f rfl]; exact ⟨_,rfl⟩
  | _ => cases e

private theorem head2 {i : Fin n} {a b v : Term n} (h : Path (atType (.var i) a b) v) :
    ∃ x y, v = atType (.var i) x y := by
  generalize e : atType (.var i) a b = t at h
  induction h with
  | refl => exact ⟨_,_,e.symm⟩
  | trans _ _ l r => obtain ⟨_,_,x⟩ := l e; exact r x.symm
  | app f _ => cases e; obtain ⟨_,p⟩ := head1 f; rw [p]; exact ⟨_,_,rfl⟩
  | _ => cases e

theorem origin (s : Signature) {i j : Key s.table} {a b c d : Term (width s)}
    (h : Join ((s.ops i).ty a b) ((s.ops j).ty c d)) : i = j := by
  obtain ⟨_,p,q⟩ := h
  obtain ⟨_,_,rfl⟩ := head2 p
  obtain ⟨_,_,e⟩ := head2 q
  have f : (s.ops i).head = (s.ops j).head :=
    Term.var.inj (Term.app.inj (Term.app.inj e).1).1
  have z := congrArg Fin.val f
  change 4*i.val+3 = 4*j.val+3 at z
  exact Fin.ext (by omega)

-- A packet closes over its strict payload. Both handlers are values,
-- and only the selected handler is applied.
def selectBody (right : Bool) : Code :=
  .app (.slot (if right then 0 else 1)) (.slot 2)
def packet (right : Bool) (x : Value) : Value :=
  .closure true (.lam true (selectBody right)) [x,.absent,.absent]
def intro (right : Bool) : Value :=
  .closure false (.lam false (.lam true (.lam true (.lam true (selectBody right))))) []
def dispatch : Code := .app (.app (.slot 0) (.slot 2)) (.slot 1)
def eliminate : Value :=
  .closure false (.lam false (.lam false (.lam true (.lam true (.lam true dispatch))))) []

def frame : Nat → List Value
  | 0 => []
  | k+1 => eliminate :: intro true :: intro false :: .absent :: frame k

theorem length (k : Nat) : (frame k).length = 4*k := by
  induction k <;> simp [frame, *, Nat.mul_succ]

-- Compile only in the generated telescope. The result cannot select a
-- different set of library closures for the same family variables.
structure Program (s : Signature) (term expected : Term (width s)) where
  plan : Plan (width s)
  checked : Accepted s.ctx term expected plan
  code : Code
  emitted : emit plan = some code

def compile (fuel : Nat) (s : Signature) (term expected : Term (width s)) :
    E (Program s term expected) := do
  let p ← (YutaCheck.certify fuel s.ctx term expected).mapError reprStr
  match h : emit p.val with
  | some c => return ⟨p.val,p.property,c,h⟩
  | none => throw "no runtime projection"

def Program.run {s : Signature} {t a : Term (width s)} (p : Program s t a) (fuel : Nat) :=
  eval fuel (frame s.table.entries.length) p.code

-- Operational beta law for the generated ABI, including erased type arguments.
def injectCode (f x : Code) := Code.app (.app (.app f .absent) .absent) x
def casesCode (f l r x : Code) :=
  Code.app (.app (.app (.app (.app (.app f .absent) .absent) .absent) l) r) x

theorem construct {g f x v side} (hf : Runs g f (intro side)) (hx : Runs g x v)
    (hv : live v = true) : Runs g (injectCode f x) (packet side v) :=
  .app (.app (.app hf .absent rfl .lam) .absent rfl .lam) hx hv .lam

theorem select {g f l r x v y side u w}
    (hf : Runs g f eliminate) (hl : Runs g l u) (hr : Runs g r w)
    (lu : live u = true) (lw : live w = true)
    (hx : Runs g x (packet side v)) (lv : live v = true)
    {body cap} (chosen : (if side then w else u) = .closure true body cap)
    (result : Runs (v::cap) body y) : Runs g (casesCode f l r x) y := by
  refine .app (.app (.app (.app (.app (.app hf .absent rfl .lam) .absent rfl .lam)
    .absent rfl .lam) hl lu .lam) hr lw .lam) hx rfl ?_
  refine .app (.app (.slot rfl rfl) (.slot rfl lu) lu .lam) (.slot rfl lw) lw ?_
  refine .app (.slot ?_ rfl) (.slot rfl lv) lv result
  cases side <;> exact congrArg some chosen

private theorem entry (k j : Nat) (lt : j < k) :
    (frame k)[4*j]? = some eliminate ∧ (frame k)[4*j+1]? = some (intro true) ∧
    (frame k)[4*j+2]? = some (intro false) ∧ (frame k)[4*j+3]? = some .absent := by
  induction k generalizing j with
  | zero => omega
  | succ k ih =>
    cases j with
    | zero => exact ⟨rfl,rfl,rfl,rfl⟩
    | succ j => exact ih j (by omega)

theorem installed (s : Signature) (j : Key s.table) :
    let g := frame s.table.entries.length
    let o := s.ops j
    Runs g (.slot o.elim.val) eliminate ∧ Runs g (.slot o.right.val) (intro true) ∧
    Runs g (.slot o.left.val) (intro false) ∧ g[o.head.val]? = some .absent := by
  obtain ⟨a,b,c,d⟩ := entry _ _ j.isLt
  exact ⟨.slot a rfl,.slot b rfl,.slot c rfl,d⟩

theorem emitIntro (op x : Plan n) {f c} (hf : emit op = some f) (hx : emit x = some c) :
    emit (.app lin (.app .index (.app .index op .missing) .missing) x) =
      some (injectCode f c) := by
  simp [emit,hf,hx,Mode.live,injectCode]

theorem emitCases (op l r x : Plan n) {f a b c} (hf : emit op = some f)
    (hl : emit l = some a) (hr : emit r = some b) (hx : emit x = some c) :
    emit (.app lin (.app reuse (.app reuse (.app .index
      (.app .index (.app .index op .missing) .missing) .missing) l) r) x) =
      some (casesCode f a b c) := by
  simp [emit,hf,hl,hr,hx,Mode.live,casesCode]

end YutaRun.Binary
