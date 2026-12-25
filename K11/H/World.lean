namespace Yuta.K11.H

-- K11-H2: a deterministic coalgebra. Failure keeps earlier successful events.
abbrev World (C E S : Type) := S → C → Option (List E × S)
abbrev Out (E S : Type) := List E × Option S

variable {C E S X Y : Type}
def cont (o : Out E S) (k : S → Out E X) : Out E X :=
  match o with
  | (es,none) => (es,none)
  | (es,some s) => let q := k s; (es ++ q.1,q.2)

theorem seqAssoc (o : Out E S) (f : S → Out E X) (k : X → Out E Y) :
    cont (cont o f) k = cont o (fun s => cont (f s) k) := by
  obtain ⟨es,_|s⟩ := o
  · rfl
  cases e : f s with
  | mk l z => cases z <;> simp [cont,e]

def one (w : World C E S) (c : C) (s : S) : Out E S :=
  match w s c with
  | none => ([],none)
  | some (e,t) => (e,some t)

def audit (w : World C E S) : List C → S → Out E S
  | [],s => ([],some s)
  | c::cs,s => cont (one w c s) (audit w cs)

theorem append (w : World C E S) (a b : List C) (s : S) :
    audit w (a++b) s = cont (audit w a s) (audit w b) := by
  induction a generalizing s with
  | nil => simp [audit,cont]
  | cons c cs ih => simp only [List.cons_append,audit,seqAssoc]; exact congrArg _ (funext ih)

theorem stop (w : World C E S) (a : List C) (s : S) (es : List E)
    (h : audit w a s = (es,none)) (b : List C) : audit w (a++b) s = (es,none) := by
  rw [append,h]; rfl

-- K11-H3: the writer monad of finite command prefixes distributes over the
-- behaviour endofunctor. The square does NOT include a unit for B.
abbrev T (C X : Type) := List C × X
abbrev B (E S X : Type) := S → Out E (X × S)
def eta (x : X) : T C X := ([],x)
def mu (t : T C (T C X)) : T C X := (t.1 ++ t.2.1,t.2.2)
def tm (f : X → Y) (t : T C X) : T C Y := (t.1,f t.2)
def bm (f : X → Y) (b : B E S X) : B E S Y :=
  fun s => ((b s).1,(b s).2.map fun (x,r) => (f x,r))

def dist (w : World C E S) (t : T C (B E S X)) : B E S (T C X) :=
  fun s => cont (audit w t.1 s) (bm eta t.2)

private theorem push (f : X → Y) (o : Out E S) (b : B E S X) (s : S) :
    bm f (fun _ => cont o b) s = cont o (bm f b) := by
  obtain ⟨_,_|_⟩ := o <;> rfl

theorem natural (w : World C E S) (f : X → Y) (t : T C (B E S X)) :
    bm (tm f) (dist w t) = dist w (tm (bm f) t) := by
  funext s
  change bm (tm f) (fun _ => cont (audit w t.1 s) (bm eta t.2)) s = _
  rw [push]
  simp only [dist,tm]
  apply congrArg (cont (audit w t.1 s))
  funext r
  simp [bm,tm,eta,Function.comp_def]

theorem distUnit (w : World C E S) (b : B E S X) :
    dist w (eta b) = bm eta b := by
  funext s
  simp [dist,eta,audit,cont]

theorem distMul (w : World C E S) (t : T C (T C (B E S X))) :
    dist w (mu t) = bm mu (dist w (tm (dist w) t)) := by
  funext s
  change _ = bm mu (fun _ => cont (audit w t.1 s) (bm eta (dist w t.2))) s
  rw [push]
  simp only [dist,mu,append,seqAssoc]
  apply congrArg (cont (audit w t.1 s))
  funext r
  simp [bm,Function.comp_def,eta,mu]
  rfl

def pureB (x : X) : B E S X := fun s => ([],some (x,s))

-- Even an inert command that emits one event refutes the second unit.
theorem notTwoMonads :
    let w : World Unit Unit Unit := fun s c => some ([c],s)
    let t : T Unit Unit := ([()],())
    dist w (tm pureB t) ≠ pureB t := by
  intro w t e
  have h := congrArg (fun b : B Unit Unit (T Unit Unit) => (b ()).1) e
  change [()] = ([] : List Unit) at h
  contradiction

end Yuta.K11.H
