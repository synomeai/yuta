import research.M1.Normalize

namespace M1.Total
open UK2 UK3 UK3.Compute

theorem reaches {t} (s : SN t) : Star t (nf t s) ∧ settled (nf t s) = true := by
  obtain ⟨_,p⟩ := computed s
  exact correct p

-- A genuine normal form has no redex, even a self-loop such as omega.
def Irreducible (t : Expr) := ∀ u, ¬ Red t u
def Normalizes (t u : Expr) := Star t u ∧ Irreducible u

theorem noSelf {t} (sn : SN t) : ¬ Red t t := by
  induction sn with
  | intro t _ ih => exact fun r => ih t r r

theorem nfSpec {t} (sn : SN t) : Normalizes t (nf t sn) := by
  obtain ⟨s,f⟩ := reaches sn
  refine ⟨s,fun u r => ?_⟩
  cases stable r.par f
  exact noSelf (sn.reds s.reds) r

theorem irreducibleFixed {t u} (i : Irreducible t) (s : Star t u) : t = u := by
  cases s.reds with
  | refl => rfl
  | cons r _ => exact (i _ r).elim

theorem normalUnique {t u v} (a : Normalizes t u) (b : Normalizes t v) : u = v := by
  obtain ⟨_,l,r⟩ := a.1.join.symm.trans b.1.join
  exact (irreducibleFixed a.2 l).trans (irreducibleFixed b.2 r).symm

theorem uniqueNF {t} (sn : SN t) : ∃ u, Normalizes t u ∧ ∀ v, Normalizes t v → v = u :=
  ⟨_,nfSpec sn,fun _ h => normalUnique h (nfSpec sn)⟩

def Normalizer := ∀ t, SN t → {u // Normalizes t u}
def certified : Normalizer := fun t sn => ⟨nf t sn,nfSpec sn⟩

theorem interchangeable (a b : Normalizer) : a = b := by
  funext t sn
  exact Subtype.ext (normalUnique (a t sn).property (b t sn).property)

theorem resolvedNormal {t} (f : settled t = true) (cl : ∀ ds, expand ds t = t) :
    normal t = true := by
  induction t using Expr.rec
    (motive_2 := fun xs => (xs.map settled).all id = true →
      (∀ ds, xs.map (expand ds) = xs) → (xs.map normal).all id = true) with
  | global k => have := cl [(k,.univ 0)]; simp [expand] at this
  | nil => rfl
  | var | univ => simp [normal]
  | cons =>
    simp only [List.map_cons,List.cons.injEq,forall_and,List.all_cons,id_eq,
      Bool.and_eq_true] at *
    grind
  | _ =>
    simp only [settled,normal,Bool.and_eq_true,expand,Expr.pi.injEq,Expr.lam.injEq,
      Expr.sigma.injEq,Expr.app.injEq,Expr.pack.injEq,Expr.split.injEq,Expr.fam.injEq,
      Expr.intro.injEq,Expr.elim.injEq,forall_and,true_and] at *
    grind

def same (a b : Expr) (x : SN a) (y : SN b) : Bool := nf a x == nf b y

theorem exactJoin {a b} (x : SN a) (y : SN b) :
    same a b x y = true ↔ Join a b := by
  obtain ⟨p,u⟩ := reaches x
  obtain ⟨q,v⟩ := reaches y
  rw [same,beq_iff_eq]
  constructor
  · intro e
    exact ⟨_,p,e.symm ▸ q⟩
  · intro j
    exact unique (p.join.symm.trans (j.trans q.join)) u v

theorem exactConversion {a b} (x : SN a) (y : SN b) :
    same a b x y = true ↔ Converts a b :=
  ⟨fun e => .joined ((exactJoin x y).mp e),fun h => (exactJoin x y).mpr h.meaning⟩

theorem typedSN {d g t a} (ok : Env.audit d true = .ok ()) (w : Formed d g)
    (j : Judges d g t a) : SN (expanded d t) :=
  strongNormalization ok (w.expand ok) (Delta.auditedExpansion ok j)

def expandedNF {d g t a} (ok : Env.audit d true = .ok ()) (w : Formed d g)
    (j : Judges d g t a) := nf (expanded d t) (typedSN ok w j)

theorem expandedNormal {d g t a} (ok : Env.audit d true = .ok ()) (w : Formed d g)
    (j : Judges d g t a) : normal (expandedNF ok w j) = true := by
  obtain ⟨red,p⟩ := reaches (typedSN ok w j)
  have sc : Env.scoped {d with globals := []} = true := by
    simpa only [Env.scoped,List.all_nil,Bool.true_and] using (Bool.and_eq_true _ _ |>.mp (Env.auditScoped ok)).2
  exact resolvedNormal p (Delta.noGlobals (multiType sc (Delta.auditedExpansion ok j) red) rfl)

#print axioms exactConversion
#print axioms expandedNormal
end M1.Total
