import Yuta.Kernel_SignatureTransport
import Yuta.Kernel_Inversion

open Yuta.Typing (TypesWith Listed)
open Yuta.Typing.Ordered (asSig)
namespace Yuta.Metatheory
open Yuta.Term Expr

theorem openOne (xs : List Expr) (x e : Expr) :
    Yuta.Term.subst [x] (run (up (plug xs)) e) = Yuta.Term.subst (x::xs) e := by
  rw [← runPlug,← runPlug,runRun]
  congr 1
  funext i
  cases i with
  | zero => rw [Function.comp_apply,up,runVar]; rfl
  | succ i =>
    rw [Function.comp_apply,up,runPlug]
    have h := cancel [x] 0 (plug xs i)
    rw [lift_zero] at h
    rw [show plug (x::xs) (i+1) = plug xs i by simp [plug]]
    exact h

def tele (k : YutaUsage.Calls) (bs : Ctx) (a : Expr) :=
  bs.foldr (fun b t => Expr.pi k b.mode b.ty t) a

theorem _root_.Yuta.Typing.motiveTele (key : String) (f : Yuta.Typing.Decl) (l : Nat) :
    Yuta.Typing.motiveTy key f l = tele .many ((f.shape.indices.drop f.params).map Binder.index)
      (.pi .many .index (.fam key ((List.range f.shape.indices.length).reverse.map Expr.var)) (.univ l)) := by
  unfold Yuta.Typing.motiveTy tele; rw [List.foldr_map]; rfl

theorem familyMotiveTele (key : String) (f : Family) (l : Nat) :
    motiveTy key f l = tele .many (f.indices.map Binder.index)
      (.pi .many .index (.fam key ((List.range f.indices.length).reverse.map Expr.var)) (.univ l)) :=
  Yuta.Typing.motiveTele key (Yuta.Typing.Ordered.decl key f) l

theorem expectedTele (s : Branch) (key : String) (j : Nat) (row : Row) (m : Expr) :
    s.expected key j row m = tele .once s.ctx.reverse (s.goal key j row m) := by
  simp [Branch.expected,tele,List.foldr_reverse]

section
open Yuta.Typing (Resolution Sig InstsWith)
variable {resolve : Resolution} {d : Sig} {g : Ctx}

/-- One argument exposes the function type and instantiates its remaining telescope. -/
theorem stepTele {seen k a f x bs} {b : Binder}
    (hx : TypesWith resolve d g x (Yuta.Term.subst seen b.ty))
    (fn : TypesWith resolve d g f (Yuta.Term.subst seen (tele k (b::bs) a))) :
    TypesWith resolve d g (.app f x) (Yuta.Term.subst (x::seen) (tele k bs a)) ∧
    TypesWith resolve d g f (.pi k b.mode (Yuta.Term.subst seen b.ty) (run (up (plug seen)) (tele k bs a))) := by
  rw [← runPlug,show tele k (b::bs) a = .pi k b.mode b.ty (tele k bs a) from rfl,runPi,runPlug] at fn
  have next := Yuta.Typing.Derivation.app (conversion := true) fn (.refl _) (x := x) (.cons (by simpa using hx) .nil)
  rw [openOne] at next
  exact ⟨next,fn⟩

theorem useTele {seen bs xs k a t} (ok : InstsWith resolve d g seen bs xs)
    (fn : TypesWith resolve d g t (Yuta.Term.subst seen (tele k bs a))) :
    TypesWith resolve d g (apps t xs) (Yuta.Term.subst (xs.reverse ++ seen) a) := by
  induction bs generalizing seen xs t with
  | nil => cases ok; exact fn
  | cons b bs ih =>
    cases ok with
    | cons head tail =>
      rw [List.reverse_cons,List.append_assoc]
      exact ih tail (stepTele head fn).1
end

variable {d : Env} {g : Ctx}
def LocalFields (key : String) : Nat → List Field → Prop
  | _,[] => True
  | n,f::fs => Scoped n (f.binding key).ty ∧ LocalFields key (n+1) fs

/-- A branch remembers the original arguments even when recursive hypotheses
are interleaved. Only the judgment on the supplied arguments varies. -/
structure BranchPrefix (R : List Expr → Ctx → List Expr → Prop) (s : Branch) (seen actual : List Expr) : Prop where
  recover : s.originals.map (Yuta.Term.subst actual) = seen
  typed : R [] s.ctx.reverse actual.reverse

variable {R : List Expr → Ctx → List Expr → Prop} {s : Branch} {seen actual : List Expr}
theorem BranchPrefix.arg (p : BranchPrefix R s seen actual) {b : Binder}
    (closed : Scoped seen.length b.ty) :
    Yuta.Term.subst actual (s.arg b).ty = Yuta.Term.subst seen b.ty := by
  simp only [Branch.arg,compose,p.recover]
  exact closed _ _ rfl

theorem BranchPrefix.more (p : BranchPrefix R s seen actual)
    (append : ∀ {seen bs xs cs ys}, R seen bs xs → R (xs.reverse ++ seen) cs ys →
      R seen (bs ++ cs) (xs ++ ys)) {added : Ctx} {extra : List Expr}
    (x : Expr) (ms : List YutaUsage.Grant) (width : extra.length = added.length)
    (pos : Yuta.Term.subst (extra ++ actual) (.var (extra.length-1)) = x)
    (args : R actual added.reverse extra.reverse) :
    BranchPrefix R (s.push added ms) (x::seen) (extra ++ actual) := by
  refine ⟨?_,?_⟩
  · simp only [Branch.push,List.map_cons,← width,pos,List.map_map,List.cons.injEq,true_and]
    rw [← p.recover]
    exact List.map_congr_left fun t _ => dropPrefix extra actual t
  · simp only [Branch.push,List.reverse_append]
    apply append p.typed
    simpa using args

theorem BranchPrefix.ihType (p : BranchPrefix R s seen actual) (m x : Expr) (ix : List Expr)
    (closed : Scoped seen.length (.fam key ix))
    (len : actual.reverse.length = s.ctx.reverse.length) :
    Yuta.Term.subst (x::actual) (s.ih m ix) =
      apps m (ix.map (Yuta.Term.subst seen) ++ [x]) := by
  have eq := p.arg (b := ⟨lin,.fam key ix⟩) closed
  have inner : (ix.map (Yuta.Term.subst s.originals)).map (Yuta.Term.subst actual) =
      ix.map (Yuta.Term.subst seen) := by
    simp only [Branch.arg,Yuta.Term.subst,mapVars,Expr.fam.injEq,true_and] at eq
    exact eq
  have c : Yuta.Term.subst (x::actual) (lift (s.ctx.length+1) m) = m := by
    simp only [List.length_reverse] at len
    rw [← len]
    exact (cancel (x::actual) 0 m).trans (lift_zero m)
  have a : (ix.map (fun z => lift 1 (Yuta.Term.subst s.originals z))).map
      (Yuta.Term.subst (x::actual)) = ix.map (Yuta.Term.subst seen) := by
    rw [← inner,List.map_map,List.map_map]
    exact List.map_congr_left fun t _ => dropPrefix [x] actual _
  unfold Branch.ih
  rw [← runPlug,runApps,runPlug,c,List.map_append,a,List.map_cons,List.map_nil]
  simp [Yuta.Term.subst,mapVars,lift_zero]

structure Elimination (d : Env) (g : Ctx) (key : String) (p : Routes)
    (m : Expr) (bs : List Expr) (f : Family) : Prop where
  found : family d key = .ok f
  routes : p.length = f.rows.length
  arms : bs.length = f.rows.length
  motive : ∃ l, TypesWith Listed (asSig d) g m (motiveTy key f l)
  methods : Methods d g key m (f.rows.zipIdx.zip (p.zip bs))

variable {key : String} {p : Routes} {m : Expr} {bs : List Expr} {f : Family}

def RowScopes (d : Env) := ∀ key f, family d key = .ok f →
  ∀ row ∈ f.rows, LocalFields key 0 row.fields ∧ rowClosed row = true

theorem selected {cs : Cases} (ok : Methods d g key m cs) {row j bits arm}
    (mem : ((row,j),bits,arm) ∈ cs) :
    ∃ s, branchScope key row bits m = .ok s ∧ TypesWith Listed (asSig d) g arm (s.expected key j row m) := by
  obtain ⟨_,scope,term⟩ := Yuta.Typing.selected ok mem
  exact ⟨_,Yuta.Typing.Ordered.scopeZero.mpr scope,term⟩

theorem caseBodies {rs : List Row} {p : Routes} {bs : List Expr}
    (routes : p.length = rs.length) (arms : bs.length = rs.length) :
    (rs.zipIdx.zip (p.zip bs)).map (fun x => x.2.2) = bs := by
  change List.map (Prod.snd ∘ Prod.snd) _ = _
  rw [← List.map_map, List.map_snd_zip, List.map_snd_zip] <;> simp [routes,arms]

theorem caseOfArm {rs : List Row} {p : Routes} {bs : List Expr} {x : Expr}
    (routes : p.length = rs.length) (arms : bs.length = rs.length) (mem : x ∈ bs) :
    ∃ c ∈ rs.zipIdx.zip (p.zip bs), c.2.2 = x :=
  List.mem_map.mp (by rw [caseBodies routes arms]; exact mem)

theorem zipAt {α β : Type} {xs : List α} {ys : List β} {x y} {i : Nat}
    (a : xs[i]? = some x) (b : ys[i]? = some y) : (xs.zip ys)[i]? = some (x,y) := by
  exact List.getElem?_zip_eq_some.mpr ⟨a,b⟩

/-- The row, route and method at a constructor tag form one case. -/
theorem caseAt {rows : List Row} {j : Nat} {row arm bits}
    (tag : rows[j]? = some row) (a : bs[j]? = some arm) (r : p[j]? = some bits) :
    (rows.zipIdx.zip (p.zip bs))[j]? = some ((row,j),bits,arm) :=
  zipAt (by simp [tag]) (zipAt r a)

theorem caseMember {rows : List Row} {j : Nat} {row arm bits}
    (tag : rows[j]? = some row) (a : bs[j]? = some arm) (r : p[j]? = some bits) :
    ((row,j),bits,arm) ∈ rows.zipIdx.zip (p.zip bs) :=
  List.mem_of_getElem? (caseAt tag a r)

end Yuta.Metatheory
