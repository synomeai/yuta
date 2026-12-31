import Yuta.Kernel.SignatureTransport
import Yuta.Kernel.Inversion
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

def arrows (bs : Ctx) (a : Expr) :=
  bs.foldr (fun b t => Expr.pi .once b.mode b.ty t) a

variable {d : Env} {g : Ctx}
theorem applyList {seen bs xs} (ok : Inst d g seen bs xs) (a : Expr) {f}
    (fn : Judges d g f (Yuta.Term.subst seen (arrows bs a))) :
    Judges d g (apps f xs) (Yuta.Term.subst (xs.reverse ++ seen) a) := by
  induction bs generalizing seen xs f with
  | nil => cases ok; exact fn
  | cons b bs ih =>
    cases ok with
    | @cons _ x _ _ _ _ head tail =>
      rw [← runPlug,show arrows (b::bs) a = .pi .once b.mode b.ty (arrows bs a) from rfl,
        runPi,runPlug] at fn
      have next := Judges.app fn (.refl _) (x := x) (.cons (by simpa using head) .nil)
      rw [openOne] at next
      rw [List.reverse_cons,List.append_assoc]
      exact ih tail next

def LocalFields (key : String) : Nat → List Field → Prop
  | _,[] => True
  | n,f::fs => Scoped n (f.binding key).ty ∧ LocalFields key (n+1) fs

/-- A branch remembers the original arguments even when recursive hypotheses
are interleaved. Only the judgment on the supplied arguments varies. -/
structure BranchPrefix (R : List Expr → Ctx → List Expr → Prop) (s : Branch) (seen actual : List Expr) : Prop where
  width : actual.length = s.ctx.length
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
    (x : Expr) (ms : List YutaUsage.Mode) (width : extra.length = added.length)
    (pos : Yuta.Term.subst (extra ++ actual) (.var (extra.length-1)) = x)
    (args : R actual added.reverse extra.reverse) :
    BranchPrefix R (s.push added ms) (x::seen) (extra ++ actual) := by
  refine ⟨by simp [Branch.push,width,p.width],?_,?_⟩
  · simp only [Branch.push,List.map_cons,← width,pos,List.map_map,List.cons.injEq,true_and]
    rw [← p.recover]
    exact List.map_congr_left fun t _ => dropPrefix extra actual t
  · simp only [Branch.push,List.reverse_append]
    apply append p.typed
    simpa using args

theorem BranchPrefix.ihType (p : BranchPrefix R s seen actual) (m x : Expr) (ix : List Expr)
    (closed : Scoped seen.length (.fam key ix)) :
    Yuta.Term.subst (x::actual) (s.ih m ix) =
      apps m (ix.map (Yuta.Term.subst seen) ++ [x]) := by
  have eq := p.arg (b := ⟨lin,.fam key ix⟩) closed
  have inner : (ix.map (Yuta.Term.subst s.originals)).map (Yuta.Term.subst actual) =
      ix.map (Yuta.Term.subst seen) := by
    simp only [Branch.arg,Yuta.Term.subst,mapVars,Expr.fam.injEq,true_and] at eq
    exact eq
  have c : Yuta.Term.subst (x::actual) (lift (s.ctx.length+1) m) = m := by
    rw [← p.width]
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
  motive : ∃ l, Judges d g m (motiveTy key f l)
  methods : Methods d g key m (f.rows.zipIdx.zip (p.zip bs))

variable {key : String} {p : Routes} {m : Expr} {bs : List Expr} {f : Family}

def RowScopes (d : Env) := ∀ key f, family d key = .ok f →
  ∀ row ∈ f.rows, LocalFields key 0 row.fields ∧ rowClosed row = true

theorem selected {cs : Cases} (ok : Methods d g key m cs) {row j bits arm}
    (mem : ((row,j),bits,arm) ∈ cs) :
    ∃ s, branchScope key row bits m = .ok s ∧ Judges d g arm (s.expected key j row m) := by
  induction cs with
  | nil => contradiction
  | cons c cs ih =>
    cases ok with
    | branch scope term rest =>
      rcases List.mem_cons.mp mem with eq | tail
      · cases eq; exact ⟨_,scope,term⟩
      · exact ih rest tail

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

end Yuta.Metatheory
