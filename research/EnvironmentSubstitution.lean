import Yuta.Kernel.TypingSubstitution
import Yuta.Kernel.SignatureTransport
import research.DeclarationConnection

open Yuta.Typing (TypesWith Listed)
open Yuta.Typing.Ordered (asSig)
namespace Yuta.Metatheory
open Yuta.Term

open Yuta.Typing.Ordered (sourceEntry sourceFamily found)
variable {d e : Env}

/-- A type fixed by every substitution under n binders passes the scope test. -/
theorem fixedAt_iff {n : Nat} {a : Expr} :
    fixedAt n a = true ↔ ∀ s, run (raises s n) a = a := by
  refine ⟨fixedRun,fun h => ?_⟩
  have eq : restrictVars n = atDepth (raises (fun _ => .univ 0) n) := by
    have val (i : Nat) : raises (fun _ => .univ 0) n i = if i < n then .var i else .univ 0 := by
      clear h
      induction n generalizing i with
      | zero => simp [raises]
      | succ n ih =>
        cases i with
        | zero => rfl
        | succ i => simp [raises,up,ih,apply_ite,lift,mapVars]
    funext k i
    simp only [restrictVars,atDepth,val]
    split <;> simp [lift,mapVars]
  unfold fixedAt
  rw [eq]
  exact beq_iff_eq.mpr (h _)

theorem scopedTel_iff {n : Nat} {bs : Ctx} :
    scopedTel n bs = true ↔ ∀ s, tel (raises s n) bs = bs := by
  refine ⟨fixedTel,?_⟩
  induction bs generalizing n with
  | nil => exact fun _ => rfl
  | cons b bs ih =>
    intro h
    simp only [tel,List.cons.injEq] at h
    exact Bool.and_eq_true _ _ |>.mpr ⟨fixedAt_iff.mpr (fun s => congrArg Binder.ty (h s).1),
      ih (fun s => (h s).2)⟩

theorem Signature.tidy (sig : Signature d) : Yuta.Typing.Tidy (asSig d) := by
  constructor
  · intro k c h
    obtain ⟨e,i,m,_,rfl⟩ := sourceEntry (d := d) (key := k) (c := c)
      ⟨List.mem_of_find?_eq_some h,by simpa using List.find?_some h⟩
    exact fixedAt_iff.mpr (sig.globals e i m)
  · intro k f h
    obtain ⟨u,r,rfl⟩ := sourceFamily h
    refine ⟨Yuta.Typing.Ordered.uniformZero u,?_⟩
    simp only [familyScoped,Bool.and_eq_true,List.all_eq_true]
    refine ⟨⟨fixedAt_iff.mpr (fun s => sig.motive k u r s 0),scopedTel_iff.mpr (sig.indices k u r)⟩,?_⟩
    intro row mem
    have z := sig.rows k u r row mem
    exact ⟨List.all_eq_true.mpr fun a ha => fixedAt_iff.mpr (fun s => z.2.1 s a ha),scopedTel_iff.mpr z.1⟩

theorem Sends.links {abs θ} (w : Sends d e abs θ) :
    Yuta.Typing.Links abs (asSig d) (asSig e) θ Listed := by
  refine ⟨w.closed,?_,?_⟩
  · intro k c h
    obtain ⟨a,i,m,rfl,rfl⟩ := sourceEntry h
    exact w.globals a i m
  · intro k f h
    obtain ⟨a,r,rfl⟩ := sourceFamily h
    obtain ⟨b,z,ix,rows⟩ := w.families k a r
    exact ⟨_,found z,rfl,ix,rows⟩

theorem weaken (sig : Signature d) {g t a} (j : TypesWith Listed (asSig d) g t a) (b : Binder) :
    TypesWith Listed (asSig d) (b::g) (lift 1 t) (lift 1 a) :=
  (Sends.unit sig).links.weaken sig.tidy j b

theorem mapsNext (sig : Signature d) {s g h} (w : Maps d s g h) (a : Binder) :
    Maps d (up s) (a::g) (onBinder s a::h) :=
  ContextMap.bind (fun e => .var e) (weaken sig) w a

theorem substitution (sig : Signature d) {s g h t a} (j : TypesWith Listed (asSig d) g t a)
    (w : Maps d s g h) : TypesWith Listed (asSig d) h (run s t) (run s a) :=
  (Sends.unit sig).links.substitutionOn sig.tidy j (On.ofAll w)

/-- Both halves of the action at once. -/
theorem Sends.at {e : Env} {abs : String → Bool} {θ : SigMap} (w : Sends d e abs θ) (sig : Signature e)
    {s g h t a} (j : TypesWith Listed (asSig d) g t a) (ok : avoids abs t = true) (m : Maps e s (g.map θ.binder) h) :
    TypesWith Listed (asSig e) h (run s (θ.act t)) (run s (θ.act a)) :=
  Yuta.Typing.actsOn (J := TypesWith Listed (asSig e)) (fun v => v)
    (ImageAt.bind (fun e => .var e) (weaken sig)) w.links sig.tidy j ok (On.ofAll m)

/-- Only the globals are filled. -/
theorem Sends.typed {e : Env} {abs : String → Bool} {θ : SigMap} (w : Sends d e abs θ) (sig : Signature e)
    {g t a} (j : TypesWith Listed (asSig d) g t a) (ok : avoids abs t = true) :
    TypesWith Listed (asSig e) (g.map θ.binder) (θ.act t) (θ.act a) := by
  have m : Maps e Expr.var (g.map θ.binder) (g.map θ.binder) :=
    Yuta.Metatheory.ContextMap.refl (fun e => .var e)
  simpa only [idRun,id_eq] using w.at sig j ok m

#print axioms substitution
end Yuta.Metatheory
