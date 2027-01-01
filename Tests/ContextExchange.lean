import Yuta.Kernel_Exchange
import Yuta.Kernel_Tables

/-! The exchange of modules at work. `S` is a hole of type `Type`, with a
start, a step and a test. One side counts modulo 2, the other modulo 4. "Same
parity" is kept by all three, so every accepted client of type `B` has one
answer. The guards at the end
ask the checker for the premises. -/
namespace Tests.ContextExchange
open Yuta.Term Yuta.Term.Expr Yuta.Metatheory YutaUsage Yuta.Typing Yuta.Admission Yuta.Admission.Many

abbrev many : Grant := .reuse
def B := fam "B" []
def tag (k : String) (j : Nat) := intro k j []
def cases_ (k : String) (n : Nat) (ty : Expr) (arms : List Expr) : Expr :=
  .lam .many many (fam k []) (elim k (List.replicate n []) (.lam .many .index (fam k []) ty) arms (.var 0))

/-- `test : S → B`, `step : S → S`, `start : S`, `S : Type`, the newest first. -/
def items : List Yuta.Admission.Item := [⟨many,.pi .many many (.var 2) B,none⟩,⟨many,.pi .many many (.var 1) (.var 2),none⟩,⟨many,.var 0,none⟩,⟨.copied,univ 0,none⟩]

/-- `false` counts modulo 2 and `true` modulo 4. -/
def key (i : Bool) : String := if i then "Q" else "B"
def code : Bool → Nat → Expr
  | false,0 => .lam .many many B (.var 0)
  | false,1 => cases_ "B" 2 B [tag "B" 1,tag "B" 0]
  | true,0 => cases_ "Q" 4 B [tag "B" 0,tag "B" 1,tag "B" 0,tag "B" 1]
  | true,1 => cases_ "Q" 4 (fam "Q" []) [tag "Q" 1,tag "Q" 2,tag "Q" 3,tag "Q" 0]
  | i,2 => tag (key i) 0
  | i,_ => fam (key i) []

/-- The value `m` on both sides. -/
def at_ (m : Nat) : Tup Bool := fun i => tag (key i) (if i then m else m % 2)
def Parity : Rel Bool := fun t => ∃ m < 4, Same t (at_ m)
def hidden : Hidden Bool := fun n => if n = 3 then some fun _ => Parity else none

theorem good : hidden.Good where
  closed := by
    intro n D h _ _ _ j
    simp only [hidden] at h
    split at h <;> cases h
    exact fun ⟨m,l,h⟩ => ⟨m,l,j.symm.trans h⟩
  stable := by
    intro n D _ _ h _
    simp only [hidden] at h
    split at h <;> cases h
    rfl

/-- What an operation gives on a constructor, on both sides. -/
theorem steps {m} (h : m < 4) :
    Same (fun i => .app (code i 1) (at_ m i)) (at_ ((m+1) % 4)) ∧
    Same (fun i => .app (code i 0) (at_ m i)) fun _ => tag "B" (m % 2) := by
  have : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by omega
  constructor <;> intro i <;> cases i <;> rcases this with rfl | rfl | rfl | rfl <;>
    simp only [code,erase,cases_,at_,key,tag,List.map_cons,List.map_nil] <;>
    refine StepsOf.join (Compute.star (n := 8) ?_) <;> rfl

def bits : Yuta.Typing.Decl := ⟨"B",0,some [],[],[⟨[],[]⟩,⟨[],[]⟩]⟩

theorem keep {T : Yuta.Typing.Table} (b : T.find "B" = some bits) : Keeps T hidden code (scope items).ctx := by
  have hs : ∀ {A P}, Means T hidden.reading hidden.reading A P → Same A (fun _ => .var 3) → P = Parity := fun h j =>
    Interp.ofGiven good.given h ⟨3,_,[],rfl,rfl,rfl⟩ j
  have hb : ∀ {A P}, Means T hidden.reading hidden.reading A P → Same A (fun _ => B) → ∀ m < 2, P fun _ => tag "B" m := by
    intro A P h j m l
    obtain ⟨f,I,ys,e,_,_,_,_,rfl⟩ := h.ofFam good.given (xs := []) (by decide) j
    cases b.symm.trans e
    refine .fold Yuta.Admission.Many.Step.mono ⟨m,⟨[],[]⟩,[],?_,.refl _,fun _ => .nil,fun _ => .nil,.nil⟩
    have : m = 0 ∨ m = 1 := by omega
    rcases this with rfl | rfl <;> rfl
  have shut : ∀ {A P t u}, Means T hidden.reading hidden.reading A P → Same t u → P u → P t := fun h j x => h.closed good.given j.symm x
  intro j c e
  match j,e with
  | 0,e =>
    cases e
    refine ⟨(nomatch ·),fun _ P p => ?_⟩
    obtain ⟨P',R,p',_,r,rfl⟩ := p.ofPi good.given (k := .many) (b := many) (a := fun _ => .var 3) (e := fun _ => B) (.eq fun i => by simp [image,behind,hidden,Scope.at_,scope,Scope.add,Scope.bind,place,placeAll,up,Yuta.Term.lift,mapVars,run,atDepth,B])
    cases hs p' (.refl _)
    rintro x ⟨m,l,h⟩ Q q
    exact shut (r _ _ q) (((Same.refl _).app h).trans (steps l).2) (hb (r _ _ q) (.eq fun _ => by simp [Yuta.Term.subst,mapVars,B]) _ (Nat.mod_lt _ (by decide)))
  | 1,e =>
    cases e
    refine ⟨(nomatch ·),fun _ P p => ?_⟩
    obtain ⟨P',R,p',_,r,rfl⟩ := p.ofPi good.given (k := .many) (b := many) (a := fun _ => .var 3) (e := fun _ => .var 4) (.eq fun i => by simp [image,behind,hidden,Scope.at_,scope,Scope.add,Scope.bind,place,up,Yuta.Term.lift,mapVars,run,atDepth])
    cases hs p' (.refl _)
    rintro x ⟨m,l,h⟩ Q q
    cases hs (r _ _ q) (.eq fun _ => by simp [Yuta.Term.subst,mapVars])
    exact ⟨_,Nat.mod_lt _ (by decide),((Same.refl _).app h).trans (steps l).1⟩
  | 2,e =>
    cases e
    refine ⟨(nomatch ·),fun _ P p => ?_⟩
    cases hs p (.eq fun i => by simp [image,behind,hidden,Scope.at_,scope,Scope.add,Scope.bind,place,up,Yuta.Term.lift,mapVars,run,atDepth])
    exact ⟨0,by decide,.eq fun i => by cases i <;> rfl⟩
  | 3,e => cases e; exact ⟨fun _ => ⟨.many,[],0,rfl⟩,fun h => by cases h⟩
  | _+4,e => simp [scope,items,Scope.add,Scope.bind] at e

/-- Every accepted client of `S` that answers with a `B` has one answer. -/
theorem oneAnswer {D : Fams} (T : Yuta.Admission.Table D) (K : Declared D.sig) (b : D.sig.fams.find "B" = some bits)
    (ok : Built D items) (fill : ∀ i, Moved D (code i) (scope items).ctx []) (first : firstOrder D.sig.fams "B" = true)
    {t u} (client : TermOK D (scope items) t B u) :
    ∃ v, (∀ i, Shows D.sig.fams v (erase (((scope items).map (code i) []).at_ t))) ∧
      ∀ i w, Shows D.sig.fams w (((scope items).map (code i) []).at_ t) → w = v :=
  modules good T K ok fill (keep b) client (by simp [Scope.at_,place,placeAll,B,firstTy,firstArgs,first,b,bits])

/-! The checker accepts the table, the module, both fillings and a client. -/
def states : Yuta.Typing.Decl := ⟨"Q",0,some [],[],List.replicate 4 ⟨[],[]⟩⟩
def table : Option ((D : Fams) × Log D) := [bits,states].foldlM (fun ⟨_,l⟩ f =>
  match dataR l.tabled.table.1 f [] with
  | .isTrue ok => some ⟨_,l.push f [] ok⟩
  | .isFalse _ => none) ⟨_,.nil⟩
def accepts (is : List Yuta.Admission.Item) (t a : Expr) : Bool := (do
  let ⟨D,l⟩ ← table
  let ok := l.tabled.table.1.ready
  let m ← is.reverse.foldlM (fun (m : Module D) i => m.push ok i) (Module.empty (D := D))
  return @decide _ (termR ok m.known t a)).getD false
def client : Expr := .app (.var 0) (.app (.var 1) (.app (.var 1) (.app (.var 1) (.var 2))))

#guard accepts items client B
#guard [false,true].all fun i => (items.zipIdx.all fun (x,n) => accepts [] (code i n) (subst (((List.range 4).drop (n+1)).map (code i)) x.ty))
#guard [false,true].all fun i => compute (subst ((List.range 4).map (code i)) client) matches .ok (.intro "B" 1 [])
#guard table.any fun ⟨D,_⟩ => firstOrder D.sig.fams "B"

#print axioms oneAnswer
end Tests.ContextExchange
