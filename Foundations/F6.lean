import Foundations.F5
import K10.StorageDemo
import K98.Batch
import K99

namespace Yuta.F6
universe u v w

-- A dependent telescope of obligations can be the input of a rule.
abbrev Real {A : Type u} (E : A → Type v) := Sigma E

structure Rule (Needs : Type w) {A : Type u} (E : A → Type v) where
  build : Needs → A
  justify : ∀ d, E (build d)

def Rule.apply {N : Type w} {A : Type u} {E : A → Type v} (r : Rule N E)
    (d : N) : Real E := ⟨r.build d,r.justify d⟩

def specialize {X : Type u} {Y : X → Type v} {A : Type w} {E : A → Type}
    (r : Rule (Sigma Y) E) (x : X) : Rule (Y x) E :=
  ⟨fun y => r.build ⟨x,y⟩,fun y => r.justify ⟨x,y⟩⟩

theorem staged {X : Type u} {Y : X → Type v} {A : Type w} {E : A → Type}
    (r : Rule (Sigma Y) E) (x : X) (y : Y x) :
    (specialize r x).apply y = r.apply ⟨x,y⟩ := rfl

namespace Store
open K10.Storage
abbrev Evidence (d : Device) := PLift (Contract d)
abbrev Obligations := Σ src : Verified, Σ dst : Verified, Transfer src.device dst.device

def migrate : Rule Obligations Evidence where
  build d := (exchange d.1 d.2.1 d.2.2).device
  justify d := ⟨(exchange d.1 d.2.1 d.2.2).law⟩

-- A reusable choice: require only two certified endpoints, provided
-- read/load migration is acceptable. No search for a separate certificate.
def auto : Rule (Verified × Verified) Evidence where
  build d := migrate.build ⟨d.1,d.2,copy d.1 d.2⟩
  justify d := migrate.justify ⟨d.1,d.2,copy d.1 d.2⟩

theorem sameAsK103 (a b : Verified) :
    (auto.apply (a,b)).1 = (exchange a b (copy a b)).device := rfl

def partialMove := specialize migrate forward
def concrete := partialMove.apply ⟨reverse,copy forward reverse⟩

-- Produce both an adapter implementation and its law from a weaker input.
-- Sound only because refusal is known before the provider is invoked.
def protect (d : Device) : Device :=
  {d with step := fun s x ok => if ok then d.step s x true else s}

def guardRule : Rule {d : Device // Weak d} Evidence where
  build d := protect d.val
  justify d := ⟨⟨d.property.initial,d.property.append,fun _ _ => rfl⟩⟩

def repaired := guardRule.apply ⟨damaged,passesWeak⟩
def fixed : Verified := ⟨repaired.1,repaired.2.down⟩
example (b : K10.Retry.Certificate) (h : K10.Retry.Host) (xs : Records) :
    observe fixed.device b h xs = observe forward.device b h xs :=
  interchangeable fixed forward b h xs
end Store

namespace Search
open K7 K98 K98.Batch Mixed F4.Sample

-- n distinct operation slots and their dependent, erased proofs.
-- Each proof is a reusable function so the unused alternatives are legal.
def ctx : (n : Nat) → Ctx (2*n+1)
  | 0 => fam
  | n+1 =>
    let g := Ctx.bind (ctx n) .reuse fnTy
    .bind g .ghostReuse (.pi .many .ghostReuse fnTy
      (.app (.var ⟨2*n+2,by omega⟩) (.var 1)))

def spec (n : Nat) : PairGoal (2*n+1) :=
  ⟨.linear,.erased,fnTy,.pi .many .ghostReuse fnTy
    (.app (.var ⟨2*n+2,by omega⟩) (.var 1))⟩

def op (i : Fin n) : Term (2*n+1) := .var ⟨2*i.val+1,by omega⟩
def proof (i : Fin n) : Term (2*n+1) := .var ⟨2*i.val,by omega⟩

def indexed (Γ : Ctx m) (g : PairGoal m) (pairs : List (Term m × Term m)) :=
  (pairs.map (fun p => Term.pack g.ty p.1 p.2)).filter (fun t => (compile 12 Γ t).isSome)

theorem rechecked {Γ : Ctx m} {g : PairGoal m} {ps : List (Term m × Term m)}
    (h : t ∈ indexed Γ g ps) : (compile 12 Γ t).isSome = true :=
  (List.mem_filter.mp h).2

-- Explicit coverage is needed for completeness. Missing an edge is pending.
theorem covers (Γ : Ctx m) (g : PairGoal m) (xs ys : List (Term m))
    (ps : List (Term m × Term m))
    (coverage : ∀ x ∈ xs, ∀ y ∈ ys, (compile 12 Γ (.pack g.ty x y)).isSome = true →
      (x,y) ∈ ps) {t} (h : t ∈ select 12 Γ g xs ys) : t ∈ indexed Γ g ps := by
  rw [select_eq] at h
  obtain ⟨x,hx,h⟩ := List.mem_flatMap.mp h
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h
  obtain ⟨hy,ok⟩ := List.mem_filter.mp hy
  exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨(x,y),coverage x hx y hy ok,rfl⟩,ok⟩

-- Count actual candidate pairs after K98's capacity filter, not time.
def compare (n : Nat) : Nat × Nat × Nat × Bool :=
  let Γ := ctx n
  let g := spec n
  let is := List.finRange n
  let xs := is.map op
  let ys := is.reverse.map proof
  let rs := ys.map (prepare (view 12) Γ)
  let cap := limit g rs
  let need := mass (lo ∘ modes Γ)
  let kept := xs.filter fun x => possible Γ g need cap (prepare (view 12) Γ x)
  let ps := is.map fun i => (op i,proof i)
  let old := select 12 Γ g xs ys
  let new := indexed Γ g ps
  (kept.length * rs.length,ps.length,new.length,old == new)

end Search
end Yuta.F6

namespace Yuta.F6.Search
open K7 K98 K98.Batch
#guard [0,1,2,4,8,16,32].all fun n => compare n == (n*n,n,n,true)
#guard (indexed (ctx 2) (spec 2) [(op 0,proof 1)]).isEmpty
#guard (indexed (ctx 2) (spec 2) [(op 0,proof 0)]).length == 1
#guard (select 12 (ctx 2) (spec 2) [op 0,op 1] [proof 0,proof 1]).length == 2

-- A single reused linear token can pass two isolated type probes.
open F5.Example
def pairGoal : PairGoal 2 := ⟨.linear,.linear,F4.Sample.fnTy,F4.Sample.fnTy⟩
#guard (indexed two pairGoal [(.var 0,.var 0)]).isEmpty
#guard (indexed two pairGoal [(.var 0,.var 1)]).length == 1
end Yuta.F6.Search
