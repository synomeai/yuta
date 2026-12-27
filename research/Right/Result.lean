import research.Right.Direct

namespace Right
open Surface Surface.Reread
open UK2 (Expr)
open UK3 (In)
open _root_.Param (Sig Declared)
open OneContext.Moves (Ev)
open Meaning (evalAt)

variable {s : Sig} {M : Marks} {all : List Module} {views : Views₀}
  {θ : SigMap} {c : Case}

/-- The old way of justifying a body can still be used separately
for each function. The other alternative checks the local closures. -/
def Justified (s : Sig) (M : Marks) (θ : SigMap) (own : View) (c : Case)
    (xs : List String) (b : Syn) (a t : Expr) : Prop :=
  (∃ n, Direct.route n own c [] xs b a t = true) ∨
  ∃ p name u r, Here s M Plain θ u c ∧ enter p name own b xs a t [] u c = .ok r ∧
    ∀ vars a t e y, everywhere 256 (sameBody p name b a t) {own with vars} e = .ok y →
      Rests s {own with vars} b a

/-- Only a body containing a local function needs additional evidence.
Any equivalent implementation in any view of the defining module suffices.
Its membership follows from Compared, without a second typing hypothesis. -/
def Routed (s : Sig) (M : Marks) (all : List Module) (views : Views₀) : Prop :=
  ∀ {θ c m v x f m' d b}, views θ c m v → Names v x f →
    Meaning.body all m x = some (m',d) → d.body = some b → noFn b = false →
    ∃ θ' c' own a whole, views θ' c' m' own ∧ In Plain 0 a ∧ In Plain 0 whole ∧
      Ev (θ.act f.ty) (θ'.act a) ∧ Ev (θ.act (.global f.key)) (θ'.act whole) ∧
      Justified s M θ' own c' (d.params.map nameOf) b a whole

theorem routed_of (P : Program s M all views) : Routed s M all views := by
  intro θ c m v x f m' d b vw nm hb db no
  rcases P.told vw nm hb db with ⟨_,rfl,_⟩ | ⟨θ',c',own,a,t,vo,ka,eq,kt,ag,rest⟩
  · cases no
  exact ⟨θ',c',own,a,t,vo,ka.live,kt,eq,ag,.inr rest⟩

section
variable (D : Declared s) (full : s.holes = []) (P : Compared s M all views)
  (R : Routed s M all views)
include D full P R

/-- The global induction follows Program.knows. Both ways of justifying
a body need global names only at strictly smaller indices. -/
theorem knows : ∀ K {θ c m v}, views θ c m v → Knows s M all m K θ v := by
  intro K
  induction K using Nat.strongRecOn with
  | ind K ih =>
    intro θ c m v vw x f nm
    refine ⟨(P.names vw nm).1,fun p ts N J w le ev => ?_⟩
    cases N with
    | zero => simp [evalAt] at ev
    | succ N =>
    have lt : cost N + 1 < cost (N+1) := by have := costStep N; have := Nat.zero_le (N*(cost N+1)); omega
    obtain ⟨n₁,n₂⟩ := P.names vw nm
    have l : Meaning.local_ ([] : List (String × Meaning.Val)) x ts = none := by unfold Meaning.local_; split <;> rfl
    rw [evalAt.eq_def] at ev
    dsimp only at ev
    rw [l] at ev
    dsimp only at ev
    rw [ite_eq_right (by simp [n₁]),ite_eq_right (by simp [n₂])] at ev
    obtain ⟨⟨m',d⟩,hb,ev⟩ := boundOption ev
    obtain ⟨b,db,ev⟩ := boundOption ev
    have names : d.params.map nameOf = d.params.map Meaning.paramName := List.map_congr_left fun a _ => nameParam a
    have body :
        (∃ p, b = .name p "refl" [] ∧ "refl" ∉ d.params.map nameOf ∧ Ends s M d.params.length (θ.act f.ty)) ∨
        ∃ θ' c' own a whole, views θ' c' m' own ∧ In Plain 0 a ∧ In Plain 0 whole ∧
          Ev (θ.act f.ty) (θ'.act a) ∧ Ev (θ.act (.global f.key)) (θ'.act whole) ∧
          Justified s M θ' own c' (d.params.map nameOf) b a whole := by
      cases no : noFn b with
      | false => exact .inr (R vw nm hb db no)
      | true =>
        rcases P.told vw nm hb db with law | ⟨θ',c',own,a,t,vo,ka,eq,kt,ag,pos,name,u,r,Hu,q⟩
        · exact .inl law
        exact .inr ⟨θ',c',own,a,t,vo,ka.live,kt,eq,ag,
          .inr ⟨pos,name,u,r,Hu,q,fun _ _ _ _ _ _ => Calm.rests no _ _⟩⟩
    rcases body with ⟨_,rfl,ne,ends⟩ | ⟨θ',c',own,a,whole,vo,ka,kt,eq,ag,just⟩
    · split at ev
      · rename_i e
        rw [List.isEmpty_iff.mp e] at ends
        cases N with
        | zero => simp [evalAt] at ev
        | succ N =>
          rw [evalAt.eq_def] at ev
          cases ev
          exact .proof ends
      · rename_i e
        cases ev
        rw [← names]
        exact Ends.at (fun e' => e (by simpa using e')) (by simpa using ends) ne rfl
    have i : Is s (One θ') Plain whole a := by
      refine ⟨kt,ka,fun η e => ?_⟩
      cases e
      obtain ⟨_,_,key,en,_,mem,st,_⟩ := nm
      have el := (P.here vw).2.2.good.right.fns key en f mem st
      rw [SigMap.act] at ag
      exact (el.even ag).conv eq
    obtain ⟨still,none_,H₀⟩ := P.here vo
    have H₁ : Here s M Plain θ' {own with vars := []} c' := by
      have : {own with vars := []} = own := by rw [← none_]
      rw [this]; exact H₀
    have go :
        (d.params.map nameOf = [] → ∀ {J N o}, J+cost N < K → evalAt all N m' [] b = some o →
          At s M all J o (θ'.act whole) (θ'.act a)) ∧
        (d.params.map nameOf ≠ [] →
          At s M all K (.fn m' [] (d.params.map nameOf) b) (θ'.act whole) (θ'.act a)) := by
      rcases just with ⟨n,q⟩ | ⟨_,_,_,_,Hu,q,rest⟩
      · exact Direct.routeSound D full H₀ n (fun I l => ih I l vo) (.refl _ _) H₀ H₁ still i q .nil
      · exact entered D full H₀ rest (fun I l => ih I l vo) (.refl _ _) Hu H₁ still i.ty kt q .nil
    refine At.conv ?_ ag eq
    split at ev
    · rename_i e
      exact go.1 (by rw [List.isEmpty_iff.mp e]; rfl) (by omega) ev
    · rename_i e
      cases ev
      rw [← names]
      exact (go.2 fun e' => e (by simpa using e')).down (by omega)

/-- **The kernel function that a name means is the value that the source gives
to the name**, for calls of any cost. -/
theorem right {m v x f p ts N w} (vw : views θ c m v) (nm : Names v x f) (ev : evalAt all N m [] (.name p x ts) = some w) (K) :
    At s M all K w (θ.act (.global f.key)) (θ.act f.ty) := (knows D full P R (K+cost N) vw x f nm).2 p ts N K w (Nat.le_refl _) ev

end

def WithResults : Prop := ∀ {s : Sig} {M : Marks} {all : List Module} {views : Views₀},
  Declared s → s.holes = [] → Compared s M all views → Routed s M all views →
  ∀ {θ c m v x f p ts N w}, views θ c m v → Names v x f →
    evalAt all N m [] (.name p x ts) = some w →
    ∀ K, At s M all K w (θ.act (.global f.key)) (θ.act f.ty)

theorem withResults : WithResults := by
  intro s M all views D full P R θ c m v x f p ts N w vw nm ev K
  exact right D full P R vw nm ev K
#print axioms withResults
end Right

namespace Right
open Surface Surface.Reread

/-- Remaining target. Keep Compared as a hypothesis, even on accepted
inputs. This does not ask for claim 1. No implication from a failed search
for Routed to failure of this proposition is intended. -/
def ForAcceptedFunctions : Prop :=
  ∀ text ms full built, Accepted text ms full built →
    let ps := placedOf full built
    let srcs := Placing.sources full ps
    let s := built.world.env.kernel.fams.sig
    let pieces := ps.map (·.piece)
    let M := marksOf pieces
    _root_.Param.Declared s → s.holes = [] → Compared s M srcs (Joined pieces) →
      ∀ {θ c m v x f p ts N w}, Joined pieces θ c m v → Names v x f →
        Meaning.evalAt srcs N m [] (.name p x ts) = some w →
        ∀ K, At s M srcs K w (θ.act (.global f.key)) (θ.act f.ty)
end Right
