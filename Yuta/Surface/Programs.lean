import Yuta.Surface.Spoken
import Yuta.Surface.Declarations

/-! **A program that was compared does what its source says.** The functions of
a program use each other, so nothing is known of one alone. The relation of
values counts down, and running a call costs something, so what a function
needs of the others is needed for less (`Program.knows`). Termination is not
used: where the source gives a value, the kernel term is that value. -/
namespace Surface.Reread
open UK2 UK2.Expr UK3
open _root_.Param (Sig Declared Decl)
open OneContext.Moves (Even El Ty Vals Shut Ev)
open Meaning (evalAt applyAt)

variable {s : Sig} {M : Marks} {all : List Module} {L : String → Prop} {θ θ₀ : SigMap} {c c₀ : Case}

section
variable (D : Declared s) (full : s.holes = [])
include D full
/-- The former two intermediate statements together suffice for the body
rule. A direct proof of this rule can also use a source derivation. -/
theorem programBodies : BodyRule s M all (Rests s) := by
  intro v c L θ p name b a t y m J N ρ o H still ka kt q rest S ev
  obtain ⟨e,r,d,L',θ',q',z,w,x,m',g',fams,meets⟩ :=
    compared D full q still H.made H.good kt ka.live (ka.mean θ rfl) rest
  have H' : Here s M L' θ' v e := ⟨m',g',by rw [fams]; exact H.marked.on x.fam⟩
  have k' : IsTy s (One θ') L' a :=
    ⟨ka.live.mono w,fun _ e => by cases e; rw [x.act ka.live]; exact ka.mean θ rfl⟩
  have j := (speaks D full deep).check H' k' q' z (S.on H x) ev
  rw [x.act ka.live] at j
  exact j.meets meets

/-- Below its parameters, a function that was compared says what the source says. -/
theorem entered {p name own m b} (H₀ : Here s M Plain θ₀ own c₀)
    (rest : ∀ vars a t e y, everywhere 256 (sameBody p name b a t) {own with vars} e = .ok y → Rests s {own with vars} b a) :
    ∀ {xs a t vars u c L θ ρ K y}, (∀ J, J < K → Knows s M all m J θ₀ own) → Ext Plain θ₀ θ → Here s M L θ u c → Here s M L θ {own with vars} c → c.waiting = [] →
      IsTy s (One θ) L a → In L 0 t → enter p name own b xs a t vars u c = .ok y → Env s M all K θ ρ vars →
      (xs = [] → ∀ {J N o}, J+cost N < K → evalAt all N m ρ b = some o → At s M all J o (θ.act t) (θ.act a)) ∧
      (xs ≠ [] → At s M all K (.fn m ρ xs b) (θ.act t) (θ.act a)) := by
  exact entriesOfBodies (programBodies D full) H₀ rest

/-- **Every function of a program that was compared is what the source says**, for calls of any cost. -/
theorem Program.knows {views} (P : Program s M all views) : ∀ K {θ c m v}, views θ c m v → Knows s M all m K θ v := by
  exact P.knowsFrom (entriesOfBodies (programBodies D full))

/-- **The kernel function that a name means is the value that the source gives
to the name**, for calls of any cost. -/
theorem Program.right {views} (P : Program s M all views) {m v x f p ts N w} (vw : views θ c m v) (nm : Names v x f) (ev : evalAt all N m [] (.name p x ts) = some w) (K) :
    At s M all K w (θ.act (.global f.key)) (θ.act f.ty) := (P.knows D full (K+cost N) vw x f nm).2 p ts N K w (Nat.le_refl _) ev

/-- A function without parameters whose body was compared: in a case that is
good for the constants, its kernel term is what was read. -/
theorem Program.compared {views} (P : Program s M all views) {m v x f m' g b} (vw : views θ c m v) (nm : Names v x f)
    (hb : Meaning.body all m x = some (m',g)) (db : g.body = some b) (none_ : g.params = []) (no : ∀ p, b ≠ .name p "refl" []) :
    ∃ own a whole e r d L' θ₀ c₀ θ', views θ₀ c₀ m' own ∧ Ev (θ.act (.global f.key)) (θ₀.act whole) ∧ Ev (θ.act f.ty) (θ₀.act a) ∧ check deep b a own e = .ok (r,d) ∧ d.waiting = [] ∧
      Ext Plain θ₀ θ' ∧ Good L' θ' s own e ∧ Meets s (θ₀.act a) (θ₀.act whole) (θ'.act r) := by
  rcases P.told vw nm hb db with ⟨p,e,_⟩ | ⟨θ₀,c₀,own,a,whole,vo,kf,eq,kw,ag,p,name,u,y,_,q,rest⟩
  · exact (no p e).elim
  obtain ⟨still,z,H⟩ := P.here vo
  rw [none_] at q
  have q : everywhere 256 (sameBody p name b a whole) {own with vars := []} c₀ = .ok y := q
  have same : {own with vars := []} = own := by rw [← z]
  have rest := rest _ _ _ _ _ q
  rw [same] at q rest
  obtain ⟨e,r,d,L',θ',h,b,_,x,_,g,_,meets⟩ := Reread.compared D full q still H.made H.good kw kf.live (kf.mean θ₀ rfl) rest
  exact ⟨own,a,whole,e,r,d,L',θ₀,c₀,θ',vo,ag,eq,h,b,x,g,meets⟩
end
#print axioms Program.right
end Surface.Reread
