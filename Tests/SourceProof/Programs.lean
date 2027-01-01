import Tests.SourceProof.Spoken
import Tests.SourceProof.Declarations
import Yuta.Surface_Spoken

/-! **A program that was compared does what its source says.** The functions of
a program use each other, so nothing is known of one alone. The relation of
values counts down, and running a call costs something, so what a function
needs of the others is needed for less (`Program.knows`). Termination is not
used: where the source gives a value, the kernel term is that value. -/
namespace Surface.Reread
open Yuta.Term Yuta.Term.Expr Yuta.Metatheory
open _root_.Yuta.Typing (Sig Declared Decl)
open Yuta.Admission.Moves (Even El Ty Vals Shut Ev)
open Meaning (evalAt applyAt)

variable {s : Sig} {M : Marks} {all : List Spec} {L : String → Prop} {θ θ₀ : SigMap} {c c₀ : Case}

/-- The three possible informative exits of a visit to a source body.
A success relates the very term returned, in the original substitution. -/
structure Visit (s : Sig) (M : Marks) (L : String → Prop) (θ : SigMap)
    (v : View) (c : Case) (e : Syn) (a : Expr) (x : R Expr) : Prop where
  done : ∀ {r d}, x v c = .ok (r,d) → Here s M L θ v d ∧ Is s (One θ) L r a ∧
    ∀ {all home K N ρ w}, Sees s M all home (K+cost N) θ v ρ →
      evalAt all N home ρ e = some w → At s M all K w (θ.act r) (θ.act a)
  never : x v c ≠ .error .never
  request : ∀ {u b}, x v c = .error (.open_ u b) →
    In L 0 u ∧ In L 0 b ∧ El s.fams (θ.act u) (θ.act b)

section
variable (D : Declared s) (full : s.holes = [])
include D full

theorem visitsRead (hs : Hints) (n : Nat) {v e a} (H : Here s M L θ v c) (k : IsTy s (One θ) L a) :
    Visit s M L θ v c e a (check hs n e a) := by
  have j := (reads D full hs n).check (P := One θ) e a H.made (k.on toNow)
  exact {
    done := fun q => ⟨H.on ((keep hs n).check _ _ _ _ _ _ q),j.at H k.live q,
      fun S ev => (speaks D full hs n).check H k q S ev⟩
    never := fun q => j.never q θ H.good rfl
    request := fun q => j.request H.good rfl q }

/-- A successful body comparison agrees with every source evaluation. -/
theorem programBodies : BodyRule s M all (fun _ _ _ => True) := by
  intro hs v c L θ p name b a t y m J N ρ o H ka kt q _ S ev
  obtain ⟨e,r,d,L',θ',H',w,x,q',meets⟩ := H.compared D full ka kt q
  have k' : IsTy s (One θ') L' a :=
    ⟨ka.live.mono w,fun _ e => by cases e; rw [x.act ka.live]; exact ka.mean θ rfl⟩
  have j := ((visitsRead D full hs deep H' k').done q').2.2 (S.on H x) ev
  rw [x.act ka.live] at j
  exact j.meets meets

/-- Below its parameters, a function that was compared says what the source says. -/
theorem entered : Entries s M all := entriesOfBodies (programBodies D full)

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
    ∃ hs own a whole e r d L' θ₀ c₀ θ', views θ₀ c₀ m' own ∧ Ev (θ.act (.global f.key)) (θ₀.act whole) ∧ Ev (θ.act f.ty) (θ₀.act a) ∧ check hs deep b a own e = .ok (r,d) ∧
      Ext Plain θ₀ θ' ∧ Good L' θ' s own e ∧ Meets s (θ₀.act a) (θ₀.act whole) (θ'.act r) := by
  rcases P.told vw nm hb db with ⟨p,e,_⟩ | ⟨θ₀,c₀,own,a,whole,vo,kf,eq,kw,ag,hs,p,name,u,y,_,q⟩
  · exact (no p e).elim
  obtain ⟨z,H⟩ := P.here vo
  rw [none_] at q
  have q : everywhere 256 (sameBody hs p name b a whole) {own with vars := []} c₀ = .ok y := q
  have same : {own with vars := []} = own := by rw [← z]
  rw [same] at q
  obtain ⟨e,r,d,L',θ',out,_,x,h,meets⟩ := H.compared D full kf kw q
  exact ⟨hs,own,a,whole,e,r,d,L',θ₀,c₀,θ',vo,ag,eq,h,x,out.good,meets⟩
end
#print axioms visitsRead
#print axioms programBodies
#print axioms Program.right
end Surface.Reread
