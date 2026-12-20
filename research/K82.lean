import research.K81Ticket

namespace Research.K82
open K81 K81.Ticket
variable {I B : Type} {ρ : I → B} {V : I → Type} {b : B}

-- The equality constrains the fibre. No equality on V is needed.
abbrev Box (ρ : I → B) (V : I → Type) (b : B) :=
  Σ i, {_v : V i // ρ i = b}

def box : Out ρ V b → Box ρ V b
  | .back i v => ⟨i,v,rfl⟩

def unbox : Box ρ V b → Out ρ V b
  | ⟨i,v,e⟩ => e ▸ Out.back i v

theorem round (x : Out ρ V b) : unbox (box x) = x := by cases x; rfl
theorem reverseRound (x : Box ρ V b) : box (unbox x) = x := by
  obtain ⟨i,v,rfl⟩ := x
  rfl

def elim {T : B → Type} (k : ∀ i, V i → T (ρ i)) (x : Box ρ V b) : T b :=
  match x with | ⟨i,v,e⟩ => e ▸ k i v

theorem same {T : B → Type} (k : ∀ i, V i → T (ρ i)) (x : Box ρ V b) :
    elim k x = (match unbox x with | .back i v => k i v) := by
  obtain ⟨i,v,rfl⟩ := x
  rfl

-- Exact K8.1 boundary including the dependent return value.
theorem result (x : Box Private.boundary W q) :
    elim (T := fun _ => Result W) (fun i v => ⟨i,v⟩) x = unpack (unbox x) := by
  obtain ⟨i,v,rfl⟩ := x
  rfl

theorem blocked (x : Box Private.boundary W (.pending n)) : False :=
  noEscape (unbox x)

def response (n : Nat) (r : Bool) : Out (fun _ : Public => ()) (fun _ => Unit) () :=
  .back (exit n r) ()

def tag (i : Public) := match i with | .spent => true | .held _ => false

theorem keep (n : Nat) (r : Bool) : tag (box (response n r)).1 = r := by cases r <;> rfl
theorem lose (n : Nat) : ¬ ∃ f : Unit → Bool, ∀ r, f (box (response n r)).2.val = r := by
  rintro ⟨f,h⟩
  exact Bool.false_ne_true ((h false).symm.trans (h true))
end Research.K82
