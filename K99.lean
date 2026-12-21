import K99.Linear
import K99.Store
import research.Transform

namespace Yuta.K99
-- A certificate may carry a chosen state relation in Type, not just a proof.
abbrev Package {A : Type} (E : A → Type) := Sigma E

def packLaw {A : Type} {S : Spec A} (p : Verified S) :
    Package (fun a => PLift (S a)) := ⟨p.val,⟨p.property⟩⟩

namespace Interaction
open Research.Transform
variable {O : Type} {A B C : Research.Transform.Spec O}

def chain (f : Package (@Cert O A B)) (g : Package (@Cert O B C)) :
    Package (@Cert O A C) :=
  ⟨seq f.1 g.1,compose f.2 g.2⟩

theorem code (f : Package (@Cert O A B)) (g : Package (@Cert O B C)) :
    (chain f g).1 = seq f.1 g.1 := rfl

theorem starts (f : Package (@Cert O A B)) (g : Package (@Cert O B C)) :
    ∃ i s t, (chain f g).2.rel i s t := populated (chain f g).2
end Interaction
end Yuta.K99
