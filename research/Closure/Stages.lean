import research.Closure.Layer
namespace Yuta.Closure
open Yuta.Term Yuta.Metatheory

/-- Height of a derivation tree, never an evaluation parameter. -/
def stage : Nat → Family
  | 0 => fun _ => False
  | n+1 => Layer (stage n)

theorem grows (n : Nat) : Le (stage n) (stage (n+1)) := by
  induction n with
  | zero => exact fun _ p => False.elim p
  | succ n ih => exact positive ih

theorem growsTo {i j : Nat} (h : i ≤ j) : Le (stage i) (stage j) := by
  induction h with
  | refl => exact fun _ e => e
  | step _ ih => exact fun f e => grows _ f (ih f e)

def Finite : Family := fun x => ∃ n, stage n x

theorem bounded : Le Finite Holds := by
  rintro x ⟨n,p⟩
  induction n generalizing x with
  | zero => exact False.elim p
  | succ n ih => exact build (positive (fun _ => ih _) x p)

def Eventually (P : Family → Prop) := ∃ n, ∀ m ≥ n, P (stage m)

theorem later {x} (h : Finite x) : Eventually (fun p => p x) := by
  obtain ⟨n,q⟩ := h
  exact ⟨n,fun _ e => growsTo e _ q⟩

theorem laterKind {d g a} (h : Kind Finite d g a) :
    Eventually (fun p => Kind p d g a) := by
  obtain ⟨l,q⟩ := h
  obtain ⟨n,e⟩ := later q
  exact ⟨n,fun _ k => ⟨l,e _ k⟩⟩

theorem laterCopy {d g a} (h : Copy Finite d g a) :
    Eventually (fun p => Copy p d g a) := by
  obtain ⟨x,q,r⟩ := h
  obtain ⟨n,e⟩ := later q
  exact ⟨n,fun _ k => ⟨x,e _ k,r⟩⟩

private theorem guardCopy {c : Prop} {d g a} (h : c → Copy Finite d g a) :
    Eventually (fun p => c → Copy p d g a) := by
  by_cases k : c
  · obtain ⟨n,e⟩ := laterCopy (h k)
    exact ⟨n,fun _ l _ => e _ l⟩
  · exact ⟨0,fun _ _ hc => False.elim (k hc)⟩

theorem laterAsk {d g b} (h : Ask Finite d g b) :
    Eventually (fun p => Ask p d g b) := guardCopy h

theorem laterGive {d g b x} (h : Give Finite d g b x) :
    Eventually (fun p => Give p d g b x) := guardCopy h

theorem laterFill {d g ns xs} (h : Fill Finite d g ns xs) :
    Eventually (fun p => Fill p d g ns xs) := by
  induction ns with
  | nil => exact ⟨0,fun _ _ _ e => by cases e⟩
  | cons i ns ih =>
    obtain ⟨n,r⟩ := ih fun j mem => h j (by simp [mem])
    have head : Eventually (fun p => ∀ x, xs[i]? = some x → Copy p d g x) := by
      cases e : xs[i]? with
      | none => exact ⟨0,fun _ _ _ t => by cases t⟩
      | some x =>
        obtain ⟨k,s⟩ := laterCopy (h i (by simp) x e)
        exact ⟨k,fun _ t _ eq => Option.some.inj eq ▸ s _ t⟩
    obtain ⟨k,s⟩ := head
    refine ⟨max k n,?_⟩
    intro m hm j mem
    rcases List.mem_cons.mp mem with rfl|p
    · exact s m (by omega)
    · exact r m (by omega) _ p
end Yuta.Closure
