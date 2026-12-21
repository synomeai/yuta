import K97.Frame
namespace Yuta.K97
variable {I S : Type} (P Q R : Assertion I S)

theorem starComm : star P Q = star Q P := by
  funext h
  apply propext
  constructor <;> rintro ⟨a,b,j,p,q⟩ <;> exact ⟨b,a,comm j,q,p⟩

theorem starUnit : star (fun h => h = fun _ => none) P = P := by
  funext h
  apply propext
  constructor
  · rintro ⟨_,b,⟨_,rfl⟩,rfl,p⟩
    exact p
  · exact fun p => ⟨_,h,unit h,rfl,p⟩

theorem starAssoc : star (star P Q) R = star P (star Q R) := by
  funext h
  apply propext
  constructor
  · rintro ⟨_,c,g,⟨a,b,j,p,q⟩,r⟩
    obtain ⟨u,v⟩ := regroup j g
    exact ⟨a,_,v,p,b,c,u,q,r⟩
  · rintro ⟨a,_,g,p,⟨b,c,j,q,r⟩⟩
    obtain ⟨u,v⟩ := regroup (comm j) (comm g)
    exact ⟨_,c,comm v,⟨a,b,comm u,p,q⟩,r⟩

theorem exclusive {a b : Heap I S} {i : I} {x y : S}
    (u : a i = some x) (v : b i = some y) : ¬ Apart a b := by
  intro h
  simpa [u,v] using h i
end Yuta.K97
