import IncidenceSumBase

namespace IncidenceSum

open Finset
open scoped Classical

variable {I M : Type*} [AddCommGroup M]
variable {L : I → M →+ M} {B : Finset I → AddSubgroup M} {c : I → Bool}
variable {i : I} {l : List I} {s : Finset I} {x : M}

theorem consume (h : c i = true) :
    hit L B c (i::l) s = hit L B c l (insert i s) := by
  simp [hit, h]

theorem screen (h : c i = false) :
    x ∈ hit L B c (i::l) s ↔
      ∃ y ∈ hit L B c l (insert i s), ∃ z ∈ hit L B c l s, y + L i z = x := by
  simp only [hit, h, Bool.false_eq_true, ↓reduceIte, AddSubgroup.mem_sup, AddSubgroup.mem_map]
  constructor
  · rintro ⟨y,hy,_,⟨z,hz,rfl⟩,rfl⟩
    exact ⟨y,hy,z,hz,rfl⟩
  · rintro ⟨y,hy,z,hz,rfl⟩
    exact ⟨y,hy,L i z,⟨z,hz,rfl⟩,rfl⟩

end IncidenceSum
