import IncidenceSumRealize

namespace IncidenceSum

open Finset
open scoped Classical

variable {M A : Type*} [AddCommGroup M] [AddCommGroup A]
variable {l : List (M →+ M)}

theorem fixed_sum (g : Signs l) {I : Type*} (s : Finset I) (z : I → M)
    (h : ∀ i ∈ s, ∃ f ∈ l, f (z i) = z i) : alt l (∑ i ∈ s, z i) = 0 := by
  rw [map_sum]
  refine sum_eq_zero ?_
  intro i hi
  obtain ⟨f,hf,e⟩ := h i hi
  exact stationary_zero hf e (g.2 f hf)

def Covered (l : List (M →+ M)) (z : M) : Prop :=
  ∃ n : ℕ, ∃ y : Fin n → M, z = ∑ i, y i ∧ ∀ i, ∃ f ∈ l, f (y i) = y i

theorem silent (g : Signs l) {x : M} (h : Covered l x) : alt l x = 0 := by
  obtain ⟨_,z,rfl,hz⟩ := h
  exact fixed_sum g univ z (fun i _ => hz i)

theorem separated (g : Signs l) {x y : M} (h : Covered l (x-y)) : alt l x = alt l y := by
  have a := silent g h
  rwa [map_sub, sub_eq_zero] at a

end IncidenceSum
