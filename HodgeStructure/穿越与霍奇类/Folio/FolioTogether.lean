import FolioSums

namespace Folio
open Finset
variable {I : Type*} [DecidableEq I]

def sides (F : Finset (Finset I)) :=
    ∀ U ∈ F, ∀ V ∈ F, U ⊆ V → U = V

def supported (F : Finset (Finset I)) (P : Finset I → ℚ) :=
    ∀ V, (∀ U ∈ F, ¬ V ⊆ U) → P V = 0

theorem simultaneous (J : Finset I) (b : I → ℚ)
    {F : Finset (Finset I)} (hF : sides F) (a : Finset I → ℤ) :
    ∃ P : Finset I → ℚ, valid J b P ∧ supported F P ∧
       ∀ U ∈ F, P U = (a U : ℚ)*step J b U := by
  choose P ok ht zero using one_top J b
  refine ⟨_,valid_sum F P a (fun i _ => ok i),?_,?_⟩
  · intro V hv
    apply sum_eq_zero
    intro i hi
    rw [zero i V (hv i hi),mul_zero]
  · intro U hU
    rw [sum_eq_single_of_mem U hU,ht]
    intro V hv ne
    have n : ¬ U ⊆ V := fun h => ne (hF _ hU _ hv h).symm
    rw [zero V U n,mul_zero]

theorem separate {F : Finset (Finset I)} (hF : sides F)
    {P : Finset I → ℚ} (hP : supported F P) {U : Finset I} (hu : U ∈ F)
    (J : Finset I) : isolated P U (J \ U) := by
  intro T inc h
  apply hP
  intro V hv he
  have eq := hF U hu V hv (fun _ hx => he (mem_union_left _ hx))
  subst V
  obtain ⟨i,hi⟩ := h
  exact (mem_sdiff.mp (inc hi)).2 (he (mem_union_right _ hi))

end Folio
