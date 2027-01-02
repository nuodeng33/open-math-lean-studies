import DivisorProbeSingle

namespace DivisorProbe

open Module Submodule
open scoped Classical

variable {U V : Type*} [AddCommGroup U] [Module ℚ U]
    [AddCommGroup V] [Module ℚ V] (b : U ≃ₗ[ℚ] Module.Dual ℚ V)
    {Z : Set V}

variable {I : Type*} (z : I → V) (d : I → ℕ) (D : ℕ)

def low : Set V := z '' {i | d i ≤ D}

theorem sum_low (s : Finset I) (a : I → ℕ)
    (h : ∀ i ∈ s, a i ≠ 0 → d i ≤ D) :
    (∑ i ∈ s, a i • z i) ∈ span ℚ (low z d D) := by
  apply Submodule.sum_mem
  intro i hi
  by_cases ha : a i = 0
  · rw [ha, zero_smul]
    exact Submodule.zero_mem _
  · simpa only [Nat.cast_smul_eq_nsmul] using (span ℚ (low z d D)).smul_mem (a i : ℚ)
      (subset_span (show z i ∈ low z d D from ⟨i,h i hi ha,rfl⟩))

end DivisorProbe
