import DivisorProbeCost

namespace DivisorProbe

open Module Submodule
open scoped Classical

variable {U V : Type*} [AddCommGroup U] [Module ℚ U]
    [AddCommGroup V] [Module ℚ V] (b : U ≃ₗ[ℚ] Module.Dual ℚ V)
    {Z : Set V}

variable {I : Type*} (z : I → V) (d : I → ℕ) (D : ℕ)

theorem one_low (s : Finset I) (a : I → ℕ)
    (h : ∑ i ∈ s, a i * d i ≤ D) (u : U)
    (he : b u (∑ i ∈ s, a i • z i) ≠ 0) :
    ∃ i, d i ≤ D ∧ b u (z i) ≠ 0 := by
  have hc : ∀ i ∈ s, a i ≠ 0 → d i ≤ D := by
    intro i hi ha
    exact (Nat.le_mul_of_pos_left (d i) (Nat.pos_of_ne_zero ha)).trans
      ((Finset.single_le_sum (f := fun i => a i * d i) (fun j _ => Nat.zero_le _) hi).trans h)
  obtain ⟨x,⟨i,hi,rfl⟩,h₀⟩ := from_span b ⟨_,sum_low z d D s a hc,he⟩
  exact ⟨i,hi,h₀⟩

end DivisorProbe
