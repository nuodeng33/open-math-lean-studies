module

public import LogRank.EquinoxPolar

/-! Two normalized optimal factors respond equally to each contraction. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Equinox

open Finset Real
open scoped Classical
open Matrix Angle Compression LogRankConjecture Volume Subtable
variable {X Y H Z J : Type} {f : X → Y → Bool}
  {U V : Finset X} {T W : Finset Y} {L A B c : ℝ} {r n k : ℕ}


variable [Fintype X] [Fintype Y] [Fintype H] [Fintype J] [Fintype Z]

theorem half_distance (P : Matrix X H ℝ) (Q : Matrix Y H ℝ)
    {D : Matrix J H ℝ} (hD : Moment.Contractive D) :
    √(mass (D*Qᵀ)) - √(mass (D*Pᵀ)) ≤
      √(mass P + mass Q - 2*nuclear (P*Qᵀ)) := by
  obtain ⟨R,hR,h⟩ := polar_test_exists (P*Qᵀ)
  have h₁ : mass (Qᵀ - Pᵀ * R) ≤ mass P + mass Q - 2*nuclear (P*Qᵀ) := by
    rw [mass_diff,mass_trans,transpose_mul,transpose_transpose,← Matrix.mul_assoc,
      trace_mul_comm,← Matrix.mul_assoc,h]
    linarith only [(hR Pᵀ).trans_eq (mass_trans P)]
  refine le_trans (sub_le_sub_left (Real.sqrt_le_sqrt (hR (D*Pᵀ))) _) ?_
  rw [Matrix.mul_assoc D]
  refine (roots _ _).trans (Real.sqrt_le_sqrt ?_)
  rw [← Matrix.mul_sub]
  exact (short_left D hD _).trans h₁

theorem distance (P : Matrix X H ℝ) (Q : Matrix Y H ℝ)
    {D : Matrix J H ℝ} (hD : Moment.Contractive D) :
    |√(mass (D*Pᵀ)) - √(mass (D*Qᵀ))| ≤
      √(mass P + mass Q - 2*nuclear (P*Qᵀ)) := by
  apply abs_sub_le_iff.mpr
  refine ⟨?_,half_distance P Q hD⟩
  rw [add_comm, ← Volume.trans (P*Qᵀ), transpose_mul, transpose_transpose]
  exact half_distance Q P hD

theorem equal_grams (P : Matrix X H ℝ) (Q : Matrix Y H ℝ)
    (h : mass P + mass Q ≤ 2*nuclear (P*Qᵀ)) {D : Matrix J H ℝ}
    (hD : Moment.Contractive D) : mass (D*Pᵀ) = mass (D*Qᵀ) := by
  have he := distance P Q hD
  rw [Real.sqrt_eq_zero_of_nonpos (sub_nonpos.mpr h),abs_nonpos_iff,sub_eq_zero] at he
  exact (Real.sqrt_inj (mass_nn _) (mass_nn _)).mp he

end LogRank.Equinox
