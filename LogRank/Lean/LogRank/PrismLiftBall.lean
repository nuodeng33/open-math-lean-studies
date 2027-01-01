module

public import LogRank.PrismLiftProbe

/-! Pass fixed-direction estimates to the whole unit ball. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.PrismLift

open Finset Real Matrix Jet Moment
open scoped Classical
variable {K e q m : ℕ}

variable {H L Z I Y : Type} [Fintype H] [Fintype L] [Fintype Z] [Fintype I]
    {Q : Matrix Z (H × L) ℝ} {U : Finset Y}

variable {v : H → ℝ} {w : L → ℝ}

theorem right_scale (Q : Matrix Z (H × L) ℝ) (v : H → ℝ) (w : L → ℝ) (a : ℝ) :
    test Q (tens v (a • w)) = a^2 * test Q (tens v w) := by
  have he : tens v (a • w) = a • tens v w := by
    funext ⟨i,j⟩
    simp [tens,mul_left_comm]
  rw [he,test_mul]

theorem right_zero (Q : Matrix Z (H × L) ℝ) (v : H → ℝ) :
    test Q (tens v 0) = 0 := by
  simpa using right_scale Q v (0 : L → ℝ) 0

theorem enlarge (h : w ⬝ᵥ w ≤ 1) (hp : 0 < w ⬝ᵥ w) :
    ∃ a : ℝ, 1 ≤ a^2 ∧ (a • w) ⬝ᵥ (a • w) = 1 := by
  refine ⟨(√(w ⬝ᵥ w))⁻¹,?_,?_⟩
  · rw [inv_pow,Real.sq_sqrt hp.le]
    exact (one_le_inv₀ hp).mpr h
  rw [smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,← mul_assoc,
    ← sq,inv_pow,Real.sq_sqrt hp.le,inv_mul_cancel₀ hp.ne']

theorem right_ball {a : ℝ} (ha : 0 ≤ a)
    (hu : ∀ w : L → ℝ, w ⬝ᵥ w = 1 → test Q (tens v w) ≤ a)
    (hw : w ⬝ᵥ w ≤ 1) : test Q (tens v w) ≤ a := by
  rcases (Angle.nn w).eq_or_lt with hh|hh
  · rw [dotProduct_self_eq_zero.mp hh.symm,right_zero]
    exact ha
  obtain ⟨b,hb,hb'⟩ := enlarge hw hh
  have he := hu _ hb'
  rw [right_scale] at he
  exact (le_mul_of_one_le_left (test_nonneg _ _) hb).trans he

theorem right_tail {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) {v : Y → H → ℝ}
    (hu : ∀ w : L → ℝ, w ⬝ᵥ w = 1 →
      (∑ i ∈ U, if a < test Q (tens (v i) w) then (1:ℝ) else 0) ≤ c)
    (hw : w ⬝ᵥ w ≤ 1) :
    (∑ i ∈ U, if a < test Q (tens (v i) w) then (1:ℝ) else 0) ≤ c := by
  rcases (Angle.nn w).eq_or_lt with hh|hh
  · rw [dotProduct_self_eq_zero.mp hh.symm]
    simpa only [right_zero,ite_eq_right (not_lt.mpr ha),sum_const_zero] using hc
  obtain ⟨b,hb,hb'⟩ := enlarge hw hh
  apply le_trans _ (hu _ hb')
  apply sum_le_sum
  intro i _
  rw [right_scale]
  split
  · rename_i h
    rw [ite_eq_left (h.trans_le (le_mul_of_one_le_left (test_nonneg _ _) hb))]
  split <;> norm_num

end LogRank.PrismLift
