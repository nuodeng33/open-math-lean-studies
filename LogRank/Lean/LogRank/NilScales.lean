module

public import LogRank.NilCube

/-! Scale choices separating the full cube coefficient from a small test budget. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.NilTest

theorem scales {n k d : ℕ} (h : 8 * n < k) {U N C : ℝ}
    (hU : 1 ≤ U) (hN : 0 ≤ N) (hC : 0 < C) :
    ∃ L R a ε : ℝ, 1 ≤ L ∧ 2 * (k : ℝ) ≤ L ∧ 1 ≤ R ∧ 0 < a ∧ 0 < ε ∧ ε ≤ 1 ∧
      (2 * (k : ℝ) / L) ^ k ≤ ε ∧
      ((d + d : ℕ) : ℝ) + 1 ≤ ε ^ 2 * (R ^ (2 * k + 1)) ^ 2 ∧
      (a * L ^ n) ^ 2 * U ≤ 1 ∧
      (R ^ n) ^ 4 * N ^ 2 * (C * ε) < a ^ 4 := by
  let K := 2 * (k : ℝ)
  let J := ((d + d : ℕ) : ℝ) + 1
  have hK : 1 ≤ K := by
    unfold K
    exact_mod_cast (show 1 ≤ 2 * k by omega)
  have hJ : 1 ≤ J := by unfold J; simp
  have hK₀ : 0 < K := zero_lt_one.trans_le hK
  have hJ₀ : 0 < J := zero_lt_one.trans_le hJ
  have hU₀ : 0 < U := zero_lt_one.trans_le hU
  let b := (J ^ n) ^ 4 * N ^ 2 * C * (U * K ^ n) ^ 4
  have hb : 0 ≤ b :=
    mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (pow_nonneg hN 2)) hC.le) (by positivity)
  let T := b + 1
  have hT : 1 ≤ T := le_add_of_nonneg_left hb
  have hT₀ : 0 < T := zero_lt_one.trans_le hT
  have hKT : K ≤ K * T := le_mul_of_one_le_right hK₀.le hT
  have hJT : J ≤ J * T := le_mul_of_one_le_right hJ₀.le hT
  refine ⟨K * T, J * T, (U * (K * T) ^ n)⁻¹, (T ^ k)⁻¹,
    hK.trans hKT, hKT, hJ.trans hJT, by positivity, by positivity,
    inv_le_one_of_one_le₀ (one_le_pow₀ hT), ?_, ?_, ?_, ?_⟩
  · change (K / (K * T)) ^ k ≤ (T ^ k)⁻¹
    rw [show K / (K * T) = T⁻¹ by field_simp, inv_pow]
  · change J ≤ ((T ^ k)⁻¹) ^ 2 * ((J * T) ^ (2 * k + 1)) ^ 2
    rw [inv_pow, le_inv_mul_iff₀ (by positivity)]
    calc
      _ ≤ (T ^ k) ^ 2 * J ^ 2 :=
        mul_le_mul_of_nonneg_left (by nlinarith only [hJ]) (by positivity)
      _ = (J * T ^ k) ^ 2 := by ring
      _ ≤ ((J * T) ^ (2 * k + 1)) ^ 2 := by
        apply pow_le_pow_left₀ (by positivity)
        rw [mul_pow]
        have hp : J ≤ J ^ (2 * k + 1) := by
          simpa using pow_le_pow_right₀ hJ (show 1 ≤ 2 * k + 1 by omega)
        exact mul_le_mul hp (pow_le_pow_right₀ hT (by omega)) (by positivity) (by positivity)
  · rw [show (U * (K * T) ^ n)⁻¹ * (K * T) ^ n = U⁻¹ by field_simp,
      inv_pow, inv_mul_le_iff₀ (by positivity), mul_one]
    nlinarith only [hU]
  · rw [← mul_assoc, ← div_eq_mul_inv, inv_pow, ← one_div,
      div_lt_div_iff₀ (by positivity) (by positivity), one_mul]
    calc
      _ = b * T ^ (8 * n) := by
        unfold b
        rw [mul_pow J, mul_pow K, Nat.mul_comm 8 n, pow_mul]
        ring
      _ < T * T ^ (8 * n) :=
        mul_lt_mul_of_pos_right (show b < T by unfold T; linarith) (by positivity)
      _ = T ^ (8 * n + 1) := (pow_succ' _ _).symm
      _ ≤ T ^ k := pow_le_pow_right₀ hT h

end LogRank.NilTest
