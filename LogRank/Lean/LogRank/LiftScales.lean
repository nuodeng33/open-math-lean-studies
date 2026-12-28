module

public import LogRank.LiftPoint

/-! Scale choices for a compressed signal of degree s against a degree budget k ≥ 6s. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.NilTest

private theorem linear_gap {s k : ℕ} (hs : 1 ≤ s) (h : 6 * s ≤ k) :
    (2 * k + 1 + k) * s * 4 + 1 ≤ (2 * k + 1) * k := by
  have h₁ : 4 * s + 1 ≤ k := by omega
  nlinarith only [Nat.mul_le_mul_left k h, h₁]

theorem linear_scales {s k d : ℕ} (hs : 1 ≤ s) (h : 6 * s ≤ k) {U N C : ℝ}
    (hU : 1 ≤ U) (hN : 0 ≤ N) (hC : 0 < C) :
    ∃ L R a ε : ℝ, 1 ≤ L ∧ 2 * (k : ℝ) ≤ L ∧ 1 ≤ R ∧ 0 < a ∧ 0 < ε ∧ ε ≤ 1 ∧
      (2 * (k : ℝ) / L) ^ k ≤ ε ∧
      ((d + d : ℕ) : ℝ) + 1 ≤ ε ^ 2 * (R ^ (2 * k + 1)) ^ 2 ∧
      (a * (L * R) ^ s) ^ 2 * U ≤ 1 ∧
      C * N ^ 2 * ε < a ^ 4 := by
  let K := 2 * (k : ℝ)
  let J := ((d + d : ℕ) : ℝ) + 1
  have hK : 1 ≤ K := by
    unfold K
    exact_mod_cast (show 1 ≤ 2 * k by omega)
  have hJ : 1 ≤ J := by unfold J; simp
  have hK₀ : 0 < K := zero_lt_one.trans_le hK
  have hJ₀ : 0 < J := zero_lt_one.trans_le hJ
  have hU₀ : 0 < U := zero_lt_one.trans_le hU
  let c := C * N ^ 2 * (U * (K * J) ^ s) ^ 4
  have hc : 0 ≤ c := mul_nonneg (mul_nonneg hC.le (pow_nonneg hN 2)) (by positivity)
  let T := c + 1
  have hT : 1 ≤ T := le_add_of_nonneg_left hc
  have hT₀ : 0 < T := zero_lt_one.trans_le hT
  let L := K * T ^ (2 * k + 1)
  let R := J * T ^ k
  have hL : K ≤ L := le_mul_of_one_le_right hK₀.le (one_le_pow₀ hT)
  have hR : J ≤ R := le_mul_of_one_le_right hJ₀.le (one_le_pow₀ hT)
  have hL₀ : 0 < L := hK₀.trans_le hL
  have hR₀ : 0 < R := hJ₀.trans_le hR
  refine ⟨L, R, (U * (L * R) ^ s)⁻¹, (T ^ ((2 * k + 1) * k))⁻¹,
    hK.trans hL, hL, hJ.trans hR, by positivity, by positivity,
    inv_le_one_of_one_le₀ (one_le_pow₀ hT), ?_, ?_, ?_, ?_⟩
  · have he : K / L = (T ^ (2 * k + 1))⁻¹ := by
      unfold L
      field_simp
    change (K / L) ^ k ≤ _
    rw [he, inv_pow, ← pow_mul]
  · change J ≤ _
    rw [inv_pow, le_inv_mul_iff₀ (by positivity)]
    calc
      _ ≤ (T ^ ((2 * k + 1) * k)) ^ 2 * J ^ 2 :=
        mul_le_mul_of_nonneg_left (by nlinarith only [hJ]) (by positivity)
      _ = (J * T ^ ((2 * k + 1) * k)) ^ 2 := by ring
      _ ≤ (R ^ (2 * k + 1)) ^ 2 := by
        apply pow_le_pow_left₀ (by positivity)
        have hp : J ≤ J ^ (2 * k + 1) := by
          simpa using pow_le_pow_right₀ hJ (show 1 ≤ 2 * k + 1 by omega)
        unfold R
        rw [mul_pow, Nat.mul_comm (2 * k + 1) k, pow_mul]
        exact mul_le_mul_of_nonneg_right hp (by positivity)
  · rw [show (U * (L * R) ^ s)⁻¹ * (L * R) ^ s = U⁻¹ by field_simp,
      inv_pow, inv_mul_le_iff₀ (by positivity), mul_one]
    nlinarith only [hU]
  · have hLR : L * R = (K * J) * T ^ (2 * k + 1 + k) := by
      unfold L R
      rw [pow_add]
      ring
    rw [← div_eq_mul_inv, inv_pow, ← one_div,
      div_lt_div_iff₀ (by positivity) (by positivity), one_mul]
    calc
      _ = c * T ^ ((2 * k + 1 + k) * s * 4) := by
        unfold c
        rw [hLR, mul_pow (K * J), pow_mul T ((2 * k + 1 + k) * s) 4,
          pow_mul T (2 * k + 1 + k) s]
        ring
      _ < T * T ^ ((2 * k + 1 + k) * s * 4) :=
        mul_lt_mul_of_pos_right (show c < T by unfold T; linarith) (by positivity)
      _ = T ^ ((2 * k + 1 + k) * s * 4 + 1) := (pow_succ' _ _).symm
      _ ≤ T ^ ((2 * k + 1) * k) := pow_le_pow_right₀ hT (linear_gap hs h)

end LogRank.NilTest
