module

public import LogRank.LiftMoment

/-! A single small scale controls both the Hankel error and the fourth-power separation. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.NilTest

theorem inverse_scales {s d : ℕ} (hs : 1 ≤ s) (hd : 4 * (s - 1) < d) {U M C : ℝ}
    (hu : 1 ≤ U) (hm : 0 < M) (hc : 0 < C) :
    ∃ ξ a : ℝ, 0 < ξ ∧ ξ < 1 ∧ 0 < a ∧
      (a * (ξ⁻¹) ^ s) ^ 2 * U ≤ 1 ∧ C * ξ ^ d < |a / (M * ξ)| ^ 4 := by
  have hu₀ : 0 < U := zero_lt_one.trans_le hu
  let c := U⁻¹
  have hcp : 0 < c := by unfold c; positivity
  let B := (c / M) ^ 4
  have hB : 0 < B := by unfold B; positivity
  let ξ := B / (B + C)
  have hξ : 0 < ξ := by unfold ξ; positivity
  have hξ' : ξ < 1 := (div_lt_one (by positivity : 0 < B + C)).mpr (lt_add_of_pos_right _ hc)
  have hξb : C * ξ < B := by
    unfold ξ
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
    nlinarith only [sq_pos_of_pos hB]
  refine ⟨ξ, c * ξ ^ s, hξ, hξ', by positivity, ?_, ?_⟩
  · rw [inv_pow, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hξ.ne'), mul_one]
    unfold c
    rw [inv_pow, inv_mul_le_iff₀ (by positivity), mul_one]
    nlinarith only [hu]
  have hp : ξ ^ s = ξ ^ (s - 1) * ξ := by rw [← pow_succ, Nat.sub_add_cancel hs]
  have he : c * ξ ^ s / (M * ξ) = c / M * ξ ^ (s - 1) := by
    rw [hp]
    field_simp
  rw [he, abs_of_pos (by positivity), mul_pow, ← pow_mul, Nat.mul_comm (s - 1) 4]
  calc
    _ ≤ C * ξ ^ (4 * (s - 1) + 1) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hξ.le hξ'.le hd) hc.le
    _ = C * ξ * ξ ^ (4 * (s - 1)) := by rw [pow_succ', mul_assoc]
    _ < B * ξ ^ (4 * (s - 1)) := mul_lt_mul_of_pos_right hξb (by positivity)

end LogRank.NilTest
