module

public import LogRank.PulseBase

/-! Round the required inverse accuracy to the next power of the global integer. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Pulse

open Finset Real Matrix Jet Moment
open scoped Classical
variable {K g d e r t u m : ℕ}

variable {a x : ℝ}

theorem round_power (hx : 1 ≤ x) (ht : x ≤ (K:ℝ)^3300) :
    ∃ u : ℕ, 0 < u ∧ u ≤ 3300 ∧ x ≤ (K:ℝ)^u ∧ (K:ℝ)^u ≤ K * x := by
  have hex : ∃ n : ℕ, x ≤ (K:ℝ)^(n+1) := ⟨3299,ht⟩
  have hmin := Nat.find_min' hex (show x ≤ (K:ℝ)^(3299+1) from ht)
  refine ⟨Nat.find hex + 1, by omega, by omega, Nat.find_spec hex,?_⟩
  rw [pow_succ']
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg K)
  cases he : Nat.find hex with
  | zero => simpa only [pow_zero] using hx
  | succ n => exact (lt_of_not_ge (Nat.find_min hex (show n < Nat.find hex by omega))).le

theorem cost_bound (hk : 16 ≤ (K:ℝ)) (hm : m ≤ K^3000) (ha : 0 < a)
    (hlo : 1 ≤ (K:ℝ)^1210*a) :
    2 * √(m:ℝ) / a ≤ (K:ℝ)^3300 := by
  have hms : √(m:ℝ) ≤ (K:ℝ)^1500 := by
    rw [sqrt_le_iff]
    refine ⟨by positivity,?_⟩
    rw [← pow_mul]
    have h := Nat.cast_le (α := ℝ) |>.mpr hm
    rw [Nat.cast_pow] at h
    exact h
  rw [div_le_iff₀ ha]
  have hk₁ : 1 ≤ (K:ℝ) := by linarith only [hk]
  calc
    _ ≤ (K:ℝ) * (K:ℝ)^1500 := mul_le_mul (by linarith only [hk]) hms (by positivity) (by positivity)
    _ = (K:ℝ)^1501 := (pow_succ' _ 1500).symm
    _ ≤ (K:ℝ)^2090 := pow_le_pow_right₀ hk₁ (by decide)
    _ ≤ (K:ℝ)^2090 * ((K:ℝ)^1210*a) := le_mul_of_one_le_right (by positivity) hlo
    _ = (K:ℝ)^3300 * a := by rw [← mul_assoc,← pow_add]

theorem choose_power (h : Budget d e g K) (hm : 0 < m) (hm' : m ≤ K^3000)
    (ha : 0 < a) (hlo : 1 ≤ (K:ℝ)^1210*a) (hhi : a ≤ 2) :
    ∃ u : ℕ, 0 < u ∧ u ≤ 3300 ∧ 2 * √(m:ℝ) / a ≤ (K:ℝ)^u ∧
      (K:ℝ)^u ≤ K * (2 * √(m:ℝ) / a) := by
  have hms : 1 ≤ √(m:ℝ) := by
    simpa using Real.sqrt_le_sqrt (show (1:ℝ) ≤ m by exact_mod_cast hm)
  refine round_power ?_ (cost_bound h.real hm' ha hlo)
  rw [le_div_iff₀ ha,one_mul]
  linarith only [hhi,hms]

end LogRank.Pulse
