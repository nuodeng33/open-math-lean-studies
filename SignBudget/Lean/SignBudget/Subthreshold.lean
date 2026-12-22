module

public import SignBudget.Gap

@[expose] public section

/-!
# The subthreshold regime

The same programs work below the nominal input gap. A factor of attenuation
at the input is passed through every block without another loss.
-/

set_option autoImplicit false

open Set Polynomial
noncomputable section
namespace SignBudget

/-- Uniform positive gain. When `b = ⌈log₂ m⌉` the loss in the exponent
is at most a quadratic in that logarithm. -/
theorem subthreshold_bound (m b : ℕ) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hm : m ≤ 2^b) :
    min (((2:ℝ)^13)⁻¹) (δ*2^m / 2^(12*b + b^2/4 + 1)) ≤ 1-E m δ := by
  let K := 12*b + b^2/4
  change min _ (δ * 2^m / 2^(K+1)) ≤ _
  by_cases h : m ≤ K
  · have he := E_le (Amplifier.x_free.mono (Nat.zero_le m))
      (Amplifier.x_moves.fits hδ')
    refine le_trans (min_le_right _ _) ?_
    have hpow : (2:ℝ)^m ≤ (2:ℝ)^(K+1) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    apply le_trans _ (show δ ≤ 1-E m δ by linarith)
    exact (div_le_iff₀ (by positivity)).mpr (mul_le_mul_of_nonneg_left hpow hδ.le)
  let L := m-K+12
  let r := min 1 (δ*(2:ℝ)^L)
  have hr : 0 < r := by unfold r; positivity
  have hr' : r ≤ 1 := min_le_left _ _
  have hδr : r*((2:ℝ)^L)⁻¹ ≤ δ := by
    rw [← div_eq_mul_inv,div_le_iff₀ (by positivity)]
    exact min_le_right _ _
  have hL : L ≤ 12+2^b := by unfold L; omega
  obtain ⟨p,hp,hfit⟩ := Amplifier.scaled_gap L b hr hr' hδr hL
  have hm' : L-12 + 12*b + b^2/4 ≤ m := by unfold L K at *; omega
  have hr₁ : r*((2:ℝ)^13)⁻¹ ≤ 1 := by
    exact le_trans (mul_le_mul_of_nonneg_right hr' (by positivity)) (by norm_num)
  have he := E_le (hp.mono hm') (hfit.fits hr₁)
  have hs : (2:ℝ)^L * 2^(K+1) = 2^m * 2^13 := by
    rw [← pow_add, ← pow_add, show L+(K+1) = m+13 by unfold L; omega]
  have hscale : δ * (2:ℝ)^m / 2^(K+1) = δ * 2^L * ((2:ℝ)^13)⁻¹ := by
    rw [← div_eq_mul_inv, div_eq_div_iff (by positivity) (by positivity)]
    linear_combination -δ * hs
  rw [hscale]
  have heq : min (((2:ℝ)^13)⁻¹) (δ * 2^L * ((2:ℝ)^13)⁻¹) =
      r * ((2:ℝ)^13)⁻¹ := by
    unfold r
    rw [min_mul_of_nonneg _ _ (by positivity),one_mul]
  rw [heq]
  linarith

theorem subthreshold_clog (m : ℕ) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    let b := Nat.clog 2 m
    min (((2:ℝ)^13)⁻¹) (δ*2^m / 2^(12*b + b^2/4 + 1)) ≤ 1-E m δ :=
  subthreshold_bound m _ hδ hδ' (Nat.le_pow_clog (by decide) _)

end SignBudget
