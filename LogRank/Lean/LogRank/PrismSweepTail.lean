module

public import LogRank.PrismSweepBase

/-! The regularity scale gives the fixed-direction tail required by the operator transfer. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.PrismSweep

open Finset Real Matrix Jet Moment
open scoped Classical
variable {K e q r d p t : ℕ}

variable {H I J L Z Y : Type} [Fintype H] [Fintype I] [Fintype J] [Fintype L] [Fintype Z]
    {Q : Matrix Z (H × L) ℝ} {S : Matrix L I ℝ} {U V T : Finset Y}
    {A : Y → Matrix H I ℝ} {R : Y → Matrix H J ℝ}

theorem level (h : Room K e q r d p t) {x : ℝ}
    (hx : x ≤ ((t:ℝ)^(4*d+30))⁻¹) :
    2 * ((K:ℝ)^210000 * x) + 2 * (1 + (K:ℝ)^200000) ≤
      (K:ℝ)^210000 * (4 / (K:ℝ)^4000) := by
  have hk : 2 ≤ (K:ℝ) := by exact_mod_cast h.large
  have hk₁ : 1 ≤ (K:ℝ) := by linarith only [hk]
  have hk₀ := zero_lt_one.trans_le hk₁
  have ht := h.scale.pos
  have hd : (K:ℝ)^4000 ≤ (t:ℝ)^(4*d+30) := by
    rw [← Nat.cast_pow,← Nat.cast_pow]
    exact Nat.cast_le.mpr h.probe
  have hp : x ≤ ((K:ℝ)^4000)⁻¹ := hx.trans
    ((inv_le_inv₀ (by positivity) (by positivity)).mpr hd)
  have h₁ : 1 ≤ (K:ℝ)^200000 := one_le_pow₀ hk₁
  have h₂ : 2 ≤ (K:ℝ)^6000 :=
    hk.trans (le_self_pow₀ hk₁ (by decide))
  have h₃ : 2 * (K:ℝ)^200000 ≤ (K:ℝ)^206000 :=
    (mul_le_mul_of_nonneg_right h₂ (by positivity)).trans_eq (pow_add (K:ℝ) 6000 200000).symm
  have h₄ : (K:ℝ)^210000 * ((K:ℝ)^4000)⁻¹ = (K:ℝ)^206000 := by
    rw [show 210000 = 206000+4000 by decide,pow_add,mul_assoc,mul_inv_cancel₀ (by positivity),mul_one]
  rw [div_eq_mul_inv,mul_left_comm _ (4:ℝ),h₄]
  linarith only [h₁,h₃,(mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ (K:ℝ)^210000)).trans_eq h₄]

theorem fixed_tail (h : Room K e q r d p t)
    (hR : Regular ((K:ℝ)^210000) (fun i => flat (R i)) U)
    (hQ : Contractive Q) {w : L → ℝ} (hw : w ⬝ᵥ w = 1)
    (hp : avg U (fun i => probe Q (R i) w) ≤ ((t:ℝ)^(4*d+30))⁻¹) :
    (∑ i ∈ U, if 4/(K:ℝ)^4000 < probe Q (R i) w then (1:ℝ) else 0)
      ≤ (U.card:ℝ) * exp (-(K:ℝ)^200000) := by
  have hk := h.pos
  have hk' : 0 < (K:ℝ)^210000 := by positivity
  have ht := (hR.probe_controlled hk' hQ hw).tail hR.1 _ (level h hp)
  simp only [mul_lt_mul_iff_right₀ hk'] at ht
  have hu := mul_le_mul_of_nonneg_left ht (card_real hR.1).le
  rw [avg_times hR.1] at hu
  exact hu

end LogRank.PrismSweep
