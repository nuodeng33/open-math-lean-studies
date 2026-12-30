module

public import LogRank.DoubleMarkStrongPairing

/-! Power improvement for the weighted inverse from a sharper
geometric summation window. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.DoubleMark.Strong

open Equiv Finset Matrix Jet Compression
open scoped Classical ComplexConjugate

variable {Z : Type} [Fintype Z] {d k h s N : ℕ}
    {f v : Coef Z d} {t η X b ξ ρ : ℝ} {G H P B : Op Z d}

private theorem height (hρ : 0 < ρ) (hρ' : ρ ≤ 128) (j : ℕ) :
    ρ^j ≤ ((12:ℝ)^j)^2 := by
  rw [← pow_mul,Nat.mul_comm,pow_mul]
  exact pow_le_pow_left₀ hρ.le (by linarith) _

private theorem control (hd : 1 ≤ d) (hk : k+k = d) (hρ : 0 < ρ) (hρ' : ρ ≤ 128)
    (he : 0 < ξ) (hx : Caps v f k N ρ X) (hX : X ≤ 90 * allowance d * ξ) :
    ∀ j ≤ N, en (stage v j *ᵥ f) ≤ 12^j * Real.sqrt (90 * (2:ℝ)^(103*d) * ξ) := by
  intro j hj
  apply (sq_le_sq₀ (en_nn _) (by positivity)).mp
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  have hh : 0 < (k.factorial:ℝ)^6 := by positivity
  apply le_of_mul_le_mul_left _ hh
  have hl := energy_ge hd (by omega : 1 ≤ k) hk (stage v j) f
  rw [read_first,(stage_shrink _ _).symmetric] at hl
  apply (hl.trans (hx j hj)).trans
  have hu := hX.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (allowance_le hd hk) (by norm_num : (0:ℝ) ≤ 90)) he.le)
  apply ((mul_le_mul_of_nonneg_left hu (pow_pos hρ j).le).trans
    (mul_le_mul_of_nonneg_right (height hρ hρ' j) (by positivity))).trans_eq
  ring

private theorem price_final (hd : 2 ≤ d) :
    19208*(1+90*(2:ℝ)^(103*d)) ≤ 2^(120*d) := by
  have hh : 1 ≤ (2:ℝ)^(103*d) := one_le_pow₀ (by norm_num)
  apply le_trans _ (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
    (show 21+103*d ≤ 120*d by omega))
  rw [pow_add]
  linarith only [hh]

/-- Any geometric output bound with growth strictly above one and at
most 128 implies an estimate of the pairing at the initial scale. -/
theorem inverse_envelope (hd : 1 ≤ d) (hf : en f ≤ 1) (hv : en v ≤ 1)
    (hc : central v) (hz : f (empty Z d) = 0) (hk : DegreeLE f k) (hkd : k+k = d)
    (hρ : 1 < ρ) (hρ' : ρ ≤ 128) (he : 0 < ξ)
    (hw : ∀ j, sqMean d (output (rate d) (stage v j) f k) ≤ allowance d * (ρ^j * ξ)) :
    |f ⬝ᵥ v|^4 ≤ (2:ℝ)^(120*d)*ξ := by
  have hρ₀ := zero_lt_one.trans hρ
  obtain ⟨N,hN,hprice⟩ := window f k hρ he
  obtain ⟨X,hX,hcap,j,hj,hmax⟩ := caps_peak v f k N hρ₀
  have he' := peak_estimate hkd hk hc hρ₀ hρ' he hprice hw hcap hX j hj hmax
  have hN' : 1 ≤ 12^N * Real.sqrt ξ := by
    apply (sq_le_sq₀ zero_le_one (by positivity)).mp
    rw [one_pow,mul_pow,Real.sq_sqrt he.le]
    exact hN.trans (mul_le_mul_of_nonneg_right (height hρ₀ hρ' _) he.le)
  let Y := Real.sqrt (90 * (2:ℝ)^(103*d) * ξ)
  have hb := dot_bound (control hd hkd hρ₀ hρ' he hcap he') hf hv hz
    (Real.sqrt_nonneg _) (Real.sqrt_pos.mpr he) hN'
  have hs := pow_le_pow_left₀ (sq_nonneg _) hb 2
  have hY : Y^2 = 90 * (2:ℝ)^(103*d) * ξ := Real.sq_sqrt (by positivity)
  have hh := scalar_square (Real.sqrt ξ) Y
  rw [Real.sq_sqrt he.le,hY] at hh
  rw [show (4:ℕ) = 2*2 by decide,pow_mul,sq_abs]
  apply hs.trans
  rw [mul_pow]
  apply (mul_le_mul_of_nonneg_left hh (sq_nonneg (98:ℝ))).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (price_final (d := d) (by omega)) he.le)
  exact le_of_eq (by ring)

/-- For the same projection and measurements as in DoubleMark.inverse,
a seventh-to-fourth power comparison suffices. -/
theorem inverse (hd : 1 ≤ d) (hf : en f ≤ 1) (hv : en v ≤ 1)
    (hc : central v) (hz : f (empty Z d) = 0) (hk : DegreeLE f k) (hkd : k+k = d)
    (he : 0 < η) (hp : Moment.Contractive P)
    (hr : Cost (hankel v - P*hankel v) (η^2))
    (hp₀ : ∀ i, P (empty Z d) i = 0)
    (hdamp : en (dilate ((d:ℝ)^3) f) ≤ 1)
    (hw : ∀ s, 1 ≤ s → s ≤ d → ∀ H : Op Z d, Moment.Contractive H →
      ((d:ℝ)^2)^(2*s) * en (read (P*H) (concat f f) s) ≤ η^2*(1+Angle.mass H))
    (hξ : 0 < ξ) (hη : η^7 ≤ ξ^4) :
    |f ⬝ᵥ v|^4 ≤ (2:ℝ)^(120*d)*ξ := by
  apply inverse_envelope hd hf hv hc hz hk hkd (by norm_num : (1:ℝ) < 128) le_rfl hξ
  intro j
  exact output_price hd hkd hdamp hz hv hp hp₀ hr hw j (interpolation he hξ hη j)

end LogRank.Square.Fast.DoubleMark.Strong
