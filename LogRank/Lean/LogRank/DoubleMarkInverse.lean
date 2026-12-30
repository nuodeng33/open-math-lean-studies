module

public import LogRank.DoubleMarkPeak

/-! Inversion after an additional quadratic dilation. The cost grows
only exponentially in the short degree for these weighted measurements. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.DoubleMark

open Equiv Finset Matrix Jet Compression
open scoped Classical ComplexConjugate

variable {Z : Type} [Fintype Z] {d k h s N : ℕ}
    {f v : Coef Z d} {t η X b : ℝ} {G H P B : Op Z d}

private theorem control (hd : 1 ≤ d) (hk : k+k = d) (hdeg : DegreeLE f k)
    (he : 0 < η) (hx : Caps v f k N X) (hX : X ≤ 4 * allowance d * η) :
    controlled v f N (Real.sqrt (4 * (2:ℝ)^(103*d) * η)) := by
  intro s _ j hj
  by_cases hs : s ≤ k
  · apply (sq_le_sq₀ (en_nn _) (mul_nonneg (wt_pos j).le (Real.sqrt_nonneg _))).mp
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    have hh : 0 < (k.factorial:ℝ)^6 := by positivity
    apply le_of_mul_le_mul_left _ hh
    apply ((energy_ge hd hs hk _ _).trans (hx j hj)).trans
    have hu := hX.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (allowance_le hd hk) (by norm_num : (0:ℝ) ≤ 4)) he.le)
    apply (mul_le_mul_of_nonneg_left hu (amp_pos j).le).trans_eq
    rw [amp]
    ring
  rw [read_degree _ (stage_probe _ _).empty f
    (fun _ h => hdeg _ ((lt_of_not_ge hs).trans_le h)),en,zero_dotProduct]
  exact mul_nonneg (wt_pos _).le (Real.sqrt_nonneg _)

private theorem price_final (hd : 1 ≤ d) :
    2312*(1+4*(2:ℝ)^(103*d)) ≤ 2^(120*d) := by
  have hh : 1 ≤ (2:ℝ)^(103*d) := one_le_pow₀ (by norm_num)
  apply le_trans _ (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
    (show 17+103*d ≤ 120*d by omega))
  rw [pow_add]
  linarith only [hh]

/-- The projection has a zero empty row. The test matrix H is any
contraction, and its columns need not satisfy that condition. -/
theorem inverse (hd : 1 ≤ d) (hf : en f ≤ 1) (hv : en v ≤ 1)
    (hc : central v) (hz : f (empty Z d) = 0) (hk : DegreeLE f k) (hkd : k+k = d)
    (he : 0 < η) (hp : Moment.Contractive P)
    (hr : Cost (hankel v - P*hankel v) (η^2))
    (hp₀ : ∀ i, P (empty Z d) i = 0)
    (hdamp : en (dilate ((d:ℝ)^3) f) ≤ 1)
    (hw : ∀ s, 1 ≤ s → s ≤ d → ∀ H : Op Z d, Moment.Contractive H →
      ((d:ℝ)^2)^(2*s) * en (read (P*H) (concat f f) s) ≤ η^2*(1+Angle.mass H)) :
    |f ⬝ᵥ v|^4 ≤ (2:ℝ)^(120*d)*η := by
  obtain ⟨N,hN,hprice⟩ := window f k he
  obtain ⟨X,hX,hcap,j,hj,hmax⟩ := caps_peak v f k N
  have hw' := output_price hd hkd hdamp hz hv he hp hp₀ hr hw
  have he' := peak_estimate hkd hk hc he hprice hw' hcap hX j hj hmax
  have hN' : 1 ≤ wt N * Real.sqrt η := by
    apply (sq_le_sq₀ zero_le_one (mul_nonneg (wt_pos _).le (Real.sqrt_nonneg _))).mp
    rw [one_pow,mul_pow,Real.sq_sqrt he.le]
    exact hN
  let Y := Real.sqrt (4 * (2:ℝ)^(103*d) * η)
  have hb := dot_bound (control hd hkd hk he hcap he') hd hf hv hz
    (Real.sqrt_nonneg _) (Real.sqrt_pos.mpr he) hN'
  have hs := pow_le_pow_left₀ (sq_nonneg _) hb 2
  have hY : Y^2 = 4 * (2:ℝ)^(103*d) * η := Real.sq_sqrt (by positivity)
  have hh := scalar_square (Real.sqrt η) Y
  rw [Real.sq_sqrt he.le,hY] at hh
  rw [show (4:ℕ) = 2*2 by decide,pow_mul,sq_abs]
  apply hs.trans
  rw [mul_pow]
  apply (mul_le_mul_of_nonneg_left hh (sq_nonneg (34:ℝ))).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (price_final hd) he.le)
  exact le_of_eq (by ring)

end LogRank.Square.Fast.DoubleMark
