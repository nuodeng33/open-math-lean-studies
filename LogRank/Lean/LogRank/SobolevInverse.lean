module

public import LogRank.SobolevDot
public import LogRank.SobolevPeak
public import LogRank.SobolevPrice
public import LogRank.SobolevInterpolation

/-! Recover the physical pairing with quadratic input damping. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Sobolev

open Finset Real
open scoped Classical
open Equiv Matrix Jet Compression
open scoped ComplexConjugate
variable {Z : Type} [Fintype Z] {d k h s N : ℕ}
    {f v : Coef Z d} {t η X b ξ ρ : ℝ} {G H P B : Op Z d}

open DoubleMark (allowance allowance_le)

private theorem height (hρ : 0 < ρ) (hρ' : ρ ≤ 252) (j : ℕ) :
    ρ^j ≤ ((16:ℝ)^j)^2 := by
  rw [← pow_mul,Nat.mul_comm,pow_mul]
  exact pow_le_pow_left₀ hρ.le (by linarith) _

private theorem control (hd : 1 ≤ d) (hk : k+k = d) (hρ : 0 < ρ) (hρ' : ρ ≤ 252)
    (he : 0 < ξ) (hx : Caps v f k N ρ X) (hX : X ≤ 90 * allowance d * ξ) :
    ∀ j ≤ N, en (filterAt v j *ᵥ down Z d *ᵥ f) ≤ 16^j * Real.sqrt (90 * (2:ℝ)^(103*d) * ξ) := by
  intro j hj
  apply (sq_le_sq₀ (en_nn _) (by positivity)).mp
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  have hh : 0 < (k.factorial:ℝ)^6 := by positivity
  apply le_of_mul_le_mul_left _ hh
  have hl := energy_ge hd (by omega : 1 ≤ k) hk (probeAt v j) f
  rw [read_first,probeAt,transpose_mul,(shrinks _ _).symmetric,down_symm,
    ← mulVec_mulVec] at hl
  apply (hl.trans (hx j hj)).trans
  have hu := hX.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (allowance_le hd hk) (by norm_num : (0:ℝ) ≤ 90)) he.le)
  apply ((mul_le_mul_of_nonneg_left hu (pow_pos hρ j).le).trans
    (mul_le_mul_of_nonneg_right (height hρ hρ' j) (by positivity))).trans_eq
  ring

private theorem price_final (hd : 2 ≤ d) :
    33800*(1+90*(2:ℝ)^(103*d)) ≤ 2^(114*d) := by
  have hh : 1 ≤ (2:ℝ)^(103*d) := one_le_pow₀ (by norm_num)
  apply le_trans _ (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
    (show 22+103*d ≤ 114*d by omega))
  rw [pow_add]
  linarith only [hh]

/-- Any geometric output bound with growth strictly above one and at
most 252 implies an estimate of the pairing at the initial scale. -/
theorem inverse_envelope (hd : 1 ≤ d) (hf : en f ≤ 1) (hv : en v ≤ 1)
    (hc : central v) (hz : f (empty Z d) = 0) (hk : DegreeLE f k) (hkd : k+k = d)
    (hρ : 1 < ρ) (hρ' : ρ ≤ 252) (he : 0 < ξ)
    (hw : ∀ j, sqMean d (output (pace d) (probeAt v j) f k) ≤ allowance d * (ρ^j * ξ)) :
    |f ⬝ᵥ v|^4 ≤ (2:ℝ)^(122*d)*ξ := by
  have hρ₀ := zero_lt_one.trans hρ
  obtain ⟨N,hN,hprice⟩ := window f k hρ he
  obtain ⟨X,hX,hcap,j,hj,hmax⟩ := caps_peak v f k N hρ₀
  have he' := peak_estimate hkd hk hc hρ₀ hρ' he hprice hw hcap hX j hj hmax
  have hN' : 1 ≤ 16^N * Real.sqrt ξ := by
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
  apply (mul_le_mul_of_nonneg_left hh (sq_nonneg (130*((4:ℝ)^d)^2))).trans
  have hh' := mul_le_mul_of_nonneg_left (price_final (d := d) (by omega))
    (show (0:ℝ) ≤ 2^(8*d) by positivity)
  rw [← pow_add,show 8*d+114*d = 122*d by omega] at hh'
  apply le_trans _ (mul_le_mul_of_nonneg_right hh' he.le)
  rw [pow_mul (2:ℝ) 8 d,show (2:ℝ)^8=4^4 by norm_num,
    ← pow_mul (4:ℝ) 4 d,Nat.mul_comm 4 d,pow_mul (4:ℝ) d 4]
  exact le_of_eq (by ring)

/-- A linear weight per occupied slot and a quadratic input damping suffice.
The 4^d factor is paid once in the scale of the measurement. -/
theorem inverse (hd : 1 ≤ d) (hf : en f ≤ 1) (hv : en v ≤ 1)
    (hc : central v) (hz : f (empty Z d) = 0) (hk : DegreeLE f k) (hkd : k+k = d)
    (he : 0 < η) (hp : Moment.Contractive P)
    (hr : Cost (hankel v - P*hankel v) (η^2))
    (hp₀ : ∀ i, P (empty Z d) i = 0)
    (hdamp : en (dilate ((d:ℝ)^2) f) ≤ 1)
    (hw : ∀ s, 1 ≤ s → s ≤ d → ∀ H : Op Z d, Moment.Contractive H →
      (d:ℝ)^(2*s) * en (read (P*H) (concat f f) s) ≤ η^2*(1+Angle.mass H))
    (hξ : 0 < ξ) (hη : (4^d*η)^255 ≤ ξ^128) :
    |f ⬝ᵥ v|^4 ≤ (2:ℝ)^(122*d)*ξ := by
  apply inverse_envelope hd hf hv hc hz hk hkd (by norm_num : (1:ℝ) < 252) le_rfl hξ
  intro j
  apply output_price hd hkd hdamp hz hv hp hp₀ hr hw j
  rw [mul_right_comm (4^d:ℝ),mul_comm _ (amp j)]
  exact interpolation (by positivity) hξ hη j

end LogRank.Square.Fast.Sobolev
