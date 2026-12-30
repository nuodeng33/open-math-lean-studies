module

public import LogRank.ArcControl

/-! Use input damping d times L with L only of order the square root of d. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Arc

open Finset Real
open scoped Classical
open Equiv Matrix Jet Compression
open scoped ComplexConjugate
variable {Z : Type} [Fintype Z] {d k h s n m j N : ℕ}
    {f v : Coef Z d} {t r δ η X A ρ : ℝ} {L u ξ : ℝ} {P : Op Z d}


/-- Each occupied position costs L in the measurement. Independent
corrections at different projections allow L² to be proportional to d. -/
theorem inverse {L : ℝ} (hl : 4 ≤ L) (hL : (2:ℝ)^256*(d:ℝ) ≤ L^2)
    (hd : 1 ≤ d) (hf : en f ≤ 1) (hv : en v ≤ 1)
    (hc : central v) (hz : f (empty Z d) = 0) (hk : DegreeLE f k) (hkd : k+k = d)
    (he : 0 < η) (hp : Moment.Contractive P)
    (hr : Cost (hankel v - P*hankel v) (η^2))
    (hp₀ : ∀ i, P (empty Z d) i = 0)
    (hdamp : en (dilate ((d:ℝ)*L) f) ≤ 1)
    (hw : ∀ s, 1 ≤ s → s ≤ d → ∀ H : Op Z d, Moment.Contractive H →
      L^(2*s) * en (read (P*H) (concat f f) s) ≤ η^2*(1+Angle.mass H))
    (hξ : 0 < ξ) (hη : (4^d*η)^255 ≤ ξ^128) :
    |f ⬝ᵥ v|^4 ≤ (2:ℝ)^(122*d)*ξ := by
  let r := (d:ℝ)*L
  have hd' : 0 < (d:ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hpos : 0 < L := by linarith only [hl]
  have hr₀ : 0 < r := by unfold r; positivity
  have hb : Large d r := by
    have hw := mul_le_mul_of_nonneg_left hL (sq_nonneg (d:ℝ))
    have hw' : (2:ℝ)^128*(d:ℝ)^3 ≤ (2:ℝ)^256*(d:ℝ)^3 :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by decide)) (by positivity)
    unfold Large r
    apply hw'.trans
    rw [mul_pow]
    exact le_trans (le_of_eq (by ring)) hw
  have hk' : (k:ℝ)*L ≤ r :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : k ≤ d)) hpos.le
  apply inverse_envelope hl hr₀ hb hk' hd hf hv hc hz hk hkd
    (by norm_num : (1:ℝ) < 252) le_rfl hξ
  intro N j hj
  have hu := output_price hd hkd (G_symm v N j) (G_sq v N j)
    (bandMix_support v N j) (bandMix_cost v N j) (by norm_num) hl
    (le_rfl : (1:ℝ) ≤ 1) hr₀.le (by unfold r;rw [one_mul]) hdamp hz hv (G_probe v hj)
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (amp_ge j))
    hp hp₀ hr hw (show 1 ≤ 252^j * ξ ∨ (4^d * amp j * η)^2 ≤ 252^j * ξ from by
      rw [mul_right_comm (4^d:ℝ),mul_comm _ (amp j)]
      exact Sobolev.interpolation (by positivity) hξ hη j)
  rw [one_pow,mul_one] at hu
  exact hu

end LogRank.Square.Fast.Arc
