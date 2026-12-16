import ParityGaussianComparison
/-! # Physical negative first-image Gaussian coefficient, with exact determinant loss. -/
noncomputable section
namespace MAIS.CoinLine.ParityChart
open MeasureTheory Set Real Filter
open scoped Topology ENNReal
open MAIS.CoinLine.ParityGaussian

theorem negative_image_energy {d q r r₀ t E : ℝ} (hd : 0 < d) (hd' : d < 1)
    (hq : 0 < q) (hq' : q < 1) (hr : 0 ≤ r) (hr₀ : 0 ≤ r₀)
    (hampl : r ≤ (1+d)*q*r₀) (hE : (1-d)*D q*r₀^2 ≤ E-t) :
    t+bandNeg d q*D q*r^2 ≤ E := by
  have hb : 0 < (1+d)*q := mul_pos (by linarith only [hd]) hq
  have ha : 0 ≤ (1-d)*D q := mul_nonneg (by linarith only [hd'])
    ((by norm_num : 0 ≤ (3:ℝ)).trans (D_lower hq.le hq'))
  have hs := pow_le_pow_left₀ hr hampl 2
  rw [mul_pow] at hs
  have hdiv : r^2/((1+d)*q)^2 ≤ r₀^2 := (div_le_iff₀ (pow_pos hb 2)).mpr (by
    linarith only [hs])
  have hl := mul_le_mul_of_nonneg_left hdiv ha
  unfold bandNeg
  rw [←mul_pow]
  have hn : (1-d)/((1+d)*q)^2*D q*r^2 = (1-d)*D q*(r^2/((1+d)*q)^2) := by ring
  rw [hn]
  linarith only [hl,hE]

theorem negative_image_gaussian_weight {β d q r r₀ t E J : ℝ} (hβ : 0 < β)
    (hd : 0 < d) (hd' : d < 1) (hq : 0 < q) (hq' : q < 1)
    (hr : 0 ≤ r) (hr₀ : 0 ≤ r₀)
    (hampl : r ≤ (1+d)*q*r₀) (hE : (1-d)*D q*r₀^2 ≤ E-t)
    (hJ : (1-d)*q ≤ |J|) :
    ENNReal.ofReal (exp (-β*E)) ≤ ENNReal.ofReal |J| *
      ENNReal.ofReal (jacNeg d q*exp (-β*(t+bandNeg d q*D q*r^2))) := by
  have hQ : 0 < (1-d)*q := mul_pos (by linarith only [hd']) hq
  have he := negative_image_energy hd hd' hq hq' hr hr₀ hampl hE
  have hrj : 1 ≤ |J| * jacNeg d q := by
    unfold jacNeg
    rw [mul_one_div,le_div_iff₀ hQ,one_mul]
    exact hJ
  rw [←ENNReal.ofReal_mul (abs_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  rw [←mul_assoc]
  exact (exp_le_exp.mpr (mul_le_mul_of_nonpos_left he (neg_nonpos.mpr hβ.le))).trans
    (le_mul_of_one_le_left (exp_pos _).le hrj)

#print axioms negative_image_gaussian_weight


end MAIS.CoinLine.ParityChart
