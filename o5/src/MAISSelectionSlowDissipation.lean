module

public import MAISSelectionSlowTime
public import Mathlib.Analysis.Calculus.Deriv.Inv

@[expose] public section

/-! The exact slow-time quotient derivative and its coercive error estimate. -/

namespace MAIS.SelectionSlowDissipation

noncomputable section

/-- Derivative of `δ/s + A s` in physical time. Dividing the derivative by
`s` gives the slow-time formula for the corrected energy. -/
theorem hasDerivAt_correctedQuotient (δ s : ℝ → ℝ) (t j a D A : ℝ) (hs : 0 < s t)
    (hDerivS : HasDerivAt s (-(s t)^2 * a) t)
    (hDerivδ : HasDerivAt δ (-(s t * D)^2 + j * (-(s t)^2 * a)) t) :
    HasDerivAt (fun u => δ u / s u + A * s u)
      (s t * (-D^2 - a * (j - δ t / s t) - A * s t * a)) t := by
  convert (hDerivδ.div hDerivS hs.ne').add (hDerivS.const_mul A) using 1
  field_simp [hs.ne']; ring

/-- A small relative error in the quotient equation can be absorbed by a
uniform positive radial coefficient and a positive correction coefficient. -/
theorem slowDerivative_le (s Q j a D A a₀ a₁ K : ℝ)
    (hs : 0 ≤ s) (ha₀ : 0 ≤ a₀) (ha : a₀ ≤ a) (ha' : a ≤ a₁) (hK : 0 ≤ K)
    (hA : 0 ≤ A) (hSmall : a₁ * K * s ≤ 1 / 2) (hCorrection : a₁ * K + 1/2 ≤ A * a₀)
    (hErr : |j - Q| ≤ K * s * (1 + D^2)) :
    -D^2 - a * (j - Q) - A * s * a ≤ -(D^2 + s) / 2 := by
  have haNonneg : 0 ≤ a := ha₀.trans ha
  have hErr' : -(j - Q) ≤ K * s * (1 + D^2) := (neg_le_abs _).trans hErr
  have hAbs : -a * (j - Q) ≤ a₁ * (K * s * (1 + D^2)) := by
    rw [neg_mul, ← mul_neg]
    exact (mul_le_mul_of_nonneg_left hErr' haNonneg).trans
      (mul_le_mul_of_nonneg_right ha' (by positivity))
  have hRad := mul_le_mul_of_nonneg_left ha (mul_nonneg hA hs)
  have hCorr := mul_le_mul_of_nonneg_right hCorrection hs
  have hD := mul_le_mul_of_nonneg_right hSmall (sq_nonneg D)
  nlinarith

/-- Integrated-analysis input for the slow-time angular length lemma, stated
at an ordinary differentiability time of the physical curve. -/
theorem correctedQuotient_deriv_le (δ s : ℝ → ℝ) (t j a D A a₀ a₁ K : ℝ) (hs : 0 < s t)
    (ha₀ : 0 ≤ a₀) (ha : a₀ ≤ a) (ha' : a ≤ a₁) (hK : 0 ≤ K) (hA : 0 ≤ A)
    (hSmall : a₁ * K * s t ≤ 1 / 2) (hCorrection : a₁ * K + 1/2 ≤ A * a₀)
    (hErr : |j - δ t / s t| ≤ K * s t * (1 + D^2))
    (hDerivS : HasDerivAt s (-(s t)^2 * a) t)
    (hDerivδ : HasDerivAt δ (-(s t * D)^2 + j * (-(s t)^2 * a)) t) :
    deriv (fun u => δ u / s u + A * s u) t ≤ -(s t * (D^2 + s t)) / 2 := by
  rw [(hasDerivAt_correctedQuotient δ s t j a D A hs hDerivS hDerivδ).deriv]
  have hh := mul_le_mul_of_nonneg_left
    (slowDerivative_le (s t) (δ t / s t) j a D A a₀ a₁ K hs.le ha₀ ha ha' hK hA
      hSmall hCorrection hErr) hs.le
  linarith

#print axioms hasDerivAt_correctedQuotient
#print axioms slowDerivative_le
#print axioms correctedQuotient_deriv_le

end
end MAIS.SelectionSlowDissipation
