import RankCompetition.TR05.Measurable
import RankCompetition.TR05.Graph
import NLA.TR06.WeightedArea

/-! Pointwise comparison on a collision chart.
The Jacobian on the right is the one of the sum in the tensor space.
The augmented Jacobian on the left keeps a single scalar coordinate. -/

set_option autoImplicit false
noncomputable section

open StructureCompetition StructureCompetition.RealProjection
  StructureCompetition.SemiGeometry NLA.Statements.TR06
open Set MeasureTheory
open scoped ENNReal
namespace RankCompetition.TR05

variable {d r : ℕ} {n : Fin d → ℕ}
open NLA.TR06 (pairedL2Map)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- The coefficient difference of two ordered summands is allowed to be
singular while their sum is regular. -/
def Detects (y : Tensor n ℝ) (r : ℕ) (A : E →L[ℝ] Tensor n ℝ) (B : E →L[ℝ] ℝ)
    (t : ℝ) : Prop :=
  ∀ z, ∃ f v : Fin r → Tensor n ℝ, Decomposition y f ∧
    (∀ i, RankOneTangent (f i) (v i)) ∧ ∑ i, v i = A z ∧
    ‖B z‖ ≤ 2*t^2*‖variation v‖

theorem detect_difference {v : Fin r → Tensor n ℝ} {b t : ℝ}
    (i j : Fin r) (p : Entry n) (h : b = t^2 * (v i p - v j p)) :
    ‖b‖ ≤ 2*t^2*‖variation v‖ := by
  have hu : ‖v i p‖ ≤ ‖variation v‖ := PiLp.norm_apply_le (variation v) (i,p)
  have hw : ‖v j p‖ ≤ ‖variation v‖ := PiLp.norm_apply_le (variation v) (j,p)
  rw [h,norm_mul,Real.norm_of_nonneg (sq_nonneg _)]
  calc
    _ ≤ t^2 * (2 * ‖variation v‖) :=
      mul_le_mul_of_nonneg_left (by linarith [norm_sub_le (v i p) (v j p)]) (sq_nonneg _)
    _ = _ := by ring

variable {y : Tensor n ℝ} {A : E →L[ℝ] Tensor n ℝ} {B : E →L[ℝ] ℝ} {t : ℝ}

omit [FiniteDimensional ℝ E] in
theorem Detects.bound (h : Detects y r A B t) (hi : Function.Injective A)
    (hfin : condition r y ≠ ⊤) (z : E) :
    ‖B z‖ ≤ (2*t^2*(condition r y).toReal) * ‖A z‖ := by
  by_cases h0 : z = 0
  · simp [h0]
  obtain ⟨f,v,hf,hv,hs,hb⟩ := h z
  have hne : A z ≠ 0 := fun h => h0 (hi (h.trans (map_zero A).symm))
  have hc := condition_lower hf hv (by rw [hs];exact hne)
  rw [hs,ENNReal.ofReal_le_iff_le_toReal hfin,div_le_iff₀ (norm_pos_iff.mpr hne)] at hc
  exact hb.trans (by rw [mul_assoc (2*t^2)]; exact mul_le_mul_of_nonneg_left hc (by positivity))

theorem jacobian_pos (hi : Function.Injective A) : 0 < A.toLinearMap.normDet := by
  refine lt_of_le_of_ne A.toLinearMap.normDet_nonneg (Ne.symm ?_)
  intro h
  exact (LinearMap.normDet_eq_zero_iff_ker_ne_bot.mp h) (LinearMap.ker_eq_bot.mpr hi)

/-- This inequality is uniform even when the smallest singular value of
the original sum derivative goes to zero arbitrarily fast. -/
theorem density (h : Detects y r A B t) (hi : Function.Injective A) (ht : 0 < t)
    (u : E) (hu : B u = 1) {M : ℝ} (hM : ‖A u‖ ≤ M) :
    ENNReal.ofReal ((pairedL2Map A B).toLinearMap.normDet *
      Real.exp (-(‖y‖^2)/2) / (2*(M+1)*t^2)) ≤
    ENNReal.ofReal A.toLinearMap.normDet * (condition r y * GaussianWeight y) := by
  have hj := jacobian_pos hi
  have hm : 0 ≤ M := (norm_nonneg _).trans hM
  have hw := Real.exp_pos (-(‖y‖^2)/2)
  unfold GaussianWeight
  by_cases hc : condition r y = ⊤
  · rw [hc, ENNReal.top_mul (ENNReal.ofReal_ne_zero_iff.mpr hw),
      ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.mpr hj)]
    exact le_top
  have hb := augmented_reverse A B hi u hu hM (by positivity) (h.bound hi hc)
  have he : ENNReal.ofReal (A.toLinearMap.normDet *
      ((condition r y).toReal * Real.exp (-(‖y‖^2)/2))) =
      ENNReal.ofReal A.toLinearMap.normDet * (condition r y * ENNReal.ofReal (Real.exp (-(‖y‖^2)/2))) := by
    rw [ENNReal.ofReal_mul hj.le, ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hc]
  rw [←he]
  apply ENNReal.ofReal_le_ofReal
  apply (div_le_iff₀ (by positivity)).mpr
  exact (mul_le_mul_of_nonneg_right hb hw.le).trans_eq (by ring)

end RankCompetition.TR05
