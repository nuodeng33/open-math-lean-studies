import NLA.Proofs.TR06.AlgebraicLocusFullMeasure
import NLA.Proofs.TR06.ModelChartDerivative

/-! Pull the actual smooth identifiable locus back to any one pivot chart.
The exceptional set is null in ordinary Euclidean parameter volume.
This also applies to the rank-two case. -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory NLA.Statements.TR06
open NLA.Proofs.TR06.AlgebraicLocus
open NLA.Proofs.TR06.Model
open NLA.TR06.Segre

namespace RankCompetition.TR05

variable {d r : ℕ} {n : Fin d → ℕ}

theorem good_output_set (hd : 0 < d) (hn : ∀ j, 0 < n j) (hr : 2 ≤ r)
    (hg : GenericComplexIdentifiable n r) (q : Fin r → Entry n) :
    ∃ U : Set (Tensor n ℝ), IsOpen U ∧
      (∀ᵐ z : Parameter ℝ q ∂volume, sum q z ∈ U) ∧
      ∀ A ∈ U, (∃ f : Fin r → Tensor n ℝ, Decomposition A f) → SmoothIdentifiable n r A := by
  obtain ⟨P,hP,ho,hunique,hregular⟩ :=
    generic_smooth_regular_good_polynomial hd hn hr (generic_iff.mp hg)
  refine ⟨_,ho,?_,?_⟩
  · rw [ae_iff]
    have h := real_polynomial_zero_null_euclidean _ (pivot_pullback_ne_zero_of_source_pullback q P hP)
    simpa only [mem_ofPred_eq,ne_eq,not_not,eval_real_pivot_pullback] using h
  · rintro A hA ⟨f,hf⟩
    exact smoothRegular_subset_intrinsic ⟨0,hd⟩
      (hregular ⟨hA,hunique A hA ⟨f,(decomposes_iff A f).mp hf⟩⟩)

end RankCompetition.TR05
