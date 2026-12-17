module

public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

@[expose] public section

/-! Quantitative submersion coordinates, independent of the choice of Haar
normalization. Straighten f inside its domain; the chart has derivative 1. -/
namespace MAIS.O6
noncomputable section
open MeasureTheory Filter Topology Module Metric Set
open scoped NNReal ENNReal
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

variable {f : E → F} {w : E} {D : E →L[ℝ] F}

omit [FiniteDimensional ℝ E] in
theorem straighten (h : HasStrictFDerivAt f D w) (hs : Function.Surjective D) :
    ∃ (A : F →L[ℝ] E) (g : E → E), (∀ y, D (A y) = y) ∧
      HasStrictFDerivAt g (ContinuousLinearMap.id ℝ E) w ∧ g w = 0 ∧
      ∀ x, D (g x) = f x - f w := by
  obtain ⟨a,ha⟩ := D.toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr hs)
  let A := a.toContinuousLinearMap
  have hA (y : F) : D (A y) = y := DFunLike.congr_fun ha y
  let g := fun x => x - w + A (f x - f w - D (x - w))
  refine ⟨A,g,hA,?_,by simp [g],fun x => ?_⟩
  · have hi := (hasStrictFDerivAt_id (𝕜:=ℝ) w).sub_const w
    have hd := hi.add (A.hasStrictFDerivAt.comp w
      ((h.sub_const (f w)).sub (D.hasStrictFDerivAt.comp w hi)))
    have hfun : (fun x : E => x - w) +
        (fun x => A (f x) - A (f w) - (A (D x) - A (D w))) = g := by
      funext x
      rw [Pi.add_apply]
      simp only [g,map_sub]
    rw [← hfun]
    simpa [id] using hd
  · simp only [g,map_add,hA]
    abel

variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

theorem straight_volume {g : E → E}
    (h : HasStrictFDerivAt g (ContinuousLinearMap.id ℝ E) w) :
    ∃ U ∈ 𝓝 w, ∀ V ⊆ U, μ (g '' V) ≤ 2 * μ V ∧ μ V ≤ 2 * μ (g '' V) := by
  let I := ContinuousLinearMap.id ℝ E
  have hdet : I.det = 1 := by
    change LinearMap.det (LinearMap.id : E →ₗ[ℝ] E) = 1
    simp
  have h₁ := addHaar_image_le_mul_of_det_lt μ I (m:=2) (by rw [hdet];norm_num)
  have h₂ := mul_le_addHaar_image_of_lt_det μ I (m:=1/2) (by rw [hdet];norm_num)
  obtain ⟨δ,⟨hu,hl⟩,hδ⟩ := ((h₁.and h₂).and eventually_mem_nhdsWithin).exists
  obtain ⟨U,hU,hg⟩ := h.approximates_deriv_on_nhds (Or.inr (show 0 < δ from hδ))
  refine ⟨U,hU,fun V hV => ⟨?_,?_⟩⟩
  · simpa using hu V g (hg.mono_set hV)
  · have he := mul_le_mul_of_nonneg_left (hl V g (hg.mono_set hV)) (show (0:ℝ≥0∞)≤2 by simp)
    rw [← mul_assoc] at he
    norm_num at he
    rw [ENNReal.mul_inv_cancel (by norm_num) (by simp),one_mul] at he
    exact he

#print axioms straighten
#print axioms straight_volume
end
end MAIS.O6
