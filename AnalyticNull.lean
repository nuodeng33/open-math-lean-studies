module

public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Analytic.Composition
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Topology.Compactness.Lindelof

@[expose] public section

/-! An elementary radial Fubini argument. Analyticity in one dimension suffices
along every line through a single nonzero witness. No stratification or choice
of a radial coordinate chart is required. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace MAIS.Smooth

theorem countable_zeros_line {f : ℝ → ℝ} (hf : AnalyticOnNhd ℝ f univ)
    (h0 : f 0 ≠ 0) : {t | f t = 0}.Countable := by
  let S := {t | f t = 0}
  let U := fun z : ℝ => (closure (S \ {z}))ᶜ
  have hz (z : ℝ) : z ∈ U z := fun hc =>
    h0 (hf.eqOn_zero_of_preconnected_of_mem_closure isPreconnected_univ
      (mem_univ z) hc (mem_univ 0))
  obtain ⟨T,hT,ht⟩ := (HereditarilyLindelofSpace.isLindelof S).elim_countable_subcover
    U (fun _ => isClosed_closure.isOpen_compl) (fun x _ => mem_iUnion.mpr ⟨x,hz x⟩)
  refine hT.mono ?_
  intro x hx
  obtain ⟨z,hz',hu⟩ := mem_iUnion₂.mp (ht hx)
  rcases eq_or_ne x z with rfl | h
  · exact hz'
  exact False.elim (hu (subset_closure ⟨hx,h⟩))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [Measure.IsAddHaarMeasure μ]

theorem radial_null {g : E → ℝ} {a : E}
    (hc : Continuous g)
    (hr : ∀ x : E, AnalyticOnNhd ℝ (fun t : ℝ => g (a + t • x)) univ)
    (ha : g a ≠ 0) : μ {x | g x = 0} = 0 := by
  letI := FiniteDimensional.proper ℝ E
  have hm : MeasurableSet {p : E × ℝ | g (a + p.2 • p.1) ≠ 0} :=
    (isClosed_eq (hc.comp (show Continuous (fun p : E × ℝ => a + p.2 • p.1) by
      fun_prop)) continuous_const).isOpen_compl.measurableSet
  have h : ∀ᵐ t : ℝ ∂volume, ∀ᵐ x : E ∂μ, g (a + t • x) ≠ 0 := by
    apply (Measure.ae_ae_comm (p := fun x t => g (a + t • x) ≠ 0) hm).mp
    exact Eventually.of_forall fun x =>
      (countable_zeros_line (hr x) (by simpa using ha)).ae_notMem volume
  obtain ⟨t,ht,hne⟩ := (h.and ((Set.countable_singleton (0 : ℝ)).ae_notMem volume)).exists
  have ht0 : t ≠ 0 := hne
  have hm' : μ {x | g (a + t • x) = 0} = 0 := measure_eq_zero_iff_ae_notMem.mpr ht
  have hd : Differentiable ℝ (fun x : E => a + t • x) := by fun_prop
  refine measure_mono_null ?_
    (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero μ hd.differentiableOn hm')
  intro y hy
  have he : a + t • (t⁻¹ • (y - a)) = y := by
    rw [smul_inv_smul₀ ht0,add_sub_cancel]
  exact ⟨t⁻¹ • (y-a),show g (a + t • (t⁻¹ • (y - a))) = 0 from he.symm ▸ hy,he⟩

theorem analytic_null {g : E → ℝ} {a : E}
    (hg : AnalyticOnNhd ℝ g univ) (ha : g a ≠ 0) :
    μ {x | g x = 0} = 0 := by
  refine radial_null μ (continuous_iff_continuousAt.mpr fun x =>
    (hg x (mem_univ x)).continuousAt) ?_ ha
  intro x t _
  exact (hg _ (mem_univ _)).comp (f := fun t : ℝ => a + t • x)
    (analyticAt_const.add (analyticAt_id.smul analyticAt_const))

#print axioms analytic_null
end MAIS.Smooth
