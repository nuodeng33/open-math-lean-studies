module

public import AnalyticNull
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
public import Mathlib.MeasureTheory.Measure.AbsolutelyContinuous
public import Mathlib.Tactic.Choose

@[expose] public section

/-! Null-set transport for a countable selection of analytic maps. Each
analytically extended branch only needs **one** regular point, which may lie
outside the subset where the dynamics actually selects this branch. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace MAIS.Smooth
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {F : E → E}

theorem jacobian_analytic (hf : AnalyticOnNhd ℝ F univ) :
    AnalyticOnNhd ℝ (fun x => (fderiv ℝ F x).det) univ := by
  letI := FiniteDimensional.complete ℝ E
  let b := Module.finBasis ℝ E
  intro x _
  change AnalyticAt ℝ (fun x => LinearMap.det (fderiv ℝ F x).toLinearMap) x
  simp_rw [← LinearMap.det_toMatrix b, Matrix.det_apply', LinearMap.toMatrix_apply]
  apply Finset.analyticAt_fun_sum
  intro σ _
  apply AnalyticAt.mul analyticAt_const
  apply Finset.analyticAt_fun_prod
  intro i _
  let L := (b.coord (σ i)).toContinuousLinearMap.comp
    (ContinuousLinearMap.apply ℝ E (b i))
  exact (L.analyticAt _).comp (hf x (mem_univ x)).fderiv

variable [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [Measure.IsAddHaarMeasure μ]

theorem regular_preimage_null
    (hf : ∀ x : E, (fderiv ℝ F x).det ≠ 0 → HasStrictFDerivAt F (fderiv ℝ F x) x)
    (hc : μ {x | (fderiv ℝ F x).det = 0} = 0)
    {N : Set E} (hn : μ N = 0) : μ (F ⁻¹' N) = 0 := by
  letI := FiniteDimensional.proper ℝ E
  let S := {x | (fderiv ℝ F x).det ≠ 0}
  let A (x : S) := (fderiv ℝ F x).toContinuousLinearEquivOfDetNeZero x.property
  have ha (x : S) : HasStrictFDerivAt F (A x : E →L[ℝ] E) x := by
    simpa only [A,ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero] using
      hf x x.property
  let P := fun x : S => (ha x).toOpenPartialHomeomorph F
  have hmem (x : S) : (x : E) ∈ (P x).source := (ha x).mem_toOpenPartialHomeomorph_source
  obtain ⟨T,hT,ht⟩ := (HereditarilyLindelofSpace.isLindelof S).elim_countable_subcover
    (fun x : S => (P x).source) (fun x => (P x).open_source)
    (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,hmem ⟨x,hx⟩⟩)
  let V (z : S) := (P z).source ∩ S ∩ (F ⁻¹' N)
  have hv (z : S) : μ (V z) = 0 := by
    have hi : μ (F '' V z) = 0 := measure_mono_null
      (by rintro y ⟨x,hx,rfl⟩; exact hx.2) hn
    have hd : DifferentiableOn ℝ (P z).symm (F '' V z) := by
      rintro _ ⟨x,hx,rfl⟩
      have hxf : (P z).symm (F x) = x := (P z).left_inv hx.1.1
      have h' : HasStrictFDerivAt (P z) (A ⟨x,hx.1.2⟩ : E →L[ℝ] E) ((P z).symm (F x)) :=
        hxf.symm ▸ ha ⟨x,hx.1.2⟩
      exact ((P z).hasStrictFDerivAt_symm ((P z).map_source hx.1.1) h').hasFDerivAt
        |>.differentiableAt |>.differentiableWithinAt
    refine measure_mono_null ?_
      (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero μ hd hi)
    intro x hx
    exact ⟨F x,mem_image_of_mem F hx,(P z).left_inv hx.1.1⟩
  refine measure_mono_null ?_ (measure_union_null hc
    ((measure_biUnion_null_iff hT).mpr (fun z _ => hv z)))
  intro x hx
  by_cases h : (fderiv ℝ F x).det = 0
  · exact Or.inl h
  obtain ⟨z,hz,hx'⟩ := mem_iUnion₂.mp (ht h)
  exact Or.inr (mem_iUnion₂.mpr ⟨z,hz,⟨⟨hx',h⟩,hx⟩⟩)

theorem analytic_preimage_null (hf : AnalyticOnNhd ℝ F univ)
    (hreg : ∃ z, (fderiv ℝ F z).det ≠ 0)
    {N : Set E} (hn : μ N = 0) : μ (F ⁻¹' N) = 0 := by
  obtain ⟨z,hz⟩ := hreg
  exact regular_preimage_null μ (fun x _ => (hf x (mem_univ x)).hasStrictFDerivAt)
    (analytic_null μ (jacobian_analytic hf) hz) hn

theorem masked_ac {ι : Type*} [Countable ι] (G : ι → E → E)
    (hg : ∀ i, AnalyticOnNhd ℝ (G i) univ)
    (hreg : ∀ i, ∃ z, (fderiv ℝ (G i) z).det ≠ 0)
    (hp : ∀ x, ∃ i, F x = G i x)
    (hm : Measurable F) {ν : Measure E} (hν : ν ≪ μ) :
    ν.map F ≪ μ := by
  apply Measure.AbsolutelyContinuous.mk
  intro N hN hn
  rw [Measure.map_apply hm hN]
  apply hν
  refine measure_mono_null ?_ (measure_iUnion_null_iff.mpr
    (fun i => analytic_preimage_null μ (hg i) (hreg i) hn))
  intro x hx
  obtain ⟨i,hi⟩ := hp x
  exact mem_iUnion.mpr ⟨i,show G i x ∈ N from hi ▸ (show F x ∈ N from hx)⟩

theorem masked_iterates_ac {ι : Type*} [Countable ι] (G : ι → E → E)
    (hg : ∀ i, AnalyticOnNhd ℝ (G i) univ)
    (hreg : ∀ i, ∃ z, (fderiv ℝ (G i) z).det ≠ 0)
    (hp : ∀ x, ∃ i, F x = G i x)
    (hm : Measurable F) {ν : Measure E} (hν : ν ≪ μ) (n : ℕ) :
    ν.map (F^[n]) ≪ μ := by
  induction n with
  | zero => simpa using hν
  | succ n ih =>
    rw [Function.iterate_succ', ← Measure.map_map hm (hm.iterate n)]
    exact masked_ac μ G hg hreg hp hm ih

#print axioms masked_iterates_ac
#print axioms jacobian_analytic
#print axioms regular_preimage_null
#print axioms masked_ac
end MAIS.Smooth
