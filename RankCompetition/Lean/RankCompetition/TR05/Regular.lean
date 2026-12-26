import RankCompetition.TR05.Criterion

/-! At a smooth identifiable output, one regular ordering makes every
ordering regular. The extra coordinate supplied by the detector then
makes immersion an automatic local consequence of the augmented test. -/

set_option autoImplicit false
noncomputable section

open StructureCompetition StructureCompetition.RealProjection
  StructureCompetition.SemiGeometry NLA.Statements.TR06
open Set MeasureTheory
open scoped ENNReal
namespace RankCompetition.TR05

variable {d r : ℕ} {n : Fin d → ℕ}
open NLA.TR06 (pairedL2Map)
open NLA.TR06.Area
open Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

theorem each_regular {y : Tensor n ℝ} (h : SmoothIdentifiable n r y)
    {f : Fin r → Tensor n ℝ} (hf : Decomposition y f) : RegularDecomposition f := by
  obtain ⟨_,hu,g,hg,hr⟩ := h
  obtain ⟨σ,hσ⟩ := hu g f hg hf
  intro v hv hz i
  have h : ∀ j, RankOneTangent (g j) (v (σ j)) :=
    fun j => by rw [hσ];exact hv _
  have ha : ∑ j, v (σ j) = 0 := (Equiv.sum_comp σ v).trans hz
  simpa using hr (fun j => v (σ j)) h ha (σ.symm i)

omit [FiniteDimensional ℝ E] in
theorem immersed {y : Tensor n ℝ} {A : E →L[ℝ] Tensor n ℝ} {B : E →L[ℝ] ℝ}
    {t : ℝ} (h : SmoothIdentifiable n r y) (ha : Function.Injective (pairedL2Map A B))
    (hd : Detects y r A B t) : Function.Injective A := by
  intro x z he
  have hz : A (x-z) = 0 := by rw [map_sub,he,sub_self]
  obtain ⟨f,v,hf,hv,hs,hb⟩ := hd (x-z)
  have hzero : v = 0 := funext (each_regular h hf v hv (hs.trans hz))
  have hv0 : variation v = 0 := by ext q; rw [hzero]; rfl
  rw [hv0,norm_zero,mul_zero,norm_le_zero_iff] at hb
  apply sub_eq_zero.mp
  apply ha
  rw [map_zero]
  change WithLp.toLp 2 (A (x-z),B (x-z)) = _
  rw [hz,hb]
  rfl

theorem injective_near {F : E → Tensor n ℝ} {b : E →L[ℝ] ℝ} {x : E}
    (hf : ContDiff ℝ 1 F) (hi : Function.Injective (pairedL2Map (fderiv ℝ F x) b)) :
    ∀ᶠ y in 𝓝 x, Function.Injective (pairedL2Map (fderiv ℝ F y) b) := by
  let A := fun z => pairedL2Map (fderiv ℝ F z) b
  have hd : (A x).toLinearMap.normDet ≠ 0 := fun h =>
    LinearMap.normDet_eq_zero_iff_ker_ne_bot.mp h (LinearMap.ker_eq_bot.mpr hi)
  have hc : Continuous (fun z => (A z).toLinearMap.normDet) :=
    continuous_normDet.comp (continuous_augmented (hf.continuous_fderiv one_ne_zero) b)
  filter_upwards [hc.continuousAt.eventually_ne hd] with y hy
  exact LinearMap.ker_eq_bot.mp (not_ne_iff.mp (mt LinearMap.normDet_eq_zero_iff_ker_ne_bot.mpr hy))

end RankCompetition.TR05
