import RankCompetition.TR05.Density
import RankCompetition.TR05.Strip
import NLA.TR06.NormDet

/-!
Collision criterion for Gaussian Hausdorff volume. The augmented derivative
is tested at one boundary point. The original derivative can lose rank
there, at any order.
-/

set_option autoImplicit false
noncomputable section

open StructureCompetition StructureCompetition.RealProjection
  StructureCompetition.SemiGeometry NLA.Statements.TR06
open Set MeasureTheory
open scoped ENNReal
namespace RankCompetition.TR05

variable {d r : ℕ} {n : Fin d → ℕ}
open Filter
open NLA.TR06 (pairedL2Map)
open NLA.TR06.Area
open scoped Topology MeasureTheory

variable {ι : Type*} [Fintype ι]

def axis (i : ι) : EuclideanSpace ℝ ι →L[ℝ] ℝ := PiLp.proj 2 _ i

theorem continuous_augmented {E F X : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {A : X → E →L[ℝ] F} (h : Continuous A) (b : E →L[ℝ] ℝ) :
    Continuous (fun x => pairedL2Map (A x) b) := by
  have hp : Continuous (fun x => (A x).prod b) :=
    (ContinuousLinearMap.prodL ℝ (𝕜:=ℝ) (E:=E) (F:=F) (G:=ℝ)).continuous.comp
      (h.prodMk continuous_const)
  exact continuous_const.clm_comp hp

/-- The integration uses the exact same Hausdorff dimension, locus and
weight as the statement. No probability law on the summands appears. -/
theorem collision_integral (n : Fin d → ℕ) (r : ℕ)
    (F : EuclideanSpace ℝ ι → Tensor n ℝ) (i : ι) (x : EuclideanSpace ℝ ι)
    (hd : Module.finrank ℝ (EuclideanSpace ℝ ι) = ManifoldDimension n r)
    (hf : ContDiff ℝ 1 F) (hx : x i = 0)
    (haug : Function.Injective (pairedL2Map (fderiv ℝ F x) (axis i)))
    {U S : Set (EuclideanSpace ℝ ι)} (hu : U ∈ 𝓝 x) (hs : MeasurableSet S)
    (hgood : ∀ᵐ y ∂volume, y ∈ U → 0 < y i → y ∈ S)
    (hsm : ∀ y ∈ S, SmoothIdentifiable n r (F y))
    (himm : ∀ y ∈ S, Function.Injective (fderiv ℝ F y))
    (hinj : InjOn F S)
    (hdet : ∀ y ∈ S, Detects (F y) r (fderiv ℝ F y) (axis i) (y i)) :
    ordinaryIntegral n r = ⊤ := by
  classical
  let A := fderiv ℝ F
  let v : EuclideanSpace ℝ ι := EuclideanSpace.single i 1
  have hv : axis i v = 1 := by change v i = 1; simp [v]
  let J (y) := (A y).toLinearMap.normDet
  let D (y) := (pairedL2Map (A y) (axis i)).toLinearMap.normDet
  let K (y) := D y * Real.exp (-(‖F y‖^2)/2) / (2*(‖A y v‖+1))
  have ha : Continuous A := hf.continuous_fderiv one_ne_zero
  have hc : Continuous J := continuous_normDet.comp ha
  have hcD : Continuous D := continuous_normDet.comp (continuous_augmented ha (axis i))
  have hcK : Continuous K := by
    have hav : Continuous (fun y => A y v) := ha.clm_apply continuous_const
    unfold K
    exact (hcD.mul (Real.continuous_exp.comp
      ((hf.continuous.norm.pow 2).neg.div_const _))).div
        (continuous_const.mul (hav.norm.add continuous_const)) (fun _ => by positivity)
  have hxD : 0 < D x := by
    unfold D
    refine lt_of_le_of_ne (LinearMap.normDet_nonneg _) (Ne.symm ?_)
    intro h
    exact (LinearMap.normDet_eq_zero_iff_ker_ne_bot.mp h) (LinearMap.ker_eq_bot.mpr haug)
  have hxK : 0 < K x := by unfold K; positivity
  let w := fun y : Tensor n ℝ => condition r y * GaussianWeight y
  let g := fun y => ENNReal.ofReal (J y) * w (F y)
  have hU : U ∩ {y | K x / 2 < K y} ∈ 𝓝 x :=
    inter_mem hu (hcK.continuousAt.preimage_mem_nhds (Ioi_mem_nhds (half_lt_self hxK)))
  have hdv : (∫⁻ y in S, g y) = ⊤ := by
    rw [←lintegral_indicator hs]
    apply strip_divergence x i hU hx _ (half_pos hxK)
    filter_upwards [hgood] with y hy
    rintro ⟨hyU,hk⟩ hyp
    have hys := hy hyU hyp
    rw [indicator_of_mem hys]
    have h := density (hdet y hys) (himm y hys) hyp v hv le_rfl
    rw [←div_div] at h
    exact (ENNReal.ofReal_le_ofReal
      (div_le_div_of_nonneg_right (le_of_lt hk) (sq_nonneg _))).trans h
  have harea := immersion_lintegral (f':=A) hs hf.continuous.measurable
    (fun y _ => ((hf.differentiable one_ne_zero) y).hasFDerivAt.hasFDerivWithinAt)
    himm hinj hc.measurable.ennreal_ofReal.aemeasurable w (weight_measurable n r)
  rw [hd] at harea
  have hsub : F '' S ⊆ {y | SmoothIdentifiable n r y} := by
    rintro _ ⟨z,hz,rfl⟩
    exact hsm z hz
  exact top_unique ((harea.trans hdv).ge.trans (lintegral_mono_set hsub))

end RankCompetition.TR05
