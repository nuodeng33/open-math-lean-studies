module

public import StructureCompetition.MomentComparison.Noise
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Second moments of arbitrary square-integrable random outputs, via the Bochner integral. -/
@[expose] public section
namespace StructureCompetition.MomentComparison
open Filter Topology Metric MeasureTheory
open scoped RealInnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E]
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {U : Ω → E}

def expectation2 (μ : Measure Ω) (U : Ω → E) : Sym E := ∫ x, atom (U x) ∂μ

lemma moment_integrable (ha : AEStronglyMeasurable U μ)
    (h2 : Integrable (fun x => ‖U x‖^2) μ) : Integrable (fun x => atom (U x)) μ := by
  refine h2.mono' (atom_continuous.comp_aestronglyMeasurable ha) (Eventually.of_forall fun x => ?_)
  exact (norm_le_nuclear _).trans_eq (nuclear_atom _)

lemma integrate_linear {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {Y : Ω → V} (g : V →ₗ[ℝ] ℝ) (hi : Integrable Y μ) :
    g (∫ x, Y x ∂μ) = ∫ x, g (Y x) ∂μ :=
  (g.toContinuousLinearMap.integral_comp_comm hi).symm

lemma eval_integrable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {Y : Ω → V} (g : V →ₗ[ℝ] ℝ) (hi : Integrable Y μ) :
    Integrable (fun x => g (Y x)) μ := g.toContinuousLinearMap.integrable_comp hi

theorem moment_trace (ha : AEStronglyMeasurable U μ)
    (h2 : Integrable (fun x => ‖U x‖^2) μ) :
    tr (expectation2 μ U) = ∫ x, ‖U x‖^2 ∂μ := by
  refine (integrate_linear tr (moment_integrable ha h2)).trans ?_
  simp only [tr_atom]

theorem moment_mem {K : Cone E} (ha : AEStronglyMeasurable U μ)
    (h2 : Integrable (fun x => ‖U x‖^2) μ) (hk : ∀ᵐ x ∂μ, U x ∈ K.carrier) :
    expectation2 μ U ∈ K.moments := by
  apply in_moments_iff.mpr
  intro Q hq
  refine le_trans ?_ (integrate_linear (observe (Q : Op E)) (moment_integrable ha h2)).symm.le
  refine integral_nonneg_of_ae ?_
  filter_upwards [hk] with x hx
  exact K.positive_iff.mp hq _ (K.atom_mem hx)

variable [IsProbabilityMeasure μ]

lemma first_integrable {V : Type*} [NormedAddCommGroup V] {U : Ω → V} (ha : AEStronglyMeasurable U μ)
    (h2 : Integrable (fun x => ‖U x‖^2) μ) : Integrable U μ := by
  refine (h2.add (integrable_const (1:ℝ))).mono' ha (Eventually.of_forall fun x => ?_)
  change ‖U x‖ ≤ ‖U x‖^2 + 1
  nlinarith [sq_nonneg (‖U x‖-1)]

lemma square_integral {z : Ω → ℝ} (hi : Integrable z μ) (hs : Integrable (fun x => (z x)^2) μ) :
    (∫ x, z x ∂μ)^2 ≤ ∫ x, (z x)^2 ∂μ := by
  let a := ∫ x, z x ∂μ
  have ht := integral_mono (hi.const_mul (2*a)) (hs.add (integrable_const (a^2))) (by
    intro x
    change 2*a*z x ≤ z x ^ 2 + a^2
    nlinarith [sq_nonneg (a-z x)])
  simp only [Pi.add_apply] at ht
  rw [integral_const_mul,integral_add hs (integrable_const _),integral_const] at ht
  simp only [probReal_univ,one_smul] at ht
  unfold a at ht
  linarith

theorem moment_dominates (ha : AEStronglyMeasurable U μ)
    (h2 : Integrable (fun x => ‖U x‖^2) μ) :
    PSD (expectation2 μ U - atom (∫ x, U x ∂μ)) := by
  intro v
  let f : E →L[ℝ] ℝ := innerSL ℝ v
  let g : Sym E →ₗ[ℝ] ℝ := observe (outer v)
  have eg (x : Ω) : g (atom (U x)) = f (U x) ^ 2 :=
    (observe_atom _ _).trans (quad_outer _ _)
  have hi := first_integrable ha h2
  have hq : Integrable (fun x => f (U x)^2) μ := by
    simp_rw [← eg]
    exact eval_integrable g (moment_integrable ha h2)
  rw [quad_sub,atom_val,quad_outer,sub_nonneg,← Cone.observation,real_inner_comm v]
  refine le_trans ?_ (integrate_linear g (moment_integrable ha h2)).symm.le
  change f (∫ x, U x ∂μ)^2 ≤ ∫ x, g (atom (U x)) ∂μ
  simp_rw [eg]
  rw [← f.integral_comp_comm hi]
  exact square_integral (f.integrable_comp hi) hq

end

end StructureCompetition.MomentComparison
