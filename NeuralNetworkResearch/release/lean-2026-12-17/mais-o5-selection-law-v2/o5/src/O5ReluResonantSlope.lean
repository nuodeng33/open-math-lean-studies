import Batteries.Tactic.OpenPrivate
import O5ReluResonantPhysical

/-! Uniform spectral estimate (6) on the actual original resonant branch.
The finite-gap estimate is used even on faces without a physical zero
eigenvalue; no eventual fixed face or assumed angular limit is used. -/
open Filter MeasureTheory Set InnerProductSpace
open scoped Topology NNReal
open MAIS.Decay MAIS.SelectionRadial MAIS.SelectionFaceOperator MAIS.SelectionEnergy
open MAIS.SelectionNormalizedFlow MAIS.SelectionFaceRayleigh MAIS.O5Exponential
open private MAIS.O5ExponentialAngular.parameterUnpack_norm from O5ReluPhysicalPackedFlow

namespace MAIS.O5ExponentialAngular
noncomputable section
variable {I G : Type} [Group G] [Fintype G] [Fintype I]

theorem direction_pack (p : Params I G) :
    parameterUnpack (direction p) = unit (parameterUnpack p) := by
  rw [direction,map_smul,unit,MAIS.O5ExponentialAngular.parameterUnpack_norm]
  rfl

/-- Uniform bound for the deviation of actual correlation from its resonant
level, stated with the physical direction speed squared. -/
theorem ae_resonant_physical_rayleigh_bound (rate T : ℝ) (p v : ℝ → Params I G)
    (hpos : ∀ t ≥ T, 0 < normSq (p t))
    (hp0 : Tendsto p atTop (𝓝 0))
    (hq : Tendsto (fun t => normalizedCorrelation (p t)) atTop (𝓝 rate))
    (hvel : ∀ᵐ t : ℝ, T < t → HasDerivAt p (v t) t)
    (hcl : ∀ᵐ t : ℝ, T < t → -euclideanCovector (v t) ∈ clarke rate (p t)) :
    ∃ R ≥ T, ∃ C > 0, ∀ᵐ t : ℝ, R < t →
      |normalizedCorrelation (p t)-rate| ≤ C *
        (normSq (physicalAngularVelocity (p t) (v t))+(normSq (p t))^2) := by
  classical
  let A := physicalAmbientGenerator (I := I) (G := G) rate
  let f t := physicalIndex (p t)
  let u := parameterUnpack ∘ p
  let e t := parameterUnpack (v t)-A (f t) (u t)
  have hS (i : _) : (A i).toLinearMap.IsSymmetric := physicalAmbientGenerator_symmetric rate i
  obtain ⟨r,hr,hgap⟩ := exists_uniform_rayleigh_gap (fun i => (A i).toLinearMap) hS 0
  obtain ⟨V,hV,K,hK,hDyn⟩ := ae_physical_path_packed rate T p v hvel hcl hp0
  have hNear := hq.eventually (Metric.ball_mem_nhds _ (half_pos hr))
  obtain ⟨L,hL⟩ := eventually_atTop.mp hNear
  let R := max V L
  let B := K * (centeredLip I G : ℝ)
  have hB : 0 ≤ B := mul_nonneg hK (by positivity)
  let C := (2+8*B^2)/(2*r)
  have hC : 0 < C := div_pos (by positivity) (by positivity)
  refine ⟨R,hV.trans (le_max_left _ _),C,hC,?_⟩
  filter_upwards [hDyn,hvel] with t hd hv ht
  have htV : V < t := (le_max_left _ _).trans_lt ht
  have htT := hV.trans_lt htV
  have hs := hpos t htT.le
  have hun : u t ≠ 0 := norm_ne_zero_iff.mp (by
    change ‖parameterUnpack (p t)‖ ≠ 0
    rw [MAIS.O5ExponentialAngular.parameterUnpack_norm]
    exact (radius_pos hs).ne')
  let x := unit (u t)
  let D := parameterUnpack (physicalAngularVelocity (p t) (v t))
  let s := normSq (p t)
  let q := normalizedCorrelation (p t)
  let Z := residual (A (f t)).toLinearMap x
  have hqExact : rayleigh (A (f t)).toLinearMap x = 2*(q-rate) :=
    physicalRay_eq_correlation rate (p t) hs
  have hClose : |q-rate| < r/2 := by
    have h := hL t ((le_max_right _ _).trans ht.le : L ≤ t)
    simpa only [Metric.mem_ball,Real.dist_eq] using h
  have hSmall : |rayleigh (A (f t)).toLinearMap x-0| ≤ r := by
    rw [hqExact,sub_zero,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith only [hClose]
  have hSpec := (hgap (f t) x (norm_unit hun) hSmall).1
  obtain ⟨hD,hE⟩ := hd htV
  have hET : ‖e t‖ ≤ B*s*‖u t‖ := by
    calc
      _ ≤ K*‖u t‖*‖SelectionNonzeroLimit.centeredLogits (p t)‖ := hE
      _ ≤ K*‖u t‖*((centeredLip I G : ℝ)*s) :=
        mul_le_mul_of_nonneg_left (physical_centered_quadratic_bound (p t))
          (mul_nonneg hK (norm_nonneg _))
      _ = _ := by dsimp [B]; ring
  have hPert := (relative_to_tangent_and_radial (A (f t)) hun hET).1
  have hDir := parameterUnpack.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_direction (hv htT) hs)
  have hEq : D = tangentVelocity (A (f t)) (u t) (e t) :=
    (hDir.congr_of_eventuallyEq (.of_forall fun y => (direction_pack (p y)).symm)).unique
      (normalize_linear_velocity (A (f t)) hD hun).1
  have hSplit : D = Z + removeRadial x (‖u t‖⁻¹ • e t) :=
    hEq.trans (tangentVelocity_split (A (f t)) (u t) (e t))
  have hZ : ‖Z‖ ≤ ‖D‖+2*B*s := by
    rw [show Z = D-removeRadial x (‖u t‖⁻¹ • e t) by rw [hSplit,add_sub_cancel_right]]
    exact (norm_sub_le _ _).trans (add_le_add_right hPert _)
  have hZsq := pow_le_pow_left₀ (norm_nonneg _) hZ 2
  have hDsq : ‖D‖^2 = normSq (physicalAngularVelocity (p t) (v t)) := packed_sq_norm _
  have hZbound : ‖Z‖^2 ≤ (2+8*B^2)*(‖D‖^2+s^2) := by
    calc
      _ ≤ (‖D‖+2*B*s)^2 := hZsq
      _ ≤ 2*‖D‖^2+8*B^2*s^2 := by nlinarith only [sq_nonneg (‖D‖-2*B*s)]
      _ ≤ _ := by
        nlinarith only [mul_nonneg (by positivity : (0:ℝ) ≤ 8*B^2) (sq_nonneg ‖D‖),sq_nonneg s]
  change |q-rate| ≤ C * (_ + s^2)
  rw [←hDsq]
  rw [hqExact,sub_zero,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at hSpec
  have hFinal := hSpec.trans (mul_le_mul_of_nonneg_left hZbound (by positivity : (0:ℝ) ≤ 1/r))
  have hEqC : (1/r)*((2+8*B^2)*(‖D‖^2+s^2)) = 2*(C*(‖D‖^2+s^2)) := by dsimp [C]; ring
  change 2*|q-rate| ≤ (1/r)*((2+8*B^2)*(‖D‖^2+s^2)) at hFinal
  rw [hEqC] at hFinal
  linarith only [hFinal]

#print axioms ae_resonant_physical_rayleigh_bound
end
end MAIS.O5ExponentialAngular
