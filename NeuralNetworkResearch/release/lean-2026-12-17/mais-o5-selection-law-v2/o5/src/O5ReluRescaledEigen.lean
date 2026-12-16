import Batteries.Tactic.OpenPrivate
import O5ReluLateCommonEigen
import O5ExponentialHilbertScalar

/-! Rescale the physical residual and derive the common late-face
eigenvector identity. An a.e. error bound is converted to an actual
decaying error representative by clipping only outside its valid bound. -/
open Filter MeasureTheory Set Finset InnerProductSpace
open scoped Topology NNReal
open MAIS.Decay MAIS.SelectionRadial MAIS.SelectionFaceOperator MAIS.SelectionUniformFace
open MAIS.O5Exponential
open private MAIS.O5ExponentialAngular.parameterUnpack_apply from O5ReluPhysicalPackedFlow
namespace MAIS.O5ExponentialAngular
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem rescaled_velocity (A : E →L[ℝ] E) (nu : ℝ) {u : ℝ → E} {e : E} {t : ℝ}
    (h : HasDerivAt u (A (u t)+e) t) :
    let z := fun x => Real.exp (-nu*x) • u x
    HasDerivAt z (A (z t)-nu • z t+Real.exp (-nu*t) • e) t := by
  dsimp only
  let f := fun t : ℝ => Real.exp (-nu*t)
  have hF := (scalar_exp_deriv (-nu) t).smul h
  convert hF using 1
  change A (f t • u t)-nu • (f t • u t)+f t • e =
    f t • (A (u t)+e) + (-nu * f t) • u t
  simp only [map_smul,smul_smul,smul_add,neg_mul,neg_smul]
  abel

private theorem exp_lipschitz_on_interval (nu a b : ℝ) :
    ∃ K : ℝ≥0, LipschitzOnWith K (fun t => Real.exp (-nu*t)) (Icc a b) := by
  let D (t : ℝ) := -nu * Real.exp (-nu*t)
  obtain ⟨M,hM⟩ := (isCompact_Icc : IsCompact (Icc a b)).exists_bound_of_continuousOn
    (show Continuous D from by dsimp [D]; fun_prop).continuousOn
  let K : ℝ≥0 := ⟨max M 0,le_max_right _ _⟩
  refine ⟨K,(convex_Icc a b).lipschitzOnWith_of_nnnorm_deriv_le
    (fun t _ => (scalar_exp_deriv (-nu) t).differentiableAt) ?_⟩
  intro t ht
  rw [(scalar_exp_deriv (-nu) t).deriv]
  exact (hM t ht).trans (le_max_left _ _)

theorem rescaled_compact_lipschitz {u : ℝ → E} {a b : ℝ} (nu : ℝ) {L : ℝ≥0}
    (hu : LipschitzOnWith L u (Icc a b)) :
    ∃ K : ℝ≥0, LipschitzOnWith K (fun t => Real.exp (-nu*t) • u t) (Icc a b) := by
  let q (t : ℝ) := Real.exp (-nu*t)
  obtain ⟨J,hJ⟩ := exp_lipschitz_on_interval nu a b
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hu.continuousOn
  obtain ⟨N,hN⟩ := isCompact_Icc.exists_bound_of_continuousOn hJ.continuousOn
  let H := max 0 M
  let R := max 0 N
  have hH : 0 ≤ H := le_max_left _ _
  have hR : 0 ≤ R := le_max_left _ _
  let K : ℝ≥0 := ⟨R*L+J*H,by positivity⟩
  refine ⟨K,LipschitzOnWith.of_dist_le_mul ?_⟩
  intro x hx y hy
  change dist (q x • u x) (q y • u y) ≤ (R*L+J*H)*dist x y
  have hl := hu.dist_le_mul x hx y hy
  rw [dist_eq_norm] at hl
  have hj := hJ.dist_le_mul x hx y hy
  rw [dist_eq_norm] at hj
  have hBn : ‖q x‖ ≤ R := (hN x hx).trans (le_max_right _ _)
  have hBm : ‖u y‖ ≤ H := (hM y hy).trans (le_max_right _ _)
  rw [dist_eq_norm,show q x • u x-q y • u y =
      q x • (u x-u y)+(q x-q y) • u y by rw [smul_sub,sub_smul]; abel]
  exact (norm_add_le _ _).trans (by
    rw [norm_smul,norm_smul]
    calc
      _ ≤ R*(L*dist x y)+(J*dist x y)*H :=
        add_le_add (mul_le_mul hBn hl (norm_nonneg _) hR) (mul_le_mul hj hBm (norm_nonneg _) (by positivity))
      _ = _ := by ring)

section Physical

variable {I G : Type} [Group G] [Fintype G] [Fintype I]

theorem physical_scaled_common_late_eigen
    (rate nu T b C : ℝ) (s : GateStatus I G)
    (y : ℝ → Params I G) (err : ℝ → ParameterSpace I G) (w : ParameterSpace I G)
    (hb : 0 < b) (hC : 0 ≤ C)
    (hLip : ∀ a c, T ≤ a → a ≤ c → ∃ L : ℝ≥0,
      LipschitzOnWith L (parameterUnpack ∘ y) (Icc a c))
    (hMode : Tendsto (fun t => Real.exp (-nu*t) • parameterUnpack (y t)) atTop (𝓝 w))
    (hFlow : ∀ᵐ t : ℝ, T < t → HasDerivAt (parameterUnpack ∘ y)
      (physicalAmbientGenerator rate (residualMask s (y t),residualTied s (y t))
        (parameterUnpack (y t))+err t) t ∧
          ‖Real.exp (-nu*t) • err t‖ ≤ C*Real.exp (-b*t)) :
    ∃ S ≥ T,
      (∀ t ≥ S, w ∈ PhysicalClosedFace s (residualMask s (y t),residualTied s (y t))) ∧
      (∀ᵐ t : ℝ, S < t → physicalAmbientGenerator rate
        (residualMask s (y t),residualTied s (y t)) w = nu • w) := by
  let q := fun t => Real.exp (-nu*t)
  let z := fun t => q t • parameterUnpack (y t)
  let f := fun t => (residualMask s (y t),residualTied s (y t))
  let E := fun t => if ‖q t • err t‖ ≤ C*Real.exp (-b*t) then q t • err t else 0
  have hE (t : ℝ) : ‖E t‖ ≤ C*Real.exp (-b*t) := by
    dsimp only [E]
    split
    · assumption
    · rw [norm_zero]
      positivity
  have hEL : Tendsto E atTop (𝓝 0) := by
    apply squeeze_zero_norm' (.of_forall hE)
    have h := Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hb))
    simpa only [mul_zero, Function.comp_def, id_eq] using h.const_mul C
  have hClosed (t : ℝ) : z t ∈ PhysicalClosedFace s (f t) := by
    have hPack : z t = packParameters (q t • y t) := by
      rw [← MAIS.O5ExponentialAngular.parameterUnpack_apply,map_smul]
    obtain ⟨hA,hT⟩ := residualMasks_positive_scale s (y t) (q t) (Real.exp_pos _)
    rw [hPack]
    change _ ∈ PhysicalClosedFace s (residualMask s (y t),residualTied s (y t))
    rw [← hA,← hT]
    exact actual_mem_physicalClosedFace s (q t • y t)
  apply actual_late_face_common_eigen rate nu T s f z E w hMode hEL (fun t _ => hClosed t)
  · intro a c ha hac
    obtain ⟨L,hL⟩ := hLip a c ha hac
    exact rescaled_compact_lipschitz nu hL
  · filter_upwards [hFlow] with t ht hT
    have hh := ht hT
    have h := rescaled_velocity (physicalAmbientGenerator rate (f t)) nu hh.1
    have hRep : E t = q t • err t := if_pos hh.2
    rw [hRep]
    exact h

#print axioms physical_scaled_common_late_eigen
end Physical
end
end MAIS.O5ExponentialAngular
