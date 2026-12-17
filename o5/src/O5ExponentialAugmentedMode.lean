module

public import O5ExponentialHilbertScalar

@[expose] public section

/-! Exact attachment of the one auxiliary scalar to a finite piecewise
self-adjoint relative-error flow. This proves a nonzero leading pair from
the original equation without putting a scalar into the physical state. -/
open Filter MeasureTheory Set InnerProductSpace
open scoped Topology NNReal
namespace MAIS.O5ExponentialAngular
noncomputable section
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype F]
  [FiniteDimensional ℝ E] [CompleteSpace E]

set_option maxHeartbeats 900000 in
theorem augmented_finite_face_mode (A : F → E →L[ℝ] E)
    (hA : ∀ i, (A i).toLinearMap.IsSymmetric) (face : ℝ → F)
    (y e : ℝ → E) (Phi : ℝ → ℝ) (T b C mu : ℝ)
    (hb : 0 < b) (hC : 0 ≤ C) (hmu : mu < 0)
    (hy : ContinuousOn y (Ici T))
    (hLip : ∀ a c, T ≤ a → a ≤ c → ∃ L : ℝ≥0, LipschitzOnWith L y (Icc a c))
    (hPhi : ContinuousOn Phi (Ici T))
    (hval : ∀ t ≥ T, Phi t = ray (A (face t)) (y t)/2)
    (hflow : ∀ᵐ t : ℝ, T < t →
      HasDerivAt y (A (face t) (y t)+e t) t ∧
        ‖e t‖ ≤ C*Real.exp (-b*t)*(‖y t‖+Real.exp (mu*t))) :
    ∃ ν : ℝ, ∃ w : E × ℝ, w ≠ 0 ∧
      Tendsto (fun t => Real.exp (-ν*t) • (y t,Real.exp (mu*t))) atTop (𝓝 w) := by
  letI : FiniteDimensional ℝ (Aug E) :=
    (augEquiv : Aug E ≃L[ℝ] E × ℝ).symm.toLinearEquiv.finiteDimensional
  let h := fun t : ℝ => Real.exp (mu*t)
  let U := fun t => augEncode (y t,h t)
  let err := fun t => augEncode (e t,0)
  let Aaux := fun i => augOperator (A i) mu
  let Ψ := fun t => (‖U t‖⁻¹)^2*(Phi t + mu*(h t)^2/2)
  have hNZ (t : ℝ) : U t ≠ 0 := aug_nonzero_of_scalar (Real.exp_pos _).ne'
  have hh : Continuous h := by dsimp [h]; fun_prop
  have hUc : ContinuousOn U (Ici T) :=
    augEncode.continuous.comp_continuousOn (hy.prodMk hh.continuousOn)
  have hΨ : ContinuousOn Ψ (Ici T) := by
    have hn : ContinuousOn (fun t => ‖U t‖⁻¹) (Ici T) :=
      hUc.norm.inv₀ (fun t _ => norm_ne_zero_iff.mpr (hNZ t))
    have hs : Continuous (fun t => mu*(h t)^2/2) := by fun_prop
    exact (hn.pow 2).mul (hPhi.add hs.continuousOn)
  have hΨval (t : ℝ) (ht : T ≤ t) :
      Ψ t = ray (Aaux (face t)) (unit (U t))/2 := by
    rw [unit,ray_positive_scale]
    change _ = ((‖U t‖⁻¹)^2 * ray (augOperator (A (face t)) mu) (augEncode (y t,h t)))/2
    rw [augOperator_ray]
    dsimp [Ψ]
    rw [hval t ht]
    ring
  have hUlip (a c : ℝ) (ha : T ≤ a) (hac : a ≤ c) :
      ∃ L : ℝ≥0, LipschitzOnWith L U (Icc a c) := by
    obtain ⟨L,hL⟩ := hLip a c ha hac
    obtain ⟨M,hM⟩ := scalar_exp_lipschitz hmu a c
    exact ⟨_,augEncode.lipschitz.comp_lipschitzOnWith (hL.prodMk hM)⟩
  have hUflow : ∀ᵐ t : ℝ, T < t →
      HasDerivAt U (Aaux (face t) (U t)+err t) t ∧ ‖err t‖ ≤ (2*C)*Real.exp (-b*t)*‖U t‖ := by
    filter_upwards [hflow] with t ht htT
    have he := ht htT
    refine ⟨aug_velocity (A (face t)) mu he.1,?_⟩
    change ‖augEncode (e t,0)‖ ≤ (2*C)*Real.exp (-b*t)*‖U t‖
    rw [aug_norm_error]
    refine he.2.trans ?_
    have hn := aug_norm_majorizes (y t) (h t)
    have hh0 : 0 ≤ h t := (Real.exp_pos _).le
    rw [abs_of_nonneg hh0] at hn
    exact (mul_le_mul_of_nonneg_left hn (by positivity)).trans_eq (by ring)
  obtain ⟨ν,w,hw,hW⟩ := finite_face_exponential_mode_of_compact_lipschitz Aaux
    (fun i => augOperator_symmetric (A i) (hA i) mu) face U err Ψ T b (2*C)
    hb (by positivity) (fun t _ => hNZ t) hUlip hΨ hΨval hUflow
  have hP := aug_profile_projects hW
  refine ⟨ν,WithLp.ofLp w,?_ ,?_⟩
  · intro hz
    apply hw
    rw [← aug_unpack w,hz,map_zero]
  · exact hP

#print axioms augmented_finite_face_mode
end
end MAIS.O5ExponentialAngular
