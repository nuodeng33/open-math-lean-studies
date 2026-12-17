module

public import O5ReluSubtractModes
public import O5ReluPrefixAugment

@[expose] public section

/-! The actual ReLU remainder retains a single exponential relative bound
after the Euclidean packing of a possibly cancelling finite prefix.
The scalar-augmentation choice is made from the physical centered tensor. -/
open Filter MeasureTheory Set Finset InnerProductSpace
open scoped Topology
open MAIS.Decay MAIS.SelectionRadial MAIS.SelectionFace MAIS.SelectionFaceOperator
open MAIS.SelectionUniformFace MAIS.SelectionFaceTaylor MAIS.SelectionNonzeroLimit MAIS.SelectionEnergy
open MAIS.O5Exponential
namespace MAIS.O5ExponentialAngular
noncomputable section
variable {I G : Type} [Group G] [Fintype G] [Fintype I] {X : Type*}

private theorem parameterUnpack_dom (p : Params I G) :
    ‖p‖ ≤ ‖(parameterTables : ParameterSpace I G →L[ℝ] Params I G)‖*‖parameterUnpack p‖ := by
  have hp : parameterTables (parameterUnpack p) = p := by
    change parameterEquiv (parameterEquiv.symm p) = p
    exact ContinuousLinearEquiv.apply_symm_apply _ _
  calc
    _ = ‖parameterTables (parameterUnpack p)‖ := congrArg norm hp.symm
    _ ≤ _ := (parameterTables : ParameterSpace I G →L[ℝ] Params I G).le_opNorm (parameterUnpack p)

theorem physical_relative_error_with_optional_scalar
    (S : Finset X) (r : X → ℝ) (c : X → Params I G) (y : ℝ → Params I G)
    (err : ℝ → ParameterSpace I G) (last b K C₁ T₀ : ℝ)
    (hr : ∀ i ∈ S, last ≤ r i) (hn : ∀ i ∈ S, r i < 0)
    (hy : Tendsto (fun t => Real.exp (-last*t) • y t) atTop (𝓝 0))
    (hy0 : Tendsto y atTop (𝓝 0)) (hK : 0 ≤ K) (hC₁ : 0 ≤ C₁)
    (hdecay : ∀ᶠ t in atTop, ‖parameterUnpack (modeSum S r c t+y t)‖ ≤ C₁*Real.exp (-b*t))
    (herr : ∀ᵐ t : ℝ, T₀ ≤ t →
      ‖err t‖ ≤ K*‖parameterUnpack (modeSum S r c t+y t)‖*‖centeredLogits (modeSum S r c t+y t)‖) :
    let P := modeSum S r c
    ∃ C ≥ 0,
      ((∀ᶠ t in atTop, centeredLogits (P t) = 0) ∧
        ∃ S₀, ∀ᵐ t : ℝ, S₀ ≤ t → ‖err t‖ ≤ C*Real.exp (-b*t)*‖parameterUnpack (y t)‖) ∨
      (∃ mu < 0, ∃ L : Tensor G, L ≠ 0 ∧
        Tendsto (fun t => Real.exp (-mu*t) • centeredLogits (P t)) atTop (𝓝 L) ∧
        ∃ S₀, ∀ᵐ t : ℝ, S₀ ≤ t → ‖err t‖ ≤ C*Real.exp (-b*t)*
          (‖parameterUnpack (y t)‖+Real.exp (mu*t))) := by
  dsimp only
  let P := modeSum S r c
  obtain ⟨D,hD,hcases⟩ := physical_prefix_augmented_bound S r c y last hr hn hy hy0
  let L := max 1 ‖(parameterTables : ParameterSpace I G →L[ℝ] Params I G)‖
  have hL : 0 ≤ L := (zero_le_one).trans (le_max_left _ _)
  have hL1 : 1 ≤ L := le_max_left _ _
  have hPack (t : ℝ) : ‖y t‖ ≤ L*‖parameterUnpack (y t)‖ :=
    (parameterUnpack_dom (y t)).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  let C := K*C₁*D*L
  refine ⟨C,by positivity,?_⟩
  obtain ⟨A,hA⟩ := eventually_atTop.mp hdecay
  rcases hcases with ⟨hz,hB⟩ | ⟨mu,hmu,V,hV,hVlim,hB⟩
  · left
    refine ⟨hz,?_⟩
    obtain ⟨B,hB₀⟩ := eventually_atTop.mp hB
    refine ⟨max T₀ (max A B),?_⟩
    filter_upwards [herr] with t ht htab
    have htAB := (le_max_right T₀ (max A B)).trans htab
    have ht₀ := (le_max_left T₀ (max A B)).trans htab
    have hx := hA t ((le_max_left _ _).trans htAB)
    have hs := (hB₀ t ((le_max_right _ _).trans htAB)).trans
      (mul_le_mul_of_nonneg_left (hPack t) hD)
    have hn₁ := mul_le_mul_of_nonneg_left hx hK
    have hn₂ : 0 ≤ K*(C₁*Real.exp (-b*t)) := by positivity
    refine (ht ht₀).trans ((mul_le_mul_of_nonneg_right hn₁ (norm_nonneg _)).trans
      ((mul_le_mul_of_nonneg_left hs hn₂).trans_eq ?_))
    unfold C
    ring
  · right
    refine ⟨mu,hmu,V,hV,hVlim,?_⟩
    obtain ⟨B,hB₀⟩ := eventually_atTop.mp hB
    refine ⟨max T₀ (max A B),?_⟩
    filter_upwards [herr] with t ht htab
    have htAB := (le_max_right T₀ (max A B)).trans htab
    have ht₀ := (le_max_left T₀ (max A B)).trans htab
    have hx := hA t ((le_max_left _ _).trans htAB)
    have hy₁ : ‖y t‖+Real.exp (mu*t) ≤ L*(‖parameterUnpack (y t)‖+Real.exp (mu*t)) := by
      rw [mul_add]
      exact add_le_add (hPack t) (le_mul_of_one_le_left (Real.exp_pos _).le hL1)
    have hs := (hB₀ t ((le_max_right _ _).trans htAB)).trans
      (mul_le_mul_of_nonneg_left hy₁ hD)
    have hn₁ := mul_le_mul_of_nonneg_left hx hK
    have hn₂ : 0 ≤ K*(C₁*Real.exp (-b*t)) := by positivity
    refine (ht ht₀).trans ((mul_le_mul_of_nonneg_right hn₁ (norm_nonneg _)).trans
      ((mul_le_mul_of_nonneg_left hs hn₂).trans_eq ?_))
    unfold C
    ring

#print axioms physical_relative_error_with_optional_scalar
end
end MAIS.O5ExponentialAngular
