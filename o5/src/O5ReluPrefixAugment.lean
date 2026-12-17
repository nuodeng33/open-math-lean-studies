module

public import O5ReluPrefixRemainder

@[expose] public section

/-! Exact original ReLU prefix and residual are related by bounds which
survive arbitrary cancellation. The two alternatives correspond to no
extra coordinate, or one positive exponential coordinate. -/
open Filter Finset Set
open scoped Topology NNReal
open MAIS.Decay MAIS.SelectionRadial MAIS.SelectionFace MAIS.SelectionNonzeroLimit
open MAIS.SelectionFaceTaylor
namespace MAIS.O5Exponential
noncomputable section
variable {A : Type*} {I G : Type} [Group G] [Fintype G] [Fintype I]

private theorem norm_eventually_le_of_tendsto {E : Type*} [NormedAddCommGroup E]
    {v : ℝ → E} {z : E} (h : Tendsto v atTop (𝓝 z)) :
    ∀ᶠ t in atTop, ‖v t‖ ≤ ‖z‖ + 1 :=
  (h.norm.eventually_lt_const (by linarith)).mono (fun t ht => ht.le)

theorem tendsto_modeSum_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Finset A) (r : A → ℝ) (c : A → E) (hr : ∀ i ∈ S, r i < 0) :
    Tendsto (modeSum S r c) atTop (𝓝 0) := by
  have h (i : A) (hi : i ∈ S) :
      Tendsto (fun t : ℝ => Real.exp (r i * t) • c i) atTop (𝓝 (0:E)) := by
    have he : Tendsto (fun t : ℝ => Real.exp (r i * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (hr i hi))
    simpa using he.smul (tendsto_const_nhds (x:=c i))
  change Tendsto (fun t : ℝ => ∑ i ∈ S, Real.exp (r i * t) • c i) atTop (𝓝 0)
  simpa using tendsto_finsetSum S h

/-- The actual error bound needed for the linear residual induction: the
norm of the true centered tensor is bounded by a fixed constant times
the residual size, with at most one added exponential of a negative rate. -/
theorem physical_prefix_augmented_bound (S : Finset A) (r : A → ℝ) (c : A → Params I G)
    (y : ℝ → Params I G) (last : ℝ) (hr : ∀ i ∈ S, last ≤ r i)
    (hneg : ∀ i ∈ S, r i < 0)
    (hy : Tendsto (fun t => Real.exp (-last * t) • y t) atTop (𝓝 0))
    (hY : Tendsto y atTop (𝓝 0)) :
    let P := modeSum S r c
    ∃ C : ℝ, 0 ≤ C ∧ (
      ((∀ᶠ t in atTop, centeredLogits (P t) = 0) ∧
        (∀ᶠ t in atTop, ‖centeredLogits (P t + y t)‖ ≤ C * ‖y t‖)) ∨
      (∃ mu < 0, ∃ L : Tensor G, L ≠ 0 ∧
        Tendsto (fun t => Real.exp (-mu * t) • centeredLogits (P t)) atTop (𝓝 L) ∧
        (∀ᶠ t in atTop, ‖centeredLogits (P t + y t)‖ ≤ C * (‖y t‖ + Real.exp (mu * t))))) := by
  classical
  dsimp only
  let P := modeSum S r c
  let K := (centeredLip I G : ℝ)
  have hK : 0 ≤ K := NNReal.coe_nonneg _
  have hp := tendsto_modeSum_zero S r c hneg
  have ht := hp.add hY
  rw [zero_add] at ht
  have hrem : ∀ᶠ t in atTop, ‖centeredLogits (P t+y t)-centeredLogits (P t)‖ ≤ 2*K*‖y t‖ := by
    filter_upwards [physical_output_remainder S r c y last hr hy,
      norm_eventually_le_of_tendsto hp, norm_eventually_le_of_tendsto ht] with t he h₁ h₂
    have hn : ‖P t+y t‖+‖P t‖ ≤ 2 := by
      rw [norm_zero, zero_add] at h₁ h₂
      change ‖P t‖ ≤ 1 at h₁
      change ‖P t+y t‖ ≤ 1 at h₂
      linarith only [h₁,h₂]
    exact he.trans (by rw [mul_comm (2:ℝ) K]; gcongr)
  rcases physical_prefix_output_dichotomy S r c with hz | ⟨mu,hmu,L,hL,hlim⟩
  · refine ⟨2*K, by positivity, Or.inl ⟨hz,?_⟩⟩
    filter_upwards [hz,hrem] with t h₁ h₂
    change centeredLogits (P t) = 0 at h₁
    rw [h₁,sub_zero] at h₂
    exact h₂
  have hmu0 : mu < 0 := by
    obtain ⟨⟨i,j⟩,hij,rfl⟩ := Finset.mem_image.mp hmu
    obtain ⟨hi,hj⟩ := Finset.mem_product.mp hij
    exact add_neg (hneg i hi) (hneg j hj)
  let C := max (2*K) (‖L‖+1)
  refine ⟨C,(by positivity : 0 ≤ ‖L‖+1).trans (le_max_right _ _),
    Or.inr ⟨mu,hmu0,L,hL,hlim,?_⟩⟩
  filter_upwards [hrem,norm_eventually_le_of_tendsto hlim] with t h₁ h₂
  have hPL : ‖centeredLogits (P t)‖ ≤ (‖L‖+1) * Real.exp (mu*t) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at h₂
    have H := mul_le_mul_of_nonneg_left h₂ (Real.exp_pos (mu*t)).le
    rw [← mul_assoc,← Real.exp_add, show mu*t + -mu*t = 0 by ring, Real.exp_zero, one_mul,
      mul_comm (Real.exp (mu*t))] at H
    exact H
  calc
   ‖centeredLogits (P t+y t)‖ ≤ ‖centeredLogits (P t+y t)-centeredLogits (P t)‖ +
       ‖centeredLogits (P t)‖ := by
        nth_rw 1 [← sub_add_cancel (centeredLogits (P t+y t)) (centeredLogits (P t))]
        exact norm_add_le _ _
   _ ≤ 2*K*‖y t‖ + (‖L‖+1)*Real.exp (mu*t) := add_le_add h₁ hPL
   _ ≤ C*(‖y t‖+Real.exp (mu*t)) := by
     rw [mul_add]
     exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
       (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)

#print axioms physical_prefix_augmented_bound
end
end MAIS.O5Exponential
