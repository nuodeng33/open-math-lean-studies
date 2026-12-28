module

public import WideWeightedActivation.Characteristic

@[expose] public section
namespace MultiplicationBudget.WideWeightedActivation
open Finset MeasureTheory ActivationGrowth ActivationGeometry
noncomputable section

lemma continuous_phi (P : Finset ℕ) (w : ℕ → ℝ) : Continuous (phi P w) := by
  unfold phi
  exact continuous_finsetSum _ fun z _ => continuous_const.mul
    (FrequencyPacking.continuous_phase.comp (continuous_id.mul continuous_const))

lemma integral_power_integrable (P : Finset ℕ) (w : ℕ → ℝ) (q : ℕ) (M : ℝ) :
    IntegrableOn (fun x => ‖phi P w x‖^q) (FrequencyPacking.band M) := by
  unfold FrequencyPacking.band
  exact ((continuous_phi P w).norm.pow q).continuousOn.integrableOn_compact isCompact_Icc

lemma rate_nonneg {P U : Finset ℕ} {w : ℕ → ℝ} {B : ℕ → Finset ℕ} {q : ℕ}
    (hw : ∀ z ∈ P, 0 ≤ w z) (hB : ∀ k ∈ U, B k ⊆ P) :
    ∀ k ∈ U, 0 ≤ rate w B q k := by
  intro k hk
  exact mul_nonneg (mul_nonneg cStar_nonneg (Nat.cast_nonneg _))
    (sum_nonneg fun z hz => hw z (hB k hk hz))

/-- Polymorphic finite net integration, to avoid expanding the actual
sixteen-million-point Fin mesh in any kernel computation. -/
lemma integrate_finite_net {I : Type} [Fintype I] (c : I → ℝ) (P U : Finset ℕ)
    (w : ℕ → ℝ) (B : ℕ → Finset ℕ) (q : ℕ) (M : ℝ)
    (hM : 0 < M) (ok : FrequencyPacking.Aligned M w B U)
    (hr : ∀ k ∈ U, 0 ≤ rate w B q k)
    (hp : ∀ x, ‖phi P w x‖^q ≤ ∑ i : I, kernel w B (c i) (rate w B q) U x) :
    (∫ x in FrequencyPacking.band M, ‖phi P w x‖^q) ≤
      (Fintype.card I:ℝ)*((1/M)*sizePrice (rate w B q) U length) := by
  have bound := setIntegral_mono (integral_power_integrable P w q M)
    (g := fun x => ∑ i : I, kernel w B (c i) (rate w B q) U x)
    (integrable_finsetSum _ (fun _ _ => integrable_kernel)) hp
  rw [integral_finsetSum _ (fun _ _ => integrable_kernel)] at bound
  apply bound.trans
  apply le_trans (sum_le_sum fun i _ => single hM ok hr (c i))
  rw [sum_const,card_univ,nsmul_eq_mul]

theorem integral_bound (P U : Finset ℕ) (w : ℕ → ℝ) (B : ℕ → Finset ℕ) (q : ℕ) (M : ℝ)
    (hM : 0 < M) (ok : FrequencyPacking.Aligned M w B U)
    (hw : ∀ z ∈ P, 0 ≤ w z) (hm : ∑ z ∈ P, w z = 1)
    (hB : ∀ k ∈ U, B k ⊆ P) (hdis : (↑U : Set ℕ).PairwiseDisjoint B) :
    (∫ x in FrequencyPacking.band M, ‖phi P w x‖^q) ≤
      (2:ℝ)^24*((1/M)*sizePrice (rate w B q) U length) := by
  have h := integrate_finite_net center P U w B q M hM ok (rate_nonneg hw hB)
    (fun x => pointwise_bound P U w B q x hw hm hB hdis)
  have hc : (Fintype.card Mesh:ℝ) = (2:ℝ)^24 := by
    rw [Fintype.card_fin]
    norm_num
  rw [hc] at h
  exact h

/-- This is the exact RHS bridge for (6), before the separate squared-sinc
concentration inequality. -/
theorem scaled_integral_bound (P U : Finset ℕ) (w : ℕ → ℝ) (B : ℕ → Finset ℕ) (q : ℕ) (M : ℝ)
    (hM : 0 < M) (ok : FrequencyPacking.Aligned M w B U)
    (hw : ∀ z ∈ P, 0 ≤ w z) (hm : ∑ z ∈ P, w z = 1)
    (hB : ∀ k ∈ U, B k ⊆ P) (hdis : (↑U : Set ℕ).PairwiseDisjoint B) :
    16*M*(∫ x in FrequencyPacking.band M, ‖phi P w x‖^q) ≤
      (2:ℝ)^28*sizePrice (rate w B q) U length := by
  calc
    _ ≤ 16*M*((2:ℝ)^24*((1/M)*sizePrice (rate w B q) U length)) :=
      mul_le_mul_of_nonneg_left (integral_bound P U w B q M hM ok hw hm hB hdis) (by positivity)
    _ = _ := by field_simp; norm_num

end
end MultiplicationBudget.WideWeightedActivation
