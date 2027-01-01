module

public import LogRank.PaneFlowLevel

/-! Retain a common strong signal while excluding two fixed exceptional sets. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.PaneFlow

open Finset Real Matrix Jet Moment
open scoped Classical

variable {H L Z Y : Type} [Fintype H] [Fintype L] [Fintype Z]


variable {U : Finset Y} {k : ℝ}

theorem strong_group (hk : 1024 ≤ k) (hu : U.Nonempty)
    (f g h : Y → ℝ) (a b : ℝ) (hf : ∀ i ∈ U, f i ≤ 1)
    (hs : 128/k^1202 ≤ avg U f)
    (hg : (∑ i ∈ U, if a < g i then (1:ℝ) else 0) ≤ U.card * exp (-(k^70000)))
    (hh : (∑ i ∈ U, if b < h i then (1:ℝ) else 0) ≤ U.card * exp (-(k^70000))) :
    ∃ V ⊆ U, V.Nonempty ∧ (U.card:ℝ) ≤ V.card * k^1202 ∧
      ∀ i ∈ V, 64/k^1202 ≤ f i ∧ g i ≤ a ∧ h i ≤ b := by
  have hp := pos hk
  let P i := 64/k^1202 ≤ f i ∧ g i ≤ a ∧ h i ≤ b
  let V := U.filter P
  have h₀ : 0 ≤ 64/k^1202 := by positivity
  have hb (i : Y) (hi : i ∈ U) : f i ≤ 64/k^1202 +
      (if a < g i then (1:ℝ) else 0) + (if b < h i then (1:ℝ) else 0)
        + (if P i then (1:ℝ) else 0) := by
    by_cases hx : a < g i
    · rw [ite_eq_left hx]
      split_ifs <;> linarith only [hf i hi,h₀]
    rw [ite_eq_right hx]
    by_cases hy : b < h i
    · rw [ite_eq_left hy]
      split_ifs <;> linarith only [hf i hi,h₀]
    rw [ite_eq_right hy]
    by_cases hz : 64/k^1202 ≤ f i
    · rw [ite_eq_left (show P i from ⟨hz,le_of_not_gt hx,le_of_not_gt hy⟩)]
      linarith only [hf i hi,h₀]
    rw [ite_eq_right (show ¬P i from fun e => hz e.1)]
    linarith only [hz]
  have he : (∑ i ∈ U, if P i then (1:ℝ) else 0) = (V.card:ℝ) := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  have h₁ := sum_le_sum hb
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,he] at h₁
  change _ ≤ _ + (V.card:ℝ) at h₁
  rw [avg,le_div_iff₀ (card_real hu)] at hs
  have h₂ := mul_le_mul_of_nonneg_left (exp_small hk (by decide : 1202 < 70000))
    (Nat.cast_nonneg U.card)
  have hc : (U.card:ℝ) ≤ V.card * k^1202 := by
    rw [← div_le_iff₀ (by positivity)]
    rw [div_eq_mul_one_div (128:ℝ)] at hs
    rw [div_eq_mul_one_div (64:ℝ)] at h₁
    rw [div_eq_mul_one_div]
    linarith only [h₁,hs,hg,hh,h₂,Nat.cast_nonneg (α := ℝ) V.card]
  have hn : V.Nonempty := by
    by_contra hh'
    rw [not_nonempty_iff_eq_empty.mp hh',card_empty,Nat.cast_zero,zero_mul] at hc
    exact (card_real hu).not_ge hc
  exact ⟨V,filter_subset _ _,hn,hc,fun _ hi => (mem_filter.mp hi).2⟩

end LogRank.PaneFlow
