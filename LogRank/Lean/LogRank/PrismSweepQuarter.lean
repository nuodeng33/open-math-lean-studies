module

public import LogRank.PrismSweepBase

/-! A half-population conclusion and the directed tail hold together on at least a quarter. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.PrismSweep

open Finset Real Matrix Jet Moment
open scoped Classical
variable {K e q r d p t : ℕ}

variable {H I J L Z Y : Type} [Fintype H] [Fintype I] [Fintype J] [Fintype L] [Fintype Z]
    {Q : Matrix Z (H × L) ℝ} {S : Matrix L I ℝ} {U V T : Finset Y}
    {A : Y → Matrix H I ℝ} {R : Y → Matrix H J ℝ}

theorem prob_quarter (hk : 2 ≤ K) : exp (-(K:ℝ)^6000) ≤ 1/4 := by
  have h : 2 ≤ (K:ℝ) := by exact_mod_cast hk
  have hl : 4 ≤ (K:ℝ)^2 :=
    (by norm_num : (4:ℝ) ≤ 2^2).trans (pow_le_pow_left₀ (by norm_num) h 2)
  have hm := hl.trans (pow_le_pow_right₀ (by linarith only [h]) (by decide : 2 ≤ 6000))
  rw [exp_neg,← one_div]
  exact one_div_le_one_div_of_le (by norm_num)
    (hm.trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)))

theorem quarter (hk : 2 ≤ K)
    (hm : U.card ≤ 2*(small U A S ((t^d:ℕ):ℝ)⁻¹).card)
    (hd : (∑ i ∈ U,
      if ¬ opLE ((R i)ᵀ * (A i * Sᵀ)) (2/(K:ℝ)^1200) then (1:ℝ) else 0)
      < (U.card:ℝ) * exp (-(K:ℝ)^6000)) :
    U.card ≤ 4 * (both U A R S K d t).card := by
  let bad := U.filter fun i => ¬ opLE ((R i)ᵀ * (A i * Sᵀ)) (2/(K:ℝ)^1200)
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one] at hd
  have hbad : (bad.card:ℝ) < U.card * (1/4:ℝ) := hd.trans_le
    (mul_le_mul_of_nonneg_left (prob_quarter hk) (Nat.cast_nonneg _))
  have hx : 4*bad.card < U.card :=
    Nat.cast_lt (α := ℝ) |>.mp (by rw [Nat.cast_mul,Nat.cast_ofNat]; linarith only [hbad])
  have hs : small U A S ((t^d:ℕ):ℝ)⁻¹ ⊆ both U A R S K d t ∪ bad := by
    intro i hi
    obtain ⟨hi,hh⟩ := mem_filter.mp hi
    by_cases h : opLE ((R i)ᵀ * (A i * Sᵀ)) (2/(K:ℝ)^1200)
    · exact mem_union_left _ (mem_filter.mpr ⟨hi,hh,h⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hi,h⟩)
  have hl := (card_le_card hs).trans (card_union_le _ _)
  omega

end LogRank.PrismSweep
