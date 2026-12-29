module

public import LogRank.PeriodDeviation

/-! Dyadic means, averages on subsets and a quantile estimate. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Periods

open Finset Matrix Compression Moment
open scoped Classical
variable {A B I J G X Y : Type} [Fintype A] [Fintype B] [Fintype I] [Fintype J]
  [Fintype G] [Fintype X] [Fintype Y] {p q k t n : ℕ}


variable {S : Finset A}

omit [Fintype A] in
theorem avg_sub (S : Finset A) (f g : A → ℝ) :
    avg S (fun a => f a - g a) = avg S f - avg S g := by
  rw [avg,avg,avg,sum_sub_distrib,sub_div]

omit [Fintype A] in
theorem avg_square (hs : S.Nonempty) (f : A → ℝ) :
    (avg S f)^2 ≤ avg S (fun a => (f a)^2) := by
  let t := avg S f
  have hu : 0 ≤ avg S (fun a => (f a)^2 - (2*t)*f a + t^2) := by
    apply avg_nonneg
    intro a _
    linarith only [sq_nonneg (f a - t)]
  rw [avg_add,avg_sub,avg_mul,avg_const hs] at hu
  unfold t at hu
  linarith only [hu]

omit [Fintype A] in
theorem avg_dyadic (hs : S.Nonempty) (f : A → ℝ) (k : ℕ) :
    (avg S f)^(2^k) ≤ avg S (fun a => (f a)^(2^k)) := by
  induction k generalizing f with
  | zero => simp
  | succ k ih =>
    simp only [pow_succ' 2 k,pow_mul]
    exact (pow_le_pow_left₀ (sq_nonneg _) (avg_square hs f) _).trans (ih _)

theorem avg_part (hs : S.Nonempty) (hu : Fintype.card A ≤ t * S.card)
    {f : A → ℝ} (hf : ∀ a, 0 ≤ f a) :
    avg S f ≤ t * avg univ f := by
  have hn : (univ : Finset A).Nonempty := hs.mono (subset_univ _)
  apply le_of_mul_le_mul_left _ (card_real hs)
  rw [avg_times hs,← mul_assoc,mul_comm (S.card:ℝ) (t:ℝ)]
  have hh : ∑ a ∈ S, f a ≤ ∑ a, f a :=
    sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun a _ _ => hf a)
  rw [← avg_times hn,card_univ] at hh
  apply hh.trans
  exact mul_le_mul_of_nonneg_right (show (Fintype.card A:ℝ) ≤ t * (S.card:ℝ) by exact_mod_cast hu) (avg_nonneg (fun a _ => hf a))

theorem avg_half [Nonempty A] {f : A → ℝ} {r : ℝ} (hr : 0 < r)
    (hf : ∀ a, 0 ≤ f a) (he : avg univ f ≤ r) :
    Fintype.card A ≤ 2 * (univ.filter fun a => f a ≤ 2*r).card := by
  let S := univ.filter fun a => f a ≤ 2*r
  have hh : (∑ _a ∈ univ \ S, 2*r) ≤ ∑ a, f a := by
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ (univ \ S))
      (fun a _ _ => hf a))
    apply sum_le_sum
    intro a ha
    exact le_of_not_ge ((mem_sdiff.mp ha).2 ∘ fun h => mem_filter.mpr ⟨mem_univ _,h⟩)
  have hl := mul_le_mul_of_nonneg_left he (card_real (univ_nonempty (α := A))).le
  rw [avg_times univ_nonempty,card_univ] at hl
  rw [sum_const,nsmul_eq_mul] at hh
  have hm : 2 * (↑(univ \ S).card : ℝ) ≤ Fintype.card A := by
    apply le_of_mul_le_mul_right _ hr
    linarith only [hl,hh]
  have hn : 2*(univ \ S).card ≤ Fintype.card A := by exact_mod_cast hm
  have hk := card_sdiff_add_card_eq_card (subset_univ S)
  rw [card_univ] at hk
  change _ ≤ 2*S.card
  omega

end LogRank.Periods
