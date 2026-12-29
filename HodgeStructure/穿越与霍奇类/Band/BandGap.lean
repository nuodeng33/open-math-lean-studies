import BandTight

noncomputable section
open Finset
namespace Band
variable {ι κ : Type} [Fintype ι] [Fintype κ]

variable [DecidableEq ι]

def slack (G : ι → ι → ℝ) (x : ι → ℝ) (E : ℝ) (i j : ι) :=
  2*x i*x j*G i j + E*(x i^2+x j^2) - (if i = j then 2*x i^2 else 0)

theorem slack_sum {G : ι → ι → ℝ} {x : ι → ℝ} {E : ℝ}
    (hn : (Fintype.card ι : ℝ) * E = 1)
    (hz : ∀ i, ∑ j, x j * G i j = 0) :
    ∑ i, ∑ j, slack G x E i j = 0 := by
  have h (i : ι) : ∑ j, slack G x E i j = E * (∑ j, x j^2) - x i^2 := by
    unfold slack
    simp_rw [mul_assoc (2 * x i), sum_sub_distrib, sum_add_distrib, ← mul_sum]
    rw [hz, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]
    simp
    linear_combination x i ^ 2 * hn
  simp_rw [h]
  rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_assoc, hn]
  ring

omit [Fintype ι] in
theorem slack_nn {G : ι → ι → ℝ} (x : ι → ℝ) {E : ℝ}
    (hd : ∀ i, 1-E ≤ G i i) (hc : ∀ i j, i ≠ j → |G i j| ≤ E)
    (i j : ι) : 0 ≤ slack G x E i j := by
  unfold slack
  by_cases e : i = j
  · subst j
    rw [ite_eq_left rfl]
    nlinarith [mul_nonneg (sq_nonneg (x i)) (sub_nonneg.mpr (hd i))]
  rw [ite_eq_right e]
  have hm := mul_nonneg (sq_nonneg (x i - x j)) (sub_nonneg.mpr (abs_le.mp (hc i j e)).2)
  have hp := mul_nonneg (sq_nonneg (x i + x j)) (sub_nonneg.mpr (abs_le.mp (hc i j e)).1)
  linarith

theorem slack_zero {G : ι → ι → ℝ} {x : ι → ℝ} {E : ℝ}
    (hn : (Fintype.card ι : ℝ) * E = 1)
    (hd : ∀ i, 1-E ≤ G i i) (hc : ∀ i j, i ≠ j → |G i j| ≤ E)
    (hz : ∀ i, ∑ j, x j * G i j = 0) (i j : ι) :
    slack G x E i j = 0 := by
  have z := slack_sum hn hz
  have n := slack_nn x hd hc
  have r := (sum_eq_zero_iff_of_nonneg (fun a _ =>
    sum_nonneg (fun b _ => n a b))).mp z i (mem_univ _)
  exact (sum_eq_zero_iff_of_nonneg (fun b _ => n i b)).mp r j (mem_univ _)

end Band
