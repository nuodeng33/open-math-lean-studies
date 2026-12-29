import BandConstruct

noncomputable section
open Finset
namespace Band
variable {ι κ : Type} [Fintype ι] [Fintype κ]

theorem productBound {x y b R : ℝ} (hb : 0 ≤ b) (hx : |x| ≤ b) (hy : |y| ≤ b) :
    |x*y/R^2| ≤ b^2/R^2 := by
  rw [abs_div, abs_mul, abs_of_nonneg (sq_nonneg R), pow_two b]
  exact div_le_div_of_nonneg_right (mul_le_mul hx hy (abs_nonneg _) hb) (sq_nonneg _)

theorem ratioBound {b m R : ℝ} (hm : 0 < m) (hR : 0 < R) (hb : b^2 ≤ 1)
    (hs : (m-1) * b^2 ≤ R^2 - 1) : b^2/R^2 ≤ 1/m := by
  rw [div_le_div_iff₀ (pow_pos hR 2) hm]
  linarith

variable [DecidableEq ι]

theorem uniformBound (w : ι → ℝ) {b R m z : ℝ}
    (hm : 0 < m) (hR : 0 < R) (hb : 0 ≤ b) (hb' : b^2 ≤ 1)
    (hw : ∀ i, |w i| ≤ b) (hs : R^2 = 1+square w) (hn : (m-1)*b^2 ≤ square w)
    (hz : b^2 + z = 1) :
    (∀ i j, |dot (anchor w R i) (anchor w R j) - unitAt j i| ≤ 1/m) ∧
    (∀ i, |dot (anchor w R i) (moving w R b)| ≤ 1/m) ∧
    |square (moving w R b) + z - 1| ≤ 1/m := by
  have ht : b^2 / R^2 ≤ 1/m := ratioBound hm hR hb' (by linarith)
  refine ⟨?_,?_,?_⟩
  · intro i j
    rw [anchor_dot w hR hs, sub_right_comm, sub_self, zero_sub, abs_neg]
    exact (productBound hb (hw i) (hw j)).trans ht
  · intro i
    rw [move_dot w hR hs]
    exact (productBound hb (abs_of_nonneg hb).le (hw i)).trans ht
  · rw [moving_sq w hR hs, sub_add_eq_add_sub, hz, sub_right_comm, sub_self, zero_sub,
        abs_neg, abs_of_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _))]
    exact ht

theorem insideBall (w : ι → ℝ) {b R z : ℝ}
    (hR : 0 < R) (hs : R^2 = 1+square w) (hz : b^2 + z ≤ 1) :
    (∀ i, square (anchor w R i) ≤ 1) ∧ square (moving w R b) + z ≤ 1 := by
  constructor
  · intro i
    unfold square
    rw [anchor_dot w hR hs, show unitAt i i = 1 by simp [unitAt]]
    exact sub_le_self _ (div_nonneg (mul_self_nonneg _) (sq_nonneg _))
  · rw [moving_sq w hR hs]
    linarith [div_nonneg (sq_nonneg b) (sq_nonneg R)]

omit [DecidableEq ι] in
theorem saturate {s : Finset ι} {w : ι → ℝ} {b : ℝ}
    (h : ∀ i ∈ s, |w i| = b) : s.card * b^2 ≤ square w := by
  have e : (s.card : ℝ) * b^2 = ∑ i ∈ s, w i*w i := by
    rw [← nsmul_eq_mul, ← sum_const]
    apply sum_congr rfl
    intro i hi
    rw [← pow_two, ← h i hi,sq_abs]
  rw [e]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => mul_self_nonneg _

end Band
