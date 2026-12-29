import BandGap

noncomputable section
open Finset
namespace Band
variable {ι κ : Type} [Fintype ι] [Fintype κ]

variable [DecidableEq ι]

omit [Fintype ι] in
theorem sameAbs {G : ι → ι → ℝ} {x : ι → ℝ} {E : ℝ}
    (he : 0 < E) (hc : ∀ i j, i ≠ j → |G i j| ≤ E)
    (ht : ∀ i j, slack G x E i j = 0)
    (i j : ι) : |x i| = |x j| := by
  by_cases e : i = j
  · rw [e]
  have ht' := ht i j
  unfold slack at ht'
  rw [ite_eq_right e] at ht'
  have hw : -(x i * x j * G i j) ≤ |x i| * |x j| * E := by
    apply (neg_le_abs _).trans
    rw [abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (hc _ _ e) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  have hq : E * (|x i|-|x j|)^2 ≤ 0 := by
    rw [sub_sq, sq_abs, sq_abs]
    linarith
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((nonpos_of_mul_nonpos_right hq he).antisymm
    (sq_nonneg _)))

omit [Fintype ι] in
theorem sameDiag {G : ι → ι → ℝ} {x : ι → ℝ} {E : ℝ}
    (ht : ∀ i j, slack G x E i j = 0)
    (i : ι) (hi : x i ≠ 0) : G i i = 1 - E := by
  have h := ht i i
  unfold slack at h
  rw [ite_eq_left rfl] at h
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show x i ^ 2 * (G i i - (1-E)) = 0 by linarith)).resolve_left
  exact pow_ne_zero _ hi

theorem signedGram {G : ι → ι → ℝ} {x : ι → ℝ} {E : ℝ}
    (he : 0 < E) (hn : (Fintype.card ι : ℝ) * E = 1)
    (hd : ∀ i, 1-E ≤ G i i) (hc : ∀ i j, i ≠ j → |G i j| ≤ E)
    (hz : ∀ i, ∑ j, x j * G i j = 0) (k : ι) (hk : x k ≠ 0) :
    ∃ s : ι → ℝ, s k = 1 ∧ (∀ i, s i ^ 2 = 1) ∧
      (∀ i, G i i = 1-E) ∧ (∀ i j, i ≠ j → G i j = -E * s i * s j) := by
  have ht := slack_zero hn hd hc hz
  have h (i : ι) : x i ^ 2 = x k ^ 2 := by
    rw [← sq_abs, sameAbs he hc ht i k, sq_abs]
  have hp (i : ι) : x i ≠ 0 := by
    intro e
    apply pow_ne_zero 2 hk
    rw [← h i,e]
    exact zero_pow (by decide)
  refine ⟨fun i => x i / x k, div_self hk, ?_, fun i => sameDiag ht i (hp i), ?_⟩
  · intro i
    rw [div_pow,h,div_self (pow_ne_zero _ hk)]
  · intro i j hij
    have e := ht i j
    unfold slack at e
    rw [ite_eq_right hij, h i, h j] at e
    apply mul_left_cancel₀ (mul_ne_zero (hp i) (hp j))
    have f : x i * x j * (-E * (x i / x k) * (x j / x k)) = -E * x k ^ 2 := by
      calc
        _ = -E * x i ^ 2 * x j ^ 2 / x k ^ 2 := by ring
        _ = _ := by rw [h i,h j,mul_div_cancel_right₀ _ (pow_ne_zero _ hk)]
    rw [f]
    linarith

end Band
