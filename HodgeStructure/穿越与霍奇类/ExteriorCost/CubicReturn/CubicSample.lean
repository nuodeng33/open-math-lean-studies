import CubicTransfer

namespace CubicReturn

variable {R : ℕ → Type*} [∀ n, Ring (R n)]

noncomputable def fluct (p : ℕ → ℝ) (j : ℕ) := 2*Real.sqrt (p (2^j)-p (2^(j+1)))

theorem powers {J : ℕ} (g : ∀ j, Gauges (R j))
    (P x B : ∀ j, R j) {a p : ℕ → ℝ} {L f : ℝ}
    (hJ : 0 < J) (hbound : ∀ i, p i ≤ 1) (hf : f ≤ p (2^J))
    (he : 1 < 2*f) (hL : 1 ≤ L)
    (hsize : 64*(L+1)^4 ≤ (J:ℝ)*(2*f-1)^2)
    (ha : ∀ j < J, 2*f-p (2^j) ≤ a j)
    (h : ∀ j < J, Block (g j) (P j) (x j) (B j)
       (a j) (1-p (2^j)) (fluct p j)) :
    ∃ j n : ℕ, j < J ∧ 0<n ∧ (n:ℝ)*(2*f-1) ≤ (L+1)*a j ∧
      (g j).nuc (x j^n-P j) ≤ 2/(1+L) := by
  obtain ⟨j,hj,hh⟩ := findSmall hJ (hbound 1) hf (by linarith)
    (by linarith : 0 < 2*f-1) hL hsize
  have hu : 0 ≤ fluct p j := mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
  obtain ⟨n,hn,ht⟩ := smallPower (h j hj) (sub_nonneg.mpr (hbound _)) (by linarith : 0 < 2*f-1)
    (by linarith [ha j hj]) hL hu hh
  exact ⟨j,n,hj,hn,ht⟩

theorem cubicEnvelope {z : ℝ} (h : z ≤ 1) : 4*z^3 ≤ 1 + 3*z := by
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (sq_nonneg (1+2*z))]

theorem cubicAverage {I : Type*} [Fintype I] (x p : I → ℝ) (hp : ∀ i, 0 ≤ p i)
    (ht : ∑ i, p i = 1) (hx : ∀ i, x i ≤ 1) (hz : ∑ i, p i*x i = 0) :
    4 * ∑ i, p i*(x i)^3 ≤ 1 := by
  rw [Finset.mul_sum]
  have hh (i : I) : 4 * (p i * x i^3) ≤ p i + 3 * (p i * x i) := by
    linarith [mul_le_mul_of_nonneg_left (cubicEnvelope (hx i)) (hp i)]
  exact (Finset.sum_le_sum (fun i _ => hh i)).trans (by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ht, hz]
    norm_num)

end CubicReturn
