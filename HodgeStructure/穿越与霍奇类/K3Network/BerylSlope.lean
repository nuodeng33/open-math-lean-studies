import BerylWindow

namespace KSBeryl
open Finset

theorem inside (K i : ℕ) :
    (2*K)*i ≤ i^2 + weight (2*K) i := by
  unfold weight
  rcases le_total i (2*K) with h | h
  · have e : 2*K-i+i = 2*K := Nat.sub_add_cancel h
    nlinarith
  · exact (show (2*K)*i ≤ i^2 by simpa [pow_two] using Nat.mul_le_mul_right i h).trans
      (Nat.le_add_right _ _)

theorem cut {r K N : ℕ} (b : ℕ → ℕ)
    (h₁ : ∑ i ∈ range N, i*b i = r)
    (h₂ : ∑ i ∈ range N, i^2*b i ≤ K*r) :
    K*r ≤ ∑ i ∈ range N, weight (2*K) i*b i := by
  have bound : ∑ i ∈ range N, (2*K)*(i*b i) ≤
      ∑ i ∈ range N, (i^2*b i + weight (2*K) i*b i) := by
    apply sum_le_sum
    intro i _
    rw [← mul_assoc, ← add_mul]
    exact Nat.mul_le_mul_right _ (inside K i)
  rw [← mul_sum, h₁, sum_add_distrib] at bound
  nlinarith only [bound,h₂]

theorem slope {r K u N : ℕ} (b : ℕ → ℕ) (hK : 0 < K)
    (h₁ : ∑ i ∈ range N, i*b i = r)
    (h₂ : ∑ i ∈ range N, i^2*b i ≤ K*r)
    (h₃ : ∑ i ∈ range N, (b i)^2 ≤ 2*u) :
    30*r^2 ≤ 64*u*K^3 := by
  have bound := (Nat.pow_le_pow_left (cut b h₁ h₂) 2).trans
    (sum_mul_sq_le_sq_mul_sq (range N) (weight (2*K)) b)
  apply le_of_mul_le_mul_left _ (show 0 < K^2 from pow_pos hK _)
  calc
    K ^ 2 * (30*r^2) = 30*(K*r)^2 := by ring
    _ ≤ _ := Nat.mul_le_mul_left 30 bound
    _ = (30 * ∑ i ∈ range N, (weight (2*K) i)^2) * ∑ i ∈ range N, (b i)^2 := by
      rw [mul_assoc]
    _ ≤ (2*K)^5 * (2*u) := Nat.mul_le_mul (mass (2*K) N) h₃
    _ = _ := by ring

end KSBeryl