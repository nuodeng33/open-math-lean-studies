module

public import LogRank.JetOperators

/-! The two row-sum and column-sum estimates for a nonnegative operator. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Jet

open Finset Matrix Moment
variable {Z : Type} {d : ℕ}

variable {I J : Type} [Fintype I] [Fintype J] {M : Matrix I J ℝ} {r c : ℝ}

theorem weighted_cauchy (p v : J → ℝ) (hp : ∀ j, 0 ≤ p j) :
    (p ⬝ᵥ v)^2 ≤ (∑ j, p j) * ∑ j, p j * (v j)^2 := by
  have h := sum_mul_sq_le_sq_mul_sq (univ : Finset J)
    (fun j => Real.sqrt (p j)) (fun j => Real.sqrt (p j) * v j)
  simpa only [dotProduct,← mul_assoc,Real.mul_self_sqrt (hp _),mul_pow,
    Real.sq_sqrt (hp _)] using h

theorem schur_test (hp : ∀ i j, 0 ≤ M i j)
    (hr : ∀ i, ∑ j, M i j ≤ r) (hc : ∀ j, ∑ i, M i j ≤ c) (h : 0 ≤ r) (v : J → ℝ) :
    test M v ≤ r * c * (v ⬝ᵥ v) := by
  have he (i : I) : (M i ⬝ᵥ v)^2 ≤ r * ∑ j, M i j * (v j)^2 :=
    (weighted_cauchy _ _ (hp i)).trans (mul_le_mul_of_nonneg_right (hr i)
      (sum_nonneg (fun j _ => mul_nonneg (hp i j) (sq_nonneg _))))
  have ht := sum_le_sum (s := univ) fun i _ => he i
  rw [← Finset.mul_sum,sum_comm (f := fun i j => M i j * (v j)^2)] at ht
  rw [mul_assoc]
  have hx : test M v = ∑ i, (M i ⬝ᵥ v)^2 := by simp only [test,dotProduct,mulVec,sq]
  rw [hx]
  apply ht.trans
  apply mul_le_mul_of_nonneg_left _ h
  rw [dotProduct,Finset.mul_sum]
  apply sum_le_sum
  intro j _
  rw [← Finset.sum_mul,← sq]
  exact mul_le_mul_of_nonneg_right (hc j) (sq_nonneg _)

theorem schur_transpose (hp : ∀ i j, 0 ≤ M i j)
    (hr : ∀ i, ∑ j, M i j ≤ r) (hc : ∀ j, ∑ i, M i j ≤ c) (h : 0 ≤ c) (v : I → ℝ) :
    test Mᵀ v ≤ r * c * (v ⬝ᵥ v) := by
  rw [mul_comm r]
  exact schur_test (M := Mᵀ) (fun i j => hp j i) hc hr h v

end LogRank.Jet
