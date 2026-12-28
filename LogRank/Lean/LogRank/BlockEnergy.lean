module

public import LogRank.BlockWalsh

/-! Quadratic forms of diagonal witnesses and Parseval by finite sums. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.BlockLift

open Finset
variable {n m : ℕ}


def score (A : Finset (Square n)) (z : Square n) : ℝ := (∑ x ∈ A, phi z x)^2

theorem score_nn (A : Finset (Square n)) (z : Square n) : 0 ≤ score A z :=
  sq_nonneg _

theorem score_sum (A : Finset (Square n)) (w : Square n → ℝ) :
    ∑ z, w z * score A z = ∑ x ∈ A, ∑ y ∈ A, ∑ z, w z * (phi z x * phi z y) := by
  simp only [score,sq,sum_mul,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun z _ =>
    congrArg (w z * ·) (mul_comm _ _)

theorem parseval (A : Finset (Square n)) :
    ∑ z, score A z = (Fintype.card (Square n) : ℝ) * A.card := by
  have h := score_sum A (fun _ => 1)
  simp only [one_mul,orthogonal] at h
  rw [h]
  have k (x : Square n) (hx : x ∈ A) :
      ∑ y ∈ A, (if x = y then (Fintype.card (Square n) : ℝ) else 0)
        = (Fintype.card (Square n) : ℝ) := by simp [hx]
  rw [sum_congr rfl k,sum_const,nsmul_eq_mul,mul_comm]

end LogRank.BlockLift
