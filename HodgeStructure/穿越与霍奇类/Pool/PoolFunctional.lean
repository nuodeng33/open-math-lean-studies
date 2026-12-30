import PoolPrice

open Matrix Module MeasureTheory Set Finset
namespace TestCost
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
open TiltChoice
variable {H : Matrix ι ι ℝ}

abbrev Forms (ι : Type*) := Matrix ι ι ℝ

def test (f : Matrix ι ι ℝ →ₗ[ℝ] ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j => f (Matrix.single j i 1)

variable {f : Matrix ι ι ℝ →ₗ[ℝ] ℝ}

theorem represents (f : Matrix ι ι ℝ →ₗ[ℝ] ℝ) (X : Matrix ι ι ℝ) :
    f X = (test f * X).trace := by
  rw [matrix_eq_sum_single X]
  simp only [map_sum,Finset.mul_sum,trace_sum]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl fun j _ => ?_)
  rw [trace_mul_single]
  have ht : Matrix.single i j (X i j) = X i j • (Matrix.single i j 1 : Matrix ι ι ℝ) := by
    ext a b
    simp [Matrix.single_apply, mul_ite]
  rw [ht,map_smul,smul_eq_mul,mul_comm]
  rfl

theorem on_single (f : Matrix ι ι ℝ →ₗ[ℝ] ℝ) (z : ι → ℤ) :
    f (toR (outer z)) = cost (test f) (castVec z) := by
  rw [represents,converted,mul_vecMulVec,trace_vecMulVec,dotProduct_comm]
  rfl

omit [Fintype ι] in
theorem symmetric_test (hf : ∀ X, f Xᵀ = f X) : (test f).IsSymm := by
  apply Matrix.ext
  intro i j
  have h := hf (Matrix.single j i 1)
  rw [transpose_single] at h
  exact h

theorem positive_test {b : ℝ} (hf : ∀ X, f Xᵀ = f X)
    (hs : ∀ m : ι → ℤ, m ≠ 0 → b ≤ f (toR (outer m))) : (test f).PosSemidef := by
  rw [posSemidef_iff_dotProduct_mulVec]
  have hk (m : ι → ℤ) : 0 ≤ cost (test f) (castVec m) :=
    bounded_price (fun v hv => (hs v hv).trans_eq (on_single f v)) m
  refine ⟨?_,fun x => ?_⟩
  · rw [Matrix.IsHermitian,conjTranspose_eq_transpose_of_trivial]
    exact symmetric_test hf
  · rw [star_trivial]; exact real_price hk _

end
end TestCost
