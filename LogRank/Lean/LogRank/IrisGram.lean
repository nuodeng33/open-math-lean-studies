module

public import LogRank.IrisBase

/-! The Gram matrix on the original letters accounts for every ordered tensor after a rectangular linear map. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Iris

open Finset Matrix Jet Compression Moment Square Square.Fast Brook
open scoped Classical
variable {I J : Type} [Fintype I] [Fintype J]
    {R : Type} [CommRing R] [Algebra ℝ R] {P : Ideal R}
    {d n : ℕ} {r α : ℝ} {L : R →ₗ[ℝ] ℝ} {x : I → R}

private theorem head_pair (B : Matrix I J ℝ) (x y : I → ℝ) :
    (∑ j, (∑ i, B i j * x i)*(∑ i, B i j * y i)) =
      ∑ i, ∑ l, (B*Bᵀ) i l * (x i * y l) := by
  conv_lhs => arg 2; ext j; rw [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  simp only [Matrix.mul_apply,Matrix.transpose_apply,sum_mul,Finset.mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun l _ => sum_congr rfl fun j _ => by ring

private theorem paired_step (L L' : R →ₗ[ℝ] ℝ) (x : I → R)
    (B : Matrix I J ℝ) (n : ℕ) :
    tensorRead L (cols x B) (n+1) ⬝ᵥ tensorRead L' (cols x B) (n+1) =
      ∑ i, ∑ l, (B*Bᵀ) i l * (tensorRead (wordShift L (x i)) (cols x B) n ⬝ᵥ
        tensorRead (wordShift L' (x l)) (cols x B) n) := by
  rw [dotProduct,Match.sum_cons,sum_comm]
  have e (p : R →ₗ[ℝ] ℝ) (j : J) (w : Tape J n) :
      tensorRead p (cols x B) (n+1) (Match.cons j w) =
        ∑ i, B i j * tensorRead (wordShift p (x i)) (cols x B) n w :=
    (tensor_cons ..).trans (tensor_lin p x (B.col j) _ _)
  simp only [e]
  conv_rhs => simp only [dotProduct,Finset.mul_sum]
  conv_lhs =>
    arg 2
    ext w
    rw [head_pair B (fun i => tensorRead (wordShift L (x i)) (cols x B) n w)
      (fun i => tensorRead (wordShift L' (x i)) (cols x B) n w)]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]

omit [Fintype J] in
private theorem adjoint_step (L L' : R →ₗ[ℝ] ℝ) (x : I → R)
    (A : Matrix I I ℝ) (n : ℕ) :
    tensorRead L x (n+1) ⬝ᵥ (factor A (n+1) *ᵥ tensorRead L' x (n+1)) =
      ∑ i, ∑ l, A i l * (tensorRead (wordShift L (x i)) x n ⬝ᵥ
        (factor A n *ᵥ tensorRead (wordShift L' (x l)) x n)) := by
  rw [dotProduct,Match.sum_cons]
  simp only [tensor_cons,factor_apply,dotProduct,Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun l _ => sum_congr rfl fun j _ => by rw [mul_left_comm]

theorem gram_pair (L L' : R →ₗ[ℝ] ℝ) (x : I → R) (B : Matrix I J ℝ) (n : ℕ) :
    tensorRead L (cols x B) n ⬝ᵥ tensorRead L' (cols x B) n =
      tensorRead L x n ⬝ᵥ (factor (B*Bᵀ) n *ᵥ tensorRead L' x n) := by
  induction n generalizing L L' with
  | zero => simp [tensorRead,dotProduct,mulVec,factor]
  | succ n ih => simp only [paired_step,adjoint_step,ih]

theorem gram (L : R →ₗ[ℝ] ℝ) (x : I → R) (B : Matrix I J ℝ) (n : ℕ) :
    en (tensorRead L (cols x B) n) = Mica.energy (B * Bᵀ) (tensorRead L x n) :=
  gram_pair L L x B n

end LogRank.Iris
