import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic.Ring

/-! A dimension-squaring reduction to nonnegative Continuous Skolem instances.
The construction uses only copying, multiplication and addition of entries.
-/
open scoped Kronecker
open Matrix NormedSpace

namespace SkolemTangencies

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

private def leftMap : Matrix ι ι ℝ →+* Matrix (ι × κ) (ι × κ) ℝ where
  toFun a := a ⊗ₖ (1 : Matrix κ κ ℝ)
  map_one' := Matrix.one_kronecker_one
  map_mul' a b := by simpa only [mul_one] using
    Matrix.mul_kronecker_mul a b (1 : Matrix κ κ ℝ) (1 : Matrix κ κ ℝ)
  map_zero' := Matrix.zero_kronecker _
  map_add' a b := Matrix.add_kronecker _ _ _

private def rightMap : Matrix κ κ ℝ →+* Matrix (ι × κ) (ι × κ) ℝ where
  toFun a := (1 : Matrix ι ι ℝ) ⊗ₖ a
  map_one' := Matrix.one_kronecker_one
  map_mul' a b := by simpa only [mul_one] using
    Matrix.mul_kronecker_mul (1 : Matrix ι ι ℝ) (1 : Matrix ι ι ℝ) a b
  map_zero' := Matrix.kronecker_zero _
  map_add' a b := Matrix.kronecker_add _ _ _

private theorem continuous_left : Continuous (leftMap (ι := ι) (κ := κ)) := by
  apply continuous_pi; intro i; apply continuous_pi; intro j
  change Continuous (fun a : Matrix ι ι ℝ => a i.1 j.1 * (1 : Matrix κ κ ℝ) i.2 j.2)
  exact ((continuous_apply _).comp (continuous_apply _)).mul continuous_const

private theorem continuous_right : Continuous (rightMap (ι := ι) (κ := κ)) := by
  apply continuous_pi; intro i; apply continuous_pi; intro j
  change Continuous (fun a : Matrix κ κ ℝ => (1 : Matrix ι ι ℝ) i.1 j.1 * a i.2 j.2)
  exact continuous_const.mul ((continuous_apply _).comp (continuous_apply _))

def generator {R : Type} [Semiring R] (a : Matrix ι ι R) (b : Matrix κ κ R) :
    Matrix (ι × κ) (ι × κ) R := a ⊗ₖ (1 : Matrix κ κ R) + (1 : Matrix ι ι R) ⊗ₖ b

private theorem cross_comm (a : Matrix ι ι ℝ) (b : Matrix κ κ ℝ) :
    Commute (a ⊗ₖ (1 : Matrix κ κ ℝ)) ((1 : Matrix ι ι ℝ) ⊗ₖ b) := by
  unfold Commute SemiconjBy
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
  simp

theorem exp_generator (a : Matrix ι ι ℝ) (b : Matrix κ κ ℝ) (t : ℝ) :
    exp ℝ (t • generator a b) = exp ℝ (t • a) ⊗ₖ exp ℝ (t • b) := by
  have e1 : exp ℝ ((t • a) ⊗ₖ (1 : Matrix κ κ ℝ)) = exp ℝ (t • a) ⊗ₖ (1 : Matrix κ κ ℝ) := by
    open scoped Matrix.Norms.Operator in
    exact (NormedSpace.map_exp ℝ (leftMap (ι := ι) (κ := κ))
      (continuous_left (ι := ι) (κ := κ)) (t • a)).symm
  have e2 : exp ℝ ((1 : Matrix ι ι ℝ) ⊗ₖ (t • b)) = (1 : Matrix ι ι ℝ) ⊗ₖ exp ℝ (t • b) := by
    open scoped Matrix.Norms.Operator in
    exact (NormedSpace.map_exp ℝ (rightMap (ι := ι) (κ := κ))
      (continuous_right (ι := ι) (κ := κ)) (t • b)).symm
  rw [generator, smul_add, ← Matrix.smul_kronecker, ← Matrix.kronecker_smul,
      Matrix.exp_add_of_commute _ _ _ (cross_comm _ _), e1, e2, ← Matrix.mul_kronecker_mul]
  simp

def vecPair {R : Type} [Mul R] (u : ι → R) (v : κ → R) : ι × κ → R := fun p => u p.1 * v p.2

/-- uᵀ exp(tA) v as an explicit scalar sum. -/
noncomputable def observation (a : Matrix ι ι ℝ) (u v : ι → ℝ) (t : ℝ) : ℝ :=
  ∑ i, ∑ j, u i * (exp ℝ (t • a)) i j * v j

theorem observation_product (a : Matrix ι ι ℝ) (b : Matrix κ κ ℝ)
    (u v : ι → ℝ) (w z : κ → ℝ) (t : ℝ) :
    observation (generator a b) (vecPair u w) (vecPair v z) t =
      observation a u v t * observation b w z t := by
  simp only [observation, exp_generator, vecPair, Fintype.sum_prod_type, Matrix.kronecker_apply]
  simp_rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro j _
  apply Finset.sum_congr rfl; intro k _
  apply Finset.sum_congr rfl; intro l _
  ring

theorem squared_observation (a : Matrix ι ι ℝ) (u v : ι → ℝ) (t : ℝ) :
    observation (generator a a) (vecPair u u) (vecPair v v) t = observation a u v t ^ 2 := by
  rw [observation_product, pow_two]

theorem bounded_zero_iff_nonnegative_instance
    (a : Matrix ι ι ℝ) (u v : ι → ℝ) (lo hi : ℝ) :
    (∃ t ∈ Set.Icc lo hi, observation a u v t = 0) ↔
      ∃ t ∈ Set.Icc lo hi, observation (generator a a) (vecPair u u) (vecPair v v) t = 0 := by
  simp [squared_observation]

theorem lifted_nonnegative (a : Matrix ι ι ℝ) (u v : ι → ℝ) (t : ℝ) :
    0 ≤ observation (generator a a) (vecPair u u) (vecPair v v) t := by
  rw [squared_observation]; exact sq_nonneg _

#print axioms bounded_zero_iff_nonnegative_instance
end SkolemTangencies
