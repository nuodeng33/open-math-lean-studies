module

public import TensorFrontiers.TR19.Small.Table
public import TensorFrontiers.TR19.Five.Hyperplane

/-! Rectangular slice operators and their alternating products. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open StructureCompetition.BinaryMode TensorFrontiers.TR19.Pencil Module
open scoped RealInnerProductSpace Matrix Classical

namespace TensorFrontiers.TR19.Small


open Five

variable {b c : ℕ}

def lin (A : Matrix (Fin b) (Fin c) ℝ) : Vec b →ₗ[ℝ] Vec c :=
  Matrix.toEuclideanLin Aᵀ

theorem lin_apply (A : Matrix (Fin b) (Fin c) ℝ) (x : Vec b) :
    (lin A x).ofLp = x.ofLp ᵥ* A := Matrix.mulVec_transpose A x.ofLp

theorem lin_sq (A : Matrix (Fin b) (Fin c) ℝ) (i : Fin b) :
    ‖lin A (standard b i)‖ ^ 2 = vecSq (A i) := by
  rw [← Rigidity.sq_vec, lin_apply]
  simp only [standard,EuclideanSpace.basisFun_apply,EuclideanSpace.single,PiLp.ofLp_single]
  rw [Matrix.single_one_vecMul]
  rfl

theorem matrix_energy (A : Matrix (Fin b) (Fin c) ℝ)
    (e : OrthonormalBasis (Fin b) ℝ (Vec b)) :
    matSq A = ∑ i, ‖lin A (e i)‖ ^ 2 := by
  have h := (energy_basis (lin A).toContinuousLinearMap (standard b)).symm.trans
    (energy_basis (lin A).toContinuousLinearMap e)
  change (∑ i, ‖lin A (standard b i)‖ ^ 2) = ∑ i, ‖lin A (e i)‖ ^ 2 at h
  simpa only [lin_sq,matSq] using h

theorem product_pair (A B : Matrix (Fin b) (Fin c) ℝ) (x y : Vec b) :
    x.ofLp ⬝ᵥ ((A * Bᵀ) *ᵥ y.ofLp) = ⟪lin A x,lin B y⟫ := by
  rw [← Matrix.mulVec_mulVec,Matrix.mulVec_transpose, Matrix.dotProduct_mulVec,
    EuclideanSpace.inner_eq_star_dotProduct,star_trivial,lin_apply,lin_apply,dotProduct_comm]

def cross (A B : Matrix (Fin b) (Fin c) ℝ) : Matrix (Fin b) (Fin b) ℝ :=
  A * Bᵀ - B * Aᵀ

theorem cross_pair (A B : Matrix (Fin b) (Fin c) ℝ) (x y : Vec b) :
    x.ofLp ⬝ᵥ (cross A B *ᵥ y.ofLp) =
      ⟪lin A x,lin B y⟫ - ⟪lin B x,lin A y⟫ := by
  rw [cross,Matrix.sub_mulVec,dotProduct_sub,product_pair,product_pair]

theorem cross_skew (A B : Matrix (Fin b) (Fin c) ℝ) : (cross A B)ᵀ = -cross A B := by
  simp [cross]

end TensorFrontiers.TR19.Small
