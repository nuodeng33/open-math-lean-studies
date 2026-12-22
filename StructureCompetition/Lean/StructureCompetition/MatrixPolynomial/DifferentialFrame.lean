module

public import StructureCompetition.MatrixPolynomial.Main
public import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! The real derivative of polynomial evaluation in a fixed eigenbasis. -/
@[expose] public section
namespace StructureCompetition.MatrixPolynomial

open scoped Matrix Matrix.Norms.L2Operator
open Polynomial Filter Topology

variable {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
local notation "Mat" => Matrix (Fin n) (Fin n) 𝕜
local notation "Herm" => (hermitianSubmodule 𝕜 n)
noncomputable section

local instance matrixRealAlgebra : NormedAlgebra ℝ Mat where
  norm_smul_le r B := by
    rw [RCLike.real_smul_eq_coe_smul (K := 𝕜),norm_smul,RCLike.norm_ofReal,Real.norm_eq_abs]

/-- The two-node divided difference, including a repeated node. -/
def spectralSlope (p : ℝ[X]) (x y : ℝ) : ℝ :=
  if x = y then p.derivative.eval x else (p.eval x - p.eval y)/(x-y)

lemma slope_const (a x y : ℝ) : spectralSlope (C a) x y = 0 := by
  simp [spectralSlope]

lemma slope_add (p q : ℝ[X]) (x y : ℝ) :
    spectralSlope (p+q) x y = spectralSlope p x y + spectralSlope q x y := by
  unfold spectralSlope
  split <;> simp only [map_add,eval_add]
  ring

lemma slope_step (p : ℝ[X]) (x y : ℝ) :
    spectralSlope (p*X) x y = p.eval x + spectralSlope p x y * y := by
  unfold spectralSlope
  split
  next he =>
    subst y
    rw [derivative_mul,derivative_X,eval_add,eval_mul,eval_mul,eval_X,eval_one]
    ring
  next he =>
    rw [eval_mul,eval_mul,eval_X,eval_X]
    have hh := sub_ne_zero.mpr he
    field_simp
    ring

def eigenFrame (U : Matrix.unitaryGroup (Fin n) 𝕜) (M : Mat) : Mat :=
  U.valᴴ * M * U.val

variable (U : Matrix.unitaryGroup (Fin n) 𝕜)

lemma frame_add (B C : Mat) :
    eigenFrame U (B+C) = eigenFrame U B + eigenFrame U C := by
  rw [eigenFrame,Matrix.mul_add,Matrix.add_mul]
  rfl

lemma frame_mul (B C : Mat) :
    eigenFrame U (B*C) = eigenFrame U B * eigenFrame U C := by
  have hu : U.val * U.valᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp U.property
  unfold eigenFrame
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc U.val U.valᴴ,hu,Matrix.one_mul]

lemma frame_scalar (c : 𝕜) :
    eigenFrame U (algebraMap 𝕜 Mat c) = Matrix.diagonal (fun _ => c) := by
  have hu : U.valᴴ * U.val = 1 := Matrix.mem_unitaryGroup_iff'.mp U.property
  rw [eigenFrame,Algebra.algebraMap_eq_smul_one,Matrix.mul_smul,Matrix.mul_one,
    Matrix.smul_mul,hu, Matrix.smul_eq_diagonal_mul,Matrix.mul_one]

lemma frame_undo (B : Mat) : eigenFrame U (U.val * B * U.valᴴ) = B := by
  have hu : U.valᴴ * U.val = 1 := Matrix.mem_unitaryGroup_iff'.mp U.property
  unfold eigenFrame
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hu,Matrix.one_mul,Matrix.mul_assoc,hu,Matrix.mul_one]

lemma frame_injective : Function.Injective (eigenFrame U) := by
  have hu : U.val * U.valᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp U.property
  have he (B : Mat) : U.val * eigenFrame U B * U.valᴴ = B := by
    unfold eigenFrame
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hu,Matrix.one_mul,Matrix.mul_assoc,hu,Matrix.mul_one]
  exact Function.LeftInverse.injective (g := fun M => U.val * M * U.valᴴ) he

def polynomialMatrix (p : ℝ[X]) (A : Herm) : Mat :=
  aeval A.val (p.map (algebraMap ℝ 𝕜))

variable {U} {d : Fin n → ℝ}

lemma frame_polynomial {A : hermitianSubmodule 𝕜 n} (he : eigenFrame U A.val = Matrix.diagonal (fun i => (d i:𝕜)))
    (p : ℝ[X]) :
    eigenFrame U (polynomialMatrix p A) = Matrix.diagonal (fun i => RCLike.ofReal (p.eval (d i))) := by
  induction p using Polynomial.induction_on with
  | C a =>
    rw [polynomialMatrix,map_C,aeval_C,frame_scalar]
    simp
  | add p q hp hq =>
    rw [show polynomialMatrix (p+q) A = polynomialMatrix p A + polynomialMatrix q A by
      simp [polynomialMatrix], frame_add,hp,hq,Matrix.diagonal_add]
    simp
  | monomial k a ih =>
    rw [pow_succ,← mul_assoc,show polynomialMatrix (C a * X^k * X) A =
        polynomialMatrix (C a * X^k) A * A.val by simp [polynomialMatrix],
      frame_mul,ih,he,Matrix.diagonal_mul_diagonal]
    simp only [eval_mul,eval_X,RCLike.ofReal_mul]

end

end StructureCompetition.MatrixPolynomial
