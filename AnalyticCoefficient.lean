module

public import TraceVariation
public import Mathlib.Analysis.Calculus.Deriv.Polynomial

@[expose] public section

/-! Actual ordinary real directional derivatives of the spectral
coefficient functions. IE28 §2 uses these in the normalized chart. -/
open Matrix Polynomial
open scoped BigOperators

namespace IE28
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def coefficientLine (P : ℝ[X][X]) (j : ℕ) : ℝ[X] :=
  P.sum (fun k a => Polynomial.monomial k (a.coeff j))

private theorem coefficientLine_add (P Q : ℝ[X][X]) (j : ℕ) :
    coefficientLine (P + Q) j = coefficientLine P j + coefficientLine Q j := by
  unfold coefficientLine
  apply Polynomial.sum_add_index
  · simp
  · simp only [Polynomial.coeff_add, map_add, implies_true]

private theorem coefficientLine_monomial (a : ℝ[X]) (k j : ℕ) :
    coefficientLine (monomial k a : ℝ[X][X]) j = monomial k (a.coeff j) := by
  unfold coefficientLine
  rw [Polynomial.sum_monomial_index]
  simp

theorem coefficientLine_coeff (P : ℝ[X][X]) (j q : ℕ) :
    (coefficientLine P j).coeff q = (P.coeff q).coeff j := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => simp only [coefficientLine_add, Polynomial.coeff_add, hP, hQ]
  | monomial k a =>
    rw [coefficientLine_monomial, Polynomial.coeff_monomial, Polynomial.coeff_monomial]
    by_cases h : k = q <;> simp [Finsupp.single_apply, h, eq_comm]

theorem coefficientLine_eval (P : ℝ[X][X]) (j : ℕ) (t : ℝ) :
    (coefficientLine P j).eval t = (P.eval (C t)).coeff j := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => simp only [coefficientLine_add, Polynomial.eval_add, Polynomial.coeff_add, hP, hQ]
  | monomial k a =>
    rw [coefficientLine_monomial, Polynomial.eval_monomial, Polynomial.eval_monomial,
      ← map_pow, mul_comm a, Polynomial.coeff_C_mul, mul_comm]

/-- e_j(A) with the paper's positive sign in the det(I+uA) pencil. -/
def plusCoefficient (A : Matrix ι ι ℝ) (j : ℕ) : ℝ :=
  (det (1 + (X : ℝ[X]) • polyLift A)).coeff j

private def directionPencil (A V : Matrix ι ι ℝ) : ℝ[X][X] :=
  det (polyLift (1 + (X : ℝ[X]) • polyLift A) +
    (X : ℝ[X][X]) • polyLift ((X : ℝ[X]) • polyLift (V * A)))

private theorem directionPencil_eval (A V : Matrix ι ι ℝ) (s : ℝ) :
    (directionPencil A V).eval (C s) =
      det (1 + (X : ℝ[X]) • polyLift ((1 + s • V) * A)) := by
  let F : ℝ[X][X] →+* ℝ[X] := evalRingHom (C s)
  change F (directionPencil A V) = _
  rw [directionPencil, RingHom.map_det]
  congr 1
  rw [Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul]
  ext i j : 1
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, map_add, map_mul, polyLift,
    RingHom.mapMatrix_apply, F, coe_evalRingHom, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X, Matrix.map_apply]
  have HH : V.map C * A.map C = (V*A).map C :=
    ((C : ℝ →+* ℝ[X]).mapMatrix.map_mul V A).symm
  rw [HH, Matrix.map_apply]
  ring

theorem plusCoefficient_directional (L V : Matrix ι ι ℝ) (j : ℕ) :
    HasDerivAt (fun s : ℝ => plusCoefficient ((1 + s • V) * L) j)
      ((traceVariation L V).coeff j) 0 := by
  let Q := coefficientLine (directionPencil L V) j
  have h := Q.hasDerivAt (0 : ℝ)
  have hQ (s : ℝ) : Q.eval s = plusCoefficient ((1 + s • V) * L) j := by
    change (coefficientLine (directionPencil L V) j).eval s = _
    rw [coefficientLine_eval, directionPencil_eval]
    rfl
  have hD : Q.derivative.eval 0 = (traceVariation L V).coeff j := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative]
    simp only [zero_add, Nat.cast_zero, mul_one, Q, coefficientLine_coeff]
    rfl
  simp_rw [hQ, hD] at h
  exact h

theorem ordinary_normalized_directional {n : ℕ} (c w : Fin (n+1) → ℝ)
    (hc : Function.Injective c) {q : ℕ} (hq : q < n+1) :
    HasDerivAt (fun s : ℝ =>
      plusCoefficient (diagonal (fun i => 1+s*w i) * ordinaryL c) (q+1))
      ((-1 : ℝ)^q * trace (diagonal w * ordinaryL c ^ (q+1))) 0 := by
  have H := plusCoefficient_directional (ordinaryL c) (diagonal w) (q+1)
  rw [ordinary_coefficient_variation c w hc hq] at H
  convert H using 2 with s
  rw [← Matrix.diagonal_one, ← Matrix.diagonal_smul, ← Matrix.diagonal_add]
  rfl

#print axioms IE28.plusCoefficient_directional
#print axioms IE28.ordinary_normalized_directional

end
end IE28
