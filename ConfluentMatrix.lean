module

public import NodeScaling

@[expose] public section

/-! A finite matrix for the split polynomial operator of §2.1. The matrix
is defined even when all old nodes coalesce. Away from confluence it is
genuinely similar to the original weighted nodal differentiation matrix. -/
open Matrix Polynomial
open scoped BigOperators

namespace IE28
noncomputable section

def coeffPolynomial {m : ℕ} (p : Fin m → ℝ) : ℝ[X] :=
  ∑ k : Fin m, monomial k.val (p k)

def companionPolynomial {m : ℕ} (x p : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  ∑ k : Fin m, p k • nodeCompanion x ^ k.val

theorem companionPolynomial_transport {m : ℕ} (x p : Fin m → ℝ) :
    vandermonde x * companionPolynomial x p =
      diagonal (fun i => (coeffPolynomial p).eval (x i)) * vandermonde x := by
  unfold companionPolynomial
  rw [Finset.mul_sum]
  ext i j : 1
  simp only [Matrix.sum_apply, Matrix.mul_smul, nodeCompanion_pow_transport, Matrix.diagonal_mul,
    Matrix.smul_apply, smul_eq_mul, coeffPolynomial, Polynomial.eval_finsetSum, Polynomial.eval_monomial]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  rw [Matrix.diagonal_pow, Matrix.diagonal_mul]
  exact (mul_assoc _ _ _).symm

def splitBasisOld {m : ℕ} (j : Fin m ⊕ Unit) : ℝ[X] :=
  Sum.elim (fun j : Fin m => X ^ j.val) (fun _ => 0) j

def splitBasisLast {m : ℕ} (j : Fin m ⊕ Unit) : ℝ := Sum.elim (fun _ => 0) (fun _ => 1) j

def splitJet {m : ℕ} (x : Fin m → ℝ) (j : Fin m ⊕ Unit) : ℝ[X] :=
  (joinPolynomial (nodePolynomial x) (splitBasisOld j) (splitBasisLast j)).derivative

def splitRect {m : ℕ} (x : Fin m → ℝ) : Matrix (Fin m) (Fin m ⊕ Unit) ℝ :=
  fun i j => (splitJet x j).coeff i.val

def splitChartMatrix {m : ℕ} (x p : Fin m → ℝ) (t : ℝ) :
    Matrix (Fin m ⊕ Unit) (Fin m ⊕ Unit) ℝ :=
  fun i j => Sum.elim (fun i => (companionPolynomial x p * splitRect x) i j)
    (fun _ => t * ∑ k : Fin m, splitRect x k j) i

def splitConjugator {m : ℕ} (x : Fin m → ℝ) : Matrix (Fin m ⊕ Unit) (Fin m ⊕ Unit) ℝ :=
  fromBlocks (vandermonde x) 0 0 1

theorem splitBasisOld_degree {m : ℕ} (j : Fin m ⊕ Unit) :
    (splitBasisOld j).degree < (m : WithBot ℕ) := by
  cases j with
  | inl j =>
    change ((X : ℝ[X])^j.val).degree < _
    rw [Polynomial.degree_X_pow]
    exact WithBot.coe_lt_coe.mpr j.isLt
  | inr j => exact WithBot.bot_lt_coe _

theorem splitJet_degree {m : ℕ} (x : Fin m → ℝ) (j : Fin m ⊕ Unit) :
    (splitJet x j).degree < (m : WithBot ℕ) := by
  let q := joinPolynomial (nodePolynomial x) (splitBasisOld j) (splitBasisLast j)
  change q.derivative.degree < _
  by_cases hq : q = 0
  · rw [hq, Polynomial.derivative_zero, Polynomial.degree_zero]
    exact WithBot.bot_lt_coe _
  · have hh : q.natDegree < m+1 := (Polynomial.natDegree_lt_iff_degree_lt hq).mpr
      (join_degree x (splitBasisOld_degree j) _)
    exact (Polynomial.degree_derivative_lt hq).trans_le
      (Polynomial.degree_le_natDegree.trans (WithBot.coe_le_coe.mpr (Nat.le_of_lt_succ hh)))

theorem splitJet_eval {m : ℕ} (x : Fin m → ℝ) (j : Fin m ⊕ Unit) (s : ℝ) :
    (splitJet x j).eval s = ∑ k : Fin m, splitRect x k j * s ^ k.val := by
  by_cases hz : splitJet x j = 0
  · simp [splitRect,hz]
  · have hm := (Polynomial.natDegree_lt_iff_degree_lt hz).mpr (splitJet_degree x j)
    rw [Polynomial.eval_eq_sum_range' hm]
    change _ = ∑ k : Fin m, (fun l : ℕ => (splitJet x j).coeff l * s ^ l) k.val
    rw [Fin.sum_univ_eq_sum_range (fun l : ℕ => (splitJet x j).coeff l * s ^ l) m]

theorem splitConjugator_column {m : ℕ} (x : Fin m → ℝ) (j : Fin m ⊕ Unit) :
    (fun i => splitConjugator x i j) = splitSamples x (splitBasisOld j) (splitBasisLast j) := by
  funext i
  cases i <;> cases j <;>
    simp [splitConjugator, splitSamples, splitBasisOld, splitBasisLast, Matrix.vandermonde_apply]

theorem splitChartMatrix_transport {m : ℕ} (x p : Fin m → ℝ) (t : ℝ)
    (hx : Function.Injective (distantNodes x 1)) (hf : (nodePolynomial x).eval 1 ≠ 0) :
    (diagonal (distantWeights (fun i => (coeffPolynomial p).eval (x i)) t) *
       nodalDerivative (distantNodes x 1)) * splitConjugator x =
    splitConjugator x * splitChartMatrix x p t := by
  let A := diagonal (distantWeights (fun i => (coeffPolynomial p).eval (x i)) t) *
       nodalDerivative (distantNodes x 1)
  ext i j : 1
  have H := congrFun (splitStep_physical x (coeffPolynomial p) (splitBasisOld j) t
    (splitBasisLast j) hx hf (splitBasisOld_degree j)) i
  change (A *ᵥ (splitSamples x (splitBasisOld j) (splitBasisLast j))) i = _ at H
  rw [← splitConjugator_column] at H
  change (A * splitConjugator x) i j = _ at H
  rw [H]
  cases i with
  | inl i =>
    let P := coeffPolynomial p
    have hh := congrArg (Polynomial.eval (x i))
      (Polynomial.modByMonic_add_div (P * splitJet x j) (nodePolynomial x))
    simp only [Polynomial.eval_add, Polynomial.eval_mul, nodePolynomial_eval_zero,
      zero_mul, add_zero] at hh
    change ((P * splitJet x j) %ₘ nodePolynomial x).eval (x i) = _
    rw [hh, Matrix.mul_apply, Fintype.sum_sum_type]
    simp only [splitConjugator, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, splitChartMatrix, Sum.elim_inl]
    change P.eval (x i) * (splitJet x j).eval (x i) =
      (vandermonde x * (companionPolynomial x p * splitRect x)) i j
    rw [← Matrix.mul_assoc, companionPolynomial_transport, Matrix.mul_assoc, Matrix.diagonal_mul]
    congr 1
    rw [splitJet_eval, Matrix.mul_apply]
    simp [Matrix.vandermonde_apply,mul_comm]
  | inr i =>
    change t*(splitJet x j).eval 1 = _
    rw [splitJet_eval, Matrix.mul_apply, Fintype.sum_sum_type]
    simp [splitConjugator,splitChartMatrix]

theorem splitChartMatrix_charpoly {m : ℕ} (x p : Fin m → ℝ) (t : ℝ)
    (hx : Function.Injective (distantNodes x 1)) (hf : (nodePolynomial x).eval 1 ≠ 0) :
    (splitChartMatrix x p t).charpoly =
      (diagonal (distantWeights (fun i => (coeffPolynomial p).eval (x i)) t) *
       nodalDerivative (distantNodes x 1)).charpoly := by
  let A := diagonal (distantWeights (fun i => (coeffPolynomial p).eval (x i)) t) *
      nodalDerivative (distantNodes x 1)
  let B := splitChartMatrix x p t
  let V := splitConjugator x
  have hv : V.det ≠ 0 := by
    change (fromBlocks (vandermonde x) 0 0 (1 : Matrix Unit Unit ℝ)).det ≠ 0
    rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one]
    apply Matrix.det_vandermonde_ne_zero_iff.mpr
    intro i j h
    exact Sum.inl.inj (hx (a₁ := Sum.inl i) (a₂ := Sum.inl j) h)
  have hU : IsUnit V := (Matrix.isUnit_iff_isUnit_det V).mpr (isUnit_iff_ne_zero.mpr hv)
  have H : A * V = V * B := splitChartMatrix_transport x p t hx hf
  have hr : A = V * B * V⁻¹ := by
    rw [← H, Matrix.mul_nonsing_inv_cancel_right _ _ (isUnit_iff_ne_zero.mpr hv)]
  change B.charpoly = A.charpoly
  rw [hr, ← hU.unit_spec]
  exact (Matrix.charpoly_units_conj hU.unit B).symm

theorem weighted_nodal_charpoly {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c w : ι → ℝ) (hc : Function.Injective c) :
    (diagonal w * nodalDerivative c).charpoly = (diagonal w * ordinaryL c).charpoly := by
  let S := IE28.realDiagUnit (baryDenom c) (baryDenom_ne c hc)
  have Hs : nodalDerivative c =
      (↑S : Matrix ι ι ℝ) * ordinaryL c * (↑S⁻¹ : Matrix ι ι ℝ) :=
    nodalDerivative_diagonal_similarity c hc
  have hc' : diagonal w * (↑S : Matrix ι ι ℝ) = (↑S : Matrix ι ι ℝ) * diagonal w := by
    change diagonal w * diagonal (baryDenom c) = diagonal (baryDenom c) * diagonal w
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1
    exact funext (fun i => mul_comm _ _)
  rw [Hs, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hc', Matrix.mul_assoc (↑S : Matrix ι ι ℝ),
    Matrix.coe_units_inv S]
  exact Matrix.charpoly_units_conj S (diagonal w * ordinaryL c)

theorem plusCoefficient_eq_of_charpoly {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℝ} (h : A.charpoly = B.charpoly) (j : ℕ) :
    plusCoefficient A j = plusCoefficient B j := by
  have F (Q : Matrix ι ι ℝ) :
      plusCoefficient Q j = (-1 : ℝ)^j * Q.charpolyRev.coeff j := by
    have H : plusCoefficient Q j = (-Q).charpolyRev.coeff j := by
      unfold plusCoefficient
      have hh : (-Q).map (C : ℝ →+* ℝ[X]) = -(Q.map C) := by
        ext i k : 1
        simp [Matrix.map_apply]
      rw [Matrix.charpolyRev, hh, smul_neg, sub_neg_eq_add]
      rfl
    rw [H, ← neg_one_smul ℝ Q, coeff_rev_smul, mul_comm]
  rw [F,F, ← Matrix.reverse_charpoly, ← Matrix.reverse_charpoly,h]

theorem splitChart_physical_coefficient {m : ℕ} (c p : Fin m → ℝ)
    (hc : Function.Injective c) (t e : ℝ) (ht : t ≠ 0)
    (hg : ∀ i, 1-t*c i ≠ 0) (j : ℕ) :
    plusCoefficient
        (diagonal (distantWeights (fun i => (coeffPolynomial p).eval (t*c i)) e) *
          ordinaryL (distantNodes c t)) j =
      t^j * plusCoefficient (splitChartMatrix (fun i => t*c i) p e) j := by
  let x := fun i => t*c i
  have hx : Function.Injective x := fun _ _ h => hc (mul_left_cancel₀ ht h)
  have hg' (i : Fin m) : 1-(1:ℝ)*x i ≠ 0 := by simpa only [one_mul] using hg i
  have hnx : Function.Injective (distantNodes x 1) := distantNodes_injective x hx one_ne_zero hg'
  have hp : (nodePolynomial x).eval 1 ≠ 0 := by
    simp only [nodePolynomial, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => hg i)
  have H := splitChartMatrix_charpoly x p e hnx hp
  rw [weighted_nodal_charpoly _ _ hnx] at H
  rw [ordinary_scaled_distant_coefficient c _ e t ht]
  congr 1
  exact plusCoefficient_eq_of_charpoly H.symm j

#print axioms IE28.splitChartMatrix_transport
#print axioms IE28.splitChartMatrix_charpoly
#print axioms IE28.splitChart_physical_coefficient

end
end IE28
