module

public import FarResidual

@[expose] public section

/-! The polynomial-coordinate multiplication operator in §2.1 is an
actual companion multiplication matrix, even when the scaled nodes coalesce. -/
open Matrix Polynomial
open scoped BigOperators ContDiff

namespace IE28
noncomputable section

theorem nodePolynomial_monic {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    (nodePolynomial x).Monic := by
  unfold nodePolynomial
  exact Polynomial.monic_prod_of_monic _ _ (fun i _ => Polynomial.monic_X_sub_C _)

theorem nodePolynomial_natDegree {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    (nodePolynomial x).natDegree = Fintype.card ι := by
  unfold nodePolynomial
  rw [Polynomial.natDegree_prod_of_monic _ _ (fun i _ => Polynomial.monic_X_sub_C (x i))]
  simp

theorem nodePolynomial_eval_zero {ι : Type*} [Fintype ι] (x : ι → ℝ) (i : ι) :
    (nodePolynomial x).eval (x i) = 0 := by
  classical
  rw [nodePolynomial, Polynomial.eval_prod]
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  simp

/-- Multiplication by X followed by monic reduction to the first m coefficients. -/
def nodeCompanion {m : ℕ} (x : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  fun i j => if j.val+1 < m then (if i.val = j.val+1 then 1 else 0)
    else -(nodePolynomial x).coeff i.val

theorem nodeCompanion_transport {m : ℕ} (x : Fin m → ℝ) :
    vandermonde x * nodeCompanion x = diagonal x * vandermonde x := by
  ext i j : 1
  rw [Matrix.diagonal_mul]
  simp only [Matrix.mul_apply, Matrix.vandermonde_apply]
  by_cases hj : j.val+1 < m
  · let k : Fin m := ⟨j.val+1,hj⟩
    rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ k)]
    · simp only [nodeCompanion, if_pos hj, show k.val = j.val+1 from rfl, ↓reduceIte, mul_one]
      rw [pow_succ, mul_comm]
    · intro a _ ha
      have hn : a.val ≠ j.val+1 := fun h => ha (Fin.ext h)
      simp [nodeCompanion,hj,hn]
  · have hJ : j.val+1 = m := by have := j.isLt; omega
    have H := nodePolynomial_eval_zero x i
    have htop : (nodePolynomial x).coeff m = 1 := by
      have := (nodePolynomial_monic x).coeff_natDegree
      simpa [nodePolynomial_natDegree] using this
    rw [Polynomial.eval_eq_sum_range, nodePolynomial_natDegree, Fintype.card_fin,
      Finset.sum_range_succ, htop, one_mul] at H
    simp only [nodeCompanion, if_neg hj, mul_neg, Finset.sum_neg_distrib]
    have H' : (∑ a : Fin m, x i ^ a.val * (nodePolynomial x).coeff a.val) +
        x i ^ m = 0 := by
      change (∑ a : Fin m, (fun k : ℕ => x i ^ k * (nodePolynomial x).coeff k) a.val) +
        x i ^ m = 0
      rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => x i ^ k * (nodePolynomial x).coeff k) m]
      simpa only [mul_comm] using H
    have hpow : x i * x i ^ j.val = x i ^ m := by
      calc
        _ = x i ^ (j.val+1) := by rw [pow_succ, mul_comm]
        _ = _ := congrArg (fun v : ℕ => x i ^ v) hJ
    rw [hpow]
    linarith only [H']

theorem nodeCompanion_zero {m : ℕ} :
    nodeCompanion (0 : Fin m → ℝ) = fun i j => if i.val = j.val+1 then 1 else 0 := by
  have H : nodePolynomial (0 : Fin m → ℝ) = X ^ m := by
    simp [nodePolynomial]
  ext i j : 1
  by_cases hj : j.val+1 < m
  · simp [nodeCompanion,hj]
  · have hi : i.val ≠ m := Nat.ne_of_lt i.isLt
    have hj' : i.val ≠ j.val+1 := by have := i.isLt; omega
    simp [nodeCompanion,hj,H,Polynomial.coeff_X_pow,hi,hj']

theorem nodeCompanion_pow_transport {m : ℕ} (x : Fin m → ℝ) (j : ℕ) :
    vandermonde x * nodeCompanion x ^ j = diagonal x ^ j * vandermonde x := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, nodeCompanion_transport, ← Matrix.mul_assoc, pow_succ]

#print axioms IE28.nodeCompanion_transport
#print axioms IE28.nodeCompanion_zero

end
end IE28
