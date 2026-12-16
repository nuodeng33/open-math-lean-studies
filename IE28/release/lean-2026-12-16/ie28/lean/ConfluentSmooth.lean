import ConfluentMatrix

/-! Genuine analytic extension of the finite split chart through epsilon=0.
All denominators are from the node polynomial at 1 and equal 1 at the
central point; no claim yet about the implicit p(t) triangle pivots. -/
open Matrix Polynomial
open scoped BigOperators ContDiff

namespace IE28
noncomputable section

abbrev ConfluentParams (m : ℕ) := ℝ × (Fin m → ℝ) × ℝ

def confluentNodes {m : ℕ} (c : Fin m → ℝ) (z : ConfluentParams m) : Fin m → ℝ :=
  fun i => z.1*c i

def confluentMatrix {m : ℕ} (c : Fin m → ℝ) (z : ConfluentParams m) :
    Matrix (Fin m ⊕ Unit) (Fin m ⊕ Unit) ℝ :=
  splitChartMatrix (confluentNodes c z) z.2.1 z.2.2

open private IE28.local_prod_coeff from FarImplicit in
private theorem local_nodeCoeff {m : ℕ} (c : Fin m → ℝ) (z₀ : ConfluentParams m) (j : ℕ) :
    ContDiffAt ℝ ω (fun z => (nodePolynomial (confluentNodes c z)).coeff j) z₀ := by
  unfold nodePolynomial confluentNodes
  apply IE28.local_prod_coeff
  intro i _ j
  simp only [Polynomial.coeff_sub]
  apply contDiffAt_const.sub
  by_cases hj : j = 0
  · simpa only [Polynomial.coeff_C, if_pos hj] using
      (contDiff_fst.contDiffAt.mul contDiffAt_const :
        ContDiffAt ℝ ω (fun z : ConfluentParams m => z.1*c i) z₀)
  · simp only [Polynomial.coeff_C, if_neg hj]
    exact contDiffAt_const

private theorem local_oldEval {m : ℕ} (c : Fin m → ℝ) (z₀ : ConfluentParams m) :
    ContDiffAt ℝ ω (fun z => (nodePolynomial (confluentNodes c z)).eval 1) z₀ := by
  simp only [nodePolynomial, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  apply contDiffAt_prod
  intro i _
  exact contDiffAt_const.sub (contDiff_fst.contDiffAt.mul contDiffAt_const)

private theorem local_companion {m : ℕ} (c : Fin m → ℝ) (z₀ : ConfluentParams m) (i j : Fin m) :
    ContDiffAt ℝ ω (fun z => nodeCompanion (confluentNodes c z) i j) z₀ := by
  unfold nodeCompanion
  by_cases h : j.val+1 < m
  · simp only [if_pos h]
    exact contDiffAt_const
  · simp only [if_neg h]
    exact (local_nodeCoeff c z₀ i.val).neg

private theorem local_companionPow {m : ℕ} (c : Fin m → ℝ) (z₀ : ConfluentParams m)
    (q : ℕ) (i j : Fin m) :
    ContDiffAt ℝ ω (fun z => (nodeCompanion (confluentNodes c z)^q) i j) z₀ := by
  induction q generalizing i j with
  | zero =>
    simp only [pow_zero]
    exact contDiffAt_const
  | succ q ih =>
    simp only [pow_succ, Matrix.mul_apply]
    apply ContDiffAt.sum
    intro a _
    exact (ih i a).mul (local_companion c z₀ a j)

private theorem local_companionPoly {m : ℕ} (c : Fin m → ℝ) (z₀ : ConfluentParams m) (i j : Fin m) :
    ContDiffAt ℝ ω (fun z => companionPolynomial (confluentNodes c z) z.2.1 i j) z₀ := by
  simp only [companionPolynomial, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  apply ContDiffAt.sum
  intro k _
  exact ((contDiff_apply ℝ ℝ k).comp (contDiff_fst.comp contDiff_snd)).contDiffAt.mul
    (local_companionPow c z₀ k.val i j)

private theorem local_splitRect {m : ℕ} (c a : Fin m → ℝ) (t : ℝ)
    (i : Fin m) (j : Fin m ⊕ Unit) :
    ContDiffAt ℝ ω (fun z => splitRect (confluentNodes c z) i j) ((0,a,t) : ConfluentParams m) := by
  simp only [splitRect, splitJet, join_derivative, Polynomial.coeff_add, Polynomial.coeff_C_mul,
    Polynomial.coeff_derivative]
  apply contDiffAt_const.add
  apply ContDiffAt.mul
  · refine contDiffAt_const.div (local_oldEval c _) ?_
    simp [confluentNodes, nodePolynomial]
  · exact (local_nodeCoeff c _ (i.val+1)).mul contDiffAt_const

theorem local_confluentMatrix {m : ℕ} (c a : Fin m → ℝ) (t : ℝ) (i j : Fin m ⊕ Unit) :
    ContDiffAt ℝ ω (fun z => confluentMatrix c z i j) ((0,a,t) : ConfluentParams m) := by
  cases i with
  | inl i =>
    simp only [confluentMatrix, splitChartMatrix, Sum.elim_inl, Matrix.mul_apply]
    apply ContDiffAt.sum
    intro k _
    exact (local_companionPoly c _ i k).mul (local_splitRect c a t k j)
  | inr i =>
    simp only [confluentMatrix, splitChartMatrix, Sum.elim_inr]
    apply (contDiff_snd.comp contDiff_snd).contDiffAt.mul
    apply ContDiffAt.sum
    intro k _
    exact local_splitRect c a t k j

theorem local_confluentCoefficient {m : ℕ} (c a : Fin m → ℝ) (t : ℝ) (j : ℕ) :
    ContDiffAt ℝ ω (fun z => plusCoefficient (confluentMatrix c z) j)
      ((0,a,t) : ConfluentParams m) :=
  IE28.local_plusCoefficient (confluentMatrix c) _ (local_confluentMatrix c a t) j

theorem splitJet_zero_old {m : ℕ} (j : Fin m) :
    splitJet (0 : Fin m → ℝ) (Sum.inl j) =
      C (j.val : ℝ) * X^(j.val-1) - C (m : ℝ) * X^(m-1) := by
  have H : nodePolynomial (0 : Fin m → ℝ) = X ^ m := by simp [nodePolynomial]
  simp [splitJet,join_derivative,H,splitBasisOld,splitBasisLast,Polynomial.derivative_X_pow,sub_eq_add_neg]

theorem splitJet_zero_last {m : ℕ} (j : Unit) :
    splitJet (0 : Fin m → ℝ) (Sum.inr j) = C (m : ℝ) * X^(m-1) := by
  have H : nodePolynomial (0 : Fin m → ℝ) = X ^ m := by simp [nodePolynomial]
  simp [splitJet,join_derivative,H,splitBasisOld,splitBasisLast,Polynomial.derivative_X_pow]

#print axioms IE28.local_confluentCoefficient
#print axioms IE28.splitJet_zero_old
#print axioms IE28.splitJet_zero_last

end
end IE28
