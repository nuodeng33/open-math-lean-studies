module

public import ConfluentCompanion

@[expose] public section

/-! The split polynomial coordinates (r,y) in IE28 §2.1 and the exact
ordinary-derivative transport from the genuine scaled node evaluations. -/
open Matrix Polynomial
open scoped BigOperators

namespace IE28
noncomputable section

def joinPolynomial (f r : ℝ[X]) (y : ℝ) : ℝ[X] :=
  r + C ((y-r.eval 1)/f.eval 1) * f

theorem join_at_old {m : ℕ} (x : Fin m → ℝ) (r : ℝ[X]) (y : ℝ) (i : Fin m) :
    (joinPolynomial (nodePolynomial x) r y).eval (x i) = r.eval (x i) := by
  simp [joinPolynomial, nodePolynomial_eval_zero]

theorem join_at_one (f r : ℝ[X]) (y : ℝ) (h : f.eval 1 ≠ 0) :
    (joinPolynomial f r y).eval 1 = y := by
  simp only [joinPolynomial, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
  rw [div_mul_cancel₀ _ h]
  ring

theorem join_derivative (f r : ℝ[X]) (y : ℝ) :
    (joinPolynomial f r y).derivative =
      r.derivative + C ((y-r.eval 1)/f.eval 1) * f.derivative := by
  simp [joinPolynomial]

theorem join_degree {m : ℕ} (x : Fin m → ℝ) {r : ℝ[X]} (hr : r.degree < (m : WithBot ℕ)) (y : ℝ) :
    (joinPolynomial (nodePolynomial x) r y).degree < ((m+1 : ℕ) : WithBot ℕ) := by
  apply lt_of_le_of_lt (b := (m : WithBot ℕ))
  · unfold joinPolynomial
    apply Polynomial.degree_add_le_of_degree_le hr.le
    rw [← Polynomial.smul_eq_C_mul]
    apply (Polynomial.degree_smul_le _ _).trans
    simpa only [nodePolynomial_natDegree,Fintype.card_fin] using (Polynomial.degree_le_natDegree (p := nodePolynomial x))
  · exact WithBot.coe_lt_coe.mpr (Nat.lt_succ_self _)

def splitSamples {m : ℕ} (x : Fin m → ℝ) (r : ℝ[X]) (y : ℝ) : Fin m ⊕ Unit → ℝ :=
  Sum.elim (fun i => r.eval (x i)) (fun _ => y)

def splitStep {m : ℕ} (x : Fin m → ℝ) (P r : ℝ[X]) (t y : ℝ) : ℝ[X] × ℝ :=
  let u := (joinPolynomial (nodePolynomial x) r y).derivative
  ((P*u) %ₘ nodePolynomial x, t*u.eval 1)

theorem splitStep_degree {m : ℕ} (x : Fin m → ℝ) (P r : ℝ[X]) (t y : ℝ) :
    (splitStep x P r t y).1.degree < (m : WithBot ℕ) := by
  exact (Polynomial.degree_modByMonic_lt _ (nodePolynomial_monic x)).trans_le
    (by simpa only [nodePolynomial_natDegree,Fintype.card_fin] using
      (Polynomial.degree_le_natDegree (p := nodePolynomial x)))

theorem splitStep_physical {m : ℕ} (x : Fin m → ℝ) (P r : ℝ[X]) (t y : ℝ)
    (hx : Function.Injective (distantNodes x 1)) (hf : (nodePolynomial x).eval 1 ≠ 0)
    (hr : r.degree < (m : WithBot ℕ)) :
    (diagonal (distantWeights (fun i => P.eval (x i)) t) *
      nodalDerivative (distantNodes x 1)) *ᵥ splitSamples x r y =
    splitSamples x (splitStep x P r t y).1 (splitStep x P r t y).2 := by
  let J := joinPolynomial (nodePolynomial x) r y
  have hs : samples (distantNodes x 1) J = splitSamples x r y := by
    funext i
    cases i with
    | inl i => exact join_at_old x r y i
    | inr i =>
      simpa [samples,distantNodes,splitSamples,J] using join_at_one (nodePolynomial x) r y hf
  rw [← hs, ← Matrix.mulVec_mulVec, nodalDerivative_mulVec_samples _ hx]
  · funext i
    rw [Matrix.mulVec_diagonal]
    cases i with
    | inl i =>
      have H := congrArg (Polynomial.eval (x i))
        (Polynomial.modByMonic_add_div (P * J.derivative) (nodePolynomial x))
      simp only [Polynomial.eval_add, Polynomial.eval_mul, nodePolynomial_eval_zero, zero_mul, add_zero] at H
      exact H.symm
    | inr i => simp [splitSamples, splitStep, samples, distantNodes, distantWeights, J]
  · simpa only [Fintype.card_sum, Fintype.card_fin,Fintype.card_unit] using join_degree x hr y

theorem splitStep_exact_collision {m : ℕ} (P r : ℝ[X]) (t y : ℝ) :
    splitStep (0 : Fin m → ℝ) P r t y =
      let u := r.derivative + C (y-r.eval 1) * (C (m : ℝ) * X^(m-1))
      ((P*u) %ₘ X^m, t*u.eval 1) := by
  have H : nodePolynomial (0 : Fin m → ℝ) = X ^ m := by simp [nodePolynomial]
  simp [splitStep,H,join_derivative,Polynomial.derivative_X_pow]

#print axioms IE28.splitStep_physical
#print axioms IE28.splitStep_exact_collision

end
end IE28
