module

public import ConfluentSmooth

@[expose] public section

/-! Exact Hessenberg support at confluence, before evaluation of the
characteristic-coefficient pivots. -/
open Matrix Polynomial
open scoped BigOperators

namespace IE28
noncomputable section

theorem nodeCompanion_zero_power {m : ℕ} (k : ℕ) (i j : Fin m) :
    (nodeCompanion (0 : Fin m → ℝ)^k) i j = if i.val = j.val+k then 1 else 0 := by
  induction k generalizing i j with
  | zero =>
    rw [pow_zero, add_zero, Matrix.one_apply]
    simp only [Fin.ext_iff]
  | succ k ih =>
    rw [pow_succ', Matrix.mul_apply]
    have H (a : Fin m) : nodeCompanion (0 : Fin m → ℝ) i a =
        if i.val = a.val+1 then 1 else 0 := congrFun (congrFun nodeCompanion_zero i) a
    simp only [H]
    by_cases hi : i.val = 0
    · rw [if_neg (by omega)]
      apply Finset.sum_eq_zero
      intro a _
      rw [if_neg (by omega), zero_mul]
    · let a : Fin m := ⟨i.val-1, by have := i.isLt; omega⟩
      rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ a)]
      · have ha : i.val = a.val+1 := by dsimp [a]; omega
        rw [if_pos ha, one_mul, ih a j]
        split_ifs <;> dsimp [a] at * <;> omega
      · intro b _ hb
        have hh : i.val ≠ b.val+1 := by
          intro he
          exact hb (Fin.ext (show b.val = a.val by dsimp [a]; omega))
        rw [if_neg hh, zero_mul]

theorem companionPolynomial_zero_apply {m : ℕ} (p : Fin m → ℝ) (i j : Fin m) :
    companionPolynomial (0 : Fin m → ℝ) p i j =
      ∑ k : Fin m, if i.val = j.val+k.val then p k else 0 := by
  simp only [companionPolynomial, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    nodeCompanion_zero_power]
  apply Finset.sum_congr rfl
  intro a _
  split <;> simp_all

theorem companionPolynomial_zero_lt {m : ℕ} (p : Fin m → ℝ) {i j : Fin m}
    (h : i < j) : companionPolynomial (0 : Fin m → ℝ) p i j = 0 := by
  rw [companionPolynomial_zero_apply]
  apply Finset.sum_eq_zero
  intro k _
  exact if_neg (fun h' => (not_le_of_gt h) (show j.val ≤ i.val by omega))

theorem companionPolynomial_zero_diag {n : ℕ} (p : Fin (n+1) → ℝ) (i : Fin (n+1)) :
    companionPolynomial (0 : Fin (n+1) → ℝ) p i i = p 0 := by
  rw [companionPolynomial_zero_apply, Finset.sum_eq_single_of_mem 0 (Finset.mem_univ 0)]
  · simp
  · intro k _ hk
    apply if_neg
    intro h
    have h' : k.val = 0 := by omega
    exact hk (Fin.ext h')

def finPredStay {m : ℕ} (j : Fin m) : Fin m := ⟨j.val-1, by have := j.isLt; omega⟩

private theorem zero_rect_old_coeff {n : ℕ} (i j : Fin (n+1)) :
    splitRect (0 : Fin (n+1) → ℝ) i (Sum.inl j) =
      (if i = finPredStay j then (j.val : ℝ) else 0) -
      (if i = Fin.last n then (n+1 : ℝ) else 0) := by
  unfold splitRect
  rw [splitJet_zero_old, Polynomial.coeff_sub, Polynomial.coeff_C_mul_X_pow,
    Polynomial.coeff_C_mul_X_pow]
  simp [finPredStay, Fin.ext_iff]

private theorem zero_rect_last_coeff {n : ℕ} (i : Fin (n+1)) (j : Unit) :
    splitRect (0 : Fin (n+1) → ℝ) i (Sum.inr j) =
      if i = Fin.last n then (n+1 : ℝ) else 0 := by
  unfold splitRect
  rw [splitJet_zero_last, Polynomial.coeff_C_mul_X_pow]
  simp [Fin.ext_iff]

theorem col_mul_single {A : Type*} {n : ℕ} (M : Matrix A (Fin (n+1)) ℝ) (i : A)
    (j : Fin (n+1)) (z : ℝ) :
    (∑ k, M i k * (if k = j then z else 0)) = M i j * z := by
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
  · simp
  · intro k _ hk
    simp [hk]

theorem splitChartMatrix_zero_old_old {n : ℕ} (p : Fin (n+1) → ℝ) (t : ℝ)
    (i j : Fin (n+1)) :
    splitChartMatrix (0 : Fin (n+1) → ℝ) p t (Sum.inl i) (Sum.inl j) =
      companionPolynomial 0 p i (finPredStay j) * j.val -
      companionPolynomial 0 p i (Fin.last n) * (n+1) := by
  simp only [splitChartMatrix, Sum.elim_inl, Matrix.mul_apply, zero_rect_old_coeff,
    mul_sub, Finset.sum_sub_distrib, col_mul_single]

theorem splitChartMatrix_zero_old_last {n : ℕ} (p : Fin (n+1) → ℝ) (t : ℝ)
    (i : Fin (n+1)) (j : Unit) :
    splitChartMatrix (0 : Fin (n+1) → ℝ) p t (Sum.inl i) (Sum.inr j) =
      companionPolynomial 0 p i (Fin.last n) * (n+1) := by
  simp only [splitChartMatrix, Sum.elim_inl, Matrix.mul_apply, zero_rect_last_coeff,col_mul_single]

theorem splitChartMatrix_zero_hessenberg {n : ℕ} (p : Fin (n+1) → ℝ) (t : ℝ)
    (i j : Fin (n+1)) (h : i.val+1 < j.val) :
    splitChartMatrix (0 : Fin (n+1) → ℝ) p t (Sum.inl i) (Sum.inl j) = 0 := by
  have h₁ : i < finPredStay j := by change i.val < j.val-1; omega
  have h₂ : i < Fin.last n := by
    change i.val < n
    have := j.isLt
    omega
  rw [splitChartMatrix_zero_old_old, companionPolynomial_zero_lt p h₁,
    companionPolynomial_zero_lt p h₂, zero_mul, zero_mul, sub_self]

theorem splitChartMatrix_zero_superdiag {n : ℕ} (p : Fin (n+1) → ℝ) (t : ℝ)
    (i j : Fin (n+1)) (h : i.val+1 = j.val) :
    splitChartMatrix (0 : Fin (n+1) → ℝ) p t (Sum.inl i) (Sum.inl j) = p 0 * j.val := by
  have h₁ : finPredStay j = i := Fin.ext (by dsimp [finPredStay]; omega)
  have h₂ : i < Fin.last n := by
    change i.val < n
    have := j.isLt
    omega
  rw [splitChartMatrix_zero_old_old,h₁,companionPolynomial_zero_diag,
    companionPolynomial_zero_lt p h₂,zero_mul,sub_zero]

#print axioms IE28.splitChartMatrix_zero_hessenberg
#print axioms IE28.splitChartMatrix_zero_superdiag
#print axioms IE28.splitChartMatrix_zero_old_last

end
end IE28
