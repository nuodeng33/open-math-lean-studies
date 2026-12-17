module

public import CollocationInverse

@[expose] public section

/-! Exact change of coordinates from physical nodal integration to the
logarithmic-derivative matrix appearing in IE-28. -/
open Matrix Polynomial
open scoped BigOperators

namespace IE28
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def baryDenom (c : ι → ℝ) (i : ι) : ℝ :=
  ∏ j ∈ (Finset.univ : Finset ι).erase i, (c i - c j)

theorem baryDenom_ne (c : ι → ℝ) (hc : Function.Injective c) (i : ι) :
    baryDenom c i ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro j hj
  exact sub_ne_zero.mpr (fun h => (Finset.mem_erase.mp hj).1 (hc h).symm)

private theorem derivative_finset_prod_real {α : Type*} [DecidableEq α]
    (s : Finset α) (f : α → ℝ[X]) :
    (∏ j ∈ s, f j).derivative =
      ∑ r ∈ s, (∏ k ∈ s.erase r, f k) * (f r).derivative := by
  simp only [Finset.prod_eq_multiset_prod, Finset.sum_eq_multiset_sum,
    Polynomial.derivative_prod, Finset.erase_val]

theorem lagrange_derivative_eval (c : ι → ℝ) (i j : ι) :
    (Lagrange.basis Finset.univ c j).derivative.eval (c i) =
      ∑ r ∈ (Finset.univ : Finset ι).erase j,
        (∏ k ∈ ((Finset.univ : Finset ι).erase j).erase r,
          (c i - c k) / (c j - c k)) * (c j - c r)⁻¹ := by
  rw [Lagrange.basis, derivative_finset_prod_real, Polynomial.eval_finsetSum]
  apply Finset.sum_congr rfl
  intro r _
  simp only [Lagrange.basisDivisor, Polynomial.eval_mul, Polynomial.eval_prod,
    Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, Polynomial.derivative_sub,
    Polynomial.derivative_X, sub_zero, mul_one, zero_add, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_sub]
  congr 1
  apply Finset.prod_congr rfl
  intro k _
  rw [div_eq_mul_inv, mul_comm]

theorem lagrange_derivative_self (c : ι → ℝ) (hc : Function.Injective c) (i : ι) :
    (Lagrange.basis Finset.univ c i).derivative.eval (c i) =
      ∑ r ∈ (Finset.univ : Finset ι).erase i, (c i - c r)⁻¹ := by
  rw [lagrange_derivative_eval]
  apply Finset.sum_congr rfl
  intro r _
  suffices (∏ k ∈ ((Finset.univ : Finset ι).erase i).erase r, (c i - c k) / (c i - c k)) = 1 by
    rw [this, one_mul]
  apply Finset.prod_eq_one
  intro k hk
  exact div_self (sub_ne_zero.mpr (fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1 (hc h).symm))

theorem lagrange_derivative_other (c : ι → ℝ) (hc : Function.Injective c) {i j : ι}
    (hij : i ≠ j) :
    (Lagrange.basis Finset.univ c j).derivative.eval (c i) =
      baryDenom c i / baryDenom c j * (c i - c j)⁻¹ := by
  rw [lagrange_derivative_eval]
  let S : Finset ι := Finset.univ.erase j
  let T : Finset ι := S.erase i
  have hi : i ∈ S := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩
  change (∑ r ∈ S, (∏ k ∈ S.erase r, (c i - c k) / (c j - c k)) * (c j - c r)⁻¹) = _
  rw [Finset.sum_eq_single_of_mem i hi]
  · change (∏ k ∈ T, (c i - c k) / (c j - c k)) * (c j - c i)⁻¹ = _
    rw [Finset.prod_div_distrib]
    have hS : (Finset.univ.erase i : Finset ι).erase j = T := by
      ext k
      simp [T,S,and_comm]
    have hj : j ∈ (Finset.univ.erase i : Finset ι) :=
      Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩
    have hBi : baryDenom c i = (c i - c j) * ∏ k ∈ T, (c i - c k) := by
      unfold baryDenom
      rw [← hS]
      exact (Finset.mul_prod_erase _ _ hj).symm
    have hBj : baryDenom c j = (c j - c i) * ∏ k ∈ T, (c j - c k) :=
      (Finset.mul_prod_erase _ _ hi).symm
    have hD : (∏ k ∈ T, (c j - c k)) ≠ 0 := by
      intro h
      exact baryDenom_ne c hc j (by rw [hBj,h,mul_zero])
    have hcn : c i - c j ≠ 0 := sub_ne_zero.mpr (fun h => hij (hc h))
    have hcn' : c j - c i ≠ 0 := sub_ne_zero.mpr (fun h => hij ((hc h).symm))
    rw [hBi, hBj]
    field_simp
  · intro r _ hr
    have hit : i ∈ S.erase r := Finset.mem_erase.mpr ⟨Ne.symm hr, hi⟩
    rw [Finset.prod_eq_zero hit (by simp), zero_mul]

def nodePolynomial (c : ι → ℝ) : ℝ[X] := ∏ i : ι, (X - C (c i))

theorem nodePolynomial_derivative_at (c : ι → ℝ) (i : ι) :
    (nodePolynomial c).derivative.eval (c i) = baryDenom c i := by
  unfold nodePolynomial baryDenom
  rw [derivative_finset_prod_real, Polynomial.eval_finsetSum,
    Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · simp only [Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C,
      sub_zero, mul_one, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C]
  · intro r _ hri
    rw [Polynomial.eval_mul, Polynomial.eval_prod,
      Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hri, Finset.mem_univ i⟩) (by simp),
      zero_mul]

def ordinaryL (c : ι → ℝ) : Matrix ι ι ℝ := fun i j =>
  if i = j then (∑ r ∈ (Finset.univ : Finset ι).erase i, (c i - c r)⁻¹)
  else (c i - c j)⁻¹

/-- Ordinary polynomial differentiation expressed in nodal Lagrange coordinates. -/
def nodalDerivative (c : ι → ℝ) : Matrix ι ι ℝ :=
  fun i j => (Lagrange.basis Finset.univ c j).derivative.eval (c i)

theorem nodalDerivative_diagonal_similarity (c : ι → ℝ) (hc : Function.Injective c) :
    nodalDerivative c = diagonal (baryDenom c) * ordinaryL c *
      diagonal (fun i => (baryDenom c i)⁻¹) := by
  ext i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  unfold nodalDerivative ordinaryL
  by_cases h : i = j
  · subst j
    rw [lagrange_derivative_self c hc, if_pos rfl]
    field_simp [baryDenom_ne c hc i]
  · rw [if_neg h, lagrange_derivative_other c hc h]
    ring

def physicalK (c : ι → ℝ) : Matrix ι ι ℝ :=
  ordinaryL c + diagonal (fun i => (c i)⁻¹)

def CSWeight (c : ι → ℝ) (i : ι) : ℝ := c i * baryDenom c i

theorem collocation_inverse_diagonal_similarity (c : ι → ℝ)
    (hc : Function.Injective c) (hn : ∀ i, c i ≠ 0) :
    (collocationQ c)⁻¹ =
      diagonal (CSWeight c) * physicalK c * diagonal (fun j => (CSWeight c j)⁻¹) := by
  rw [collocation_inverse_eq c hc hn]
  ext i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  unfold nodalInverse
  rw [Polynomial.derivative_mul]
  simp only [Polynomial.derivative_X, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_X, one_mul]
  unfold physicalK CSWeight
  rw [Matrix.add_apply]
  unfold ordinaryL
  by_cases hij : i = j
  · subst j
    rw [Lagrange.eval_basis_self hc.injOn (Finset.mem_univ i), lagrange_derivative_self c hc]
    simp only [if_true, Matrix.diagonal_apply_eq]
    field_simp [hn i, baryDenom_ne c hc i]
    ring
  · rw [Lagrange.eval_basis_of_ne (Ne.symm hij) (Finset.mem_univ i),
      lagrange_derivative_other c hc hij]
    simp only [if_neg hij, Matrix.diagonal_apply_ne _ hij, add_zero, zero_add]
    field_simp [hn j, baryDenom_ne c hc j]

#print axioms IE28.lagrange_derivative_self
#print axioms IE28.lagrange_derivative_other
#print axioms IE28.nodePolynomial_derivative_at
#print axioms IE28.nodalDerivative_diagonal_similarity
#print axioms IE28.collocation_inverse_diagonal_similarity

end
end IE28
