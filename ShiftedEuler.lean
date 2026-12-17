module

public import CompressionMark

@[expose] public section

/-! Actual coefficient chart for the operator 1+(1+y)∂y.
It is independent of the unknown exceptional weight trajectory. -/
open Matrix Polynomial
open scoped BigOperators

namespace IE28
noncomputable section

def shiftToOne {m : ℕ} (y : Fin m → ℝ) : Fin m → ℝ := fun i => 1+y i

def shiftedEuler {m : ℕ} : Matrix (Fin m) (Fin m) ℝ :=
  1 + weightedShift 0 1 + weightedShift 1 1

theorem baryDenom_shiftToOne {m : ℕ} (y : Fin m → ℝ) :
    baryDenom (shiftToOne y) = baryDenom y := by
  funext i
  unfold baryDenom
  apply Finset.prod_congr rfl
  intro j _
  unfold shiftToOne
  ring

theorem shiftedEuler_transport {m : ℕ} (hm : 1 < m)
    (y : Fin m → ℝ) (hy : Function.Injective y) :
    (1+diagonal (shiftToOne y)*nodalDerivative y) * vandermonde y =
      vandermonde y * shiftedEuler := by
  have h₀ := nodalWeighted_vandermonde y hy (k := 0) (j := 1) (by decide) hm
  have h₁ := nodalWeighted_vandermonde y hy (k := 1) (j := 1) (by decide) hm
  simp only [pow_zero,pow_one,Matrix.diagonal_one,Matrix.one_mul] at h₀ h₁
  have hD : diagonal (shiftToOne y) = 1 + diagonal y := by
    ext i j : 1
    by_cases h : i = j <;> simp [shiftToOne,h]
  rw [hD,Matrix.add_mul,Matrix.one_mul,Matrix.add_mul,Matrix.add_mul,Matrix.one_mul,h₀,h₁,
    shiftedEuler,Matrix.mul_add,Matrix.mul_add,Matrix.mul_one]
  abel

def scaledNodalWeights {m : ℕ} (y g : Fin m → ℝ) (ρ : ℝ) : Fin m → ℝ :=
  fun i => shiftToOne y i * (coeffPolynomial g).eval (y i)/ρ

def shiftedChartMap {m : ℕ} (y : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  diagonal (fun i => (baryDenom y i)⁻¹)*vandermonde y

theorem shiftedChartMap_isUnit {m : ℕ} (y : Fin m → ℝ) (hy : Function.Injective y) :
    IsUnit (shiftedChartMap y) := by
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  apply isUnit_iff_ne_zero.mpr
  rw [shiftedChartMap,Matrix.det_mul,Matrix.det_diagonal]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr (fun i _ => inv_ne_zero (baryDenom_ne y hy i)))
    (Matrix.det_vandermonde_ne_zero_iff.mpr hy)

theorem shifted_chart_Euler_similitude {m : ℕ} (y g : Fin m → ℝ) (ρ : ℝ)
    (hy : Function.Injective y) (hρ : ρ ≠ 0) (hc : ∀ i, shiftToOne y i ≠ 0) :
    (ρ • (diagonal (scaledNodalWeights y g ρ)*physicalK (shiftToOne y))) *
      diagonal (fun i => (baryDenom y i)⁻¹) =
    diagonal (fun i => (baryDenom y i)⁻¹) *
      (diagonal (fun i => (coeffPolynomial g).eval (y i)) *
        (1+diagonal (shiftToOne y)*nodalDerivative y)) := by
  ext i j : 1
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.smul_apply, Matrix.add_apply,
    nodalDerivative_diagonal_similarity y hy, scaledNodalWeights, physicalK, smul_eq_mul]
  have hL : ordinaryL (shiftToOne y) = ordinaryL y := ordinaryL_translate y 1
  rw [hL]
  by_cases he : i = j
  · subst j
    simp only [Matrix.diagonal_apply_eq,Matrix.one_apply_eq]
    field_simp [hρ,hc i,baryDenom_ne y hy i]
    ring
  · simp only [Matrix.diagonal_apply_ne _ he,Matrix.one_apply_ne he,add_zero,zero_add]
    field_simp [hρ,baryDenom_ne y hy i,baryDenom_ne y hy j]

theorem actual_compressed_B_chart {m : ℕ} (hm : 1 < m)
    (y g : Fin m → ℝ) (ρ : ℝ) (hy : Function.Injective y) (hρ : ρ ≠ 0)
    (hc : ∀ i, shiftToOne y i ≠ 0) :
    (ρ • (diagonal (scaledNodalWeights y g ρ)*physicalK (shiftToOne y))) *
      shiftedChartMap y = shiftedChartMap y * (companionPolynomial y g * shiftedEuler) := by
  rw [shiftedChartMap,← Matrix.mul_assoc, shifted_chart_Euler_similitude y g ρ hy hρ hc,
    Matrix.mul_assoc, Matrix.mul_assoc, shiftedEuler_transport hm y hy,
    ← Matrix.mul_assoc (diagonal (fun i => (coeffPolynomial g).eval (y i))) (vandermonde y) _,
    ← companionPolynomial_transport y g]
  simp only [Matrix.mul_assoc]

theorem actual_compressed_D_chart {m : ℕ} (y g : Fin m → ℝ) (ρ : ℝ) (hρ : ρ ≠ 0) :
    (ρ • diagonal (scaledNodalWeights y g ρ))*shiftedChartMap y =
      shiftedChartMap y*(companionPolynomial y g*(1+nodeCompanion y)) := by
  let A : Matrix (Fin m) (Fin m) ℝ := diagonal (fun i => (baryDenom y i)⁻¹)
  let G : Matrix (Fin m) (Fin m) ℝ := diagonal (fun i => (coeffPolynomial g).eval (y i))
  let C : Matrix (Fin m) (Fin m) ℝ := diagonal (shiftToOne y)
  have hD : (ρ • diagonal (scaledNodalWeights y g ρ))*A = A*(G*C) := by
    ext i j : 1
    simp only [A,G,C,Matrix.mul_diagonal,Matrix.diagonal_mul,Matrix.smul_apply,smul_eq_mul]
    by_cases h : i = j
    · subst j
      simp only [Matrix.diagonal_apply_eq,scaledNodalWeights]
      field_simp [hρ]
    · simp [Matrix.diagonal_apply_ne _ h]
  have hC' : C = 1 + diagonal y := by
    ext i j : 1
    by_cases h : i = j <;> simp [C,shiftToOne,h]
  have hC : C*vandermonde y = vandermonde y*(1+nodeCompanion y) := by
    rw [hC',Matrix.add_mul,Matrix.one_mul,Matrix.mul_add,Matrix.mul_one,nodeCompanion_transport]
  change (ρ • diagonal (scaledNodalWeights y g ρ))*(A*vandermonde y) =
    (A*vandermonde y)*(companionPolynomial y g*(1+nodeCompanion y))
  rw [← Matrix.mul_assoc,hD,Matrix.mul_assoc,Matrix.mul_assoc,hC,← Matrix.mul_assoc G (vandermonde y),
    ← companionPolynomial_transport]
  simp only [Matrix.mul_assoc]

#print axioms IE28.actual_compressed_D_chart
#print axioms IE28.actual_compressed_B_chart

end
end IE28
