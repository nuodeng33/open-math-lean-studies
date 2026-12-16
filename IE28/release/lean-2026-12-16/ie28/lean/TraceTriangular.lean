import OrdinaryDifferentiation
import Mathlib.LinearAlgebra.Vandermonde

/-! IE28 §2: weighted traces of genuine nodal differentiation in the
monomial basis. Falling factorials are natural, not truncated real values. -/
open Matrix Polynomial
open scoped BigOperators

namespace IE28
noncomputable section

def weightedShift {n : ℕ} (k j : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i a => if i.val = a.val - j + k then (a.val.descFactorial j : ℝ) else 0

theorem nodalWeighted_vandermonde {n : ℕ} (c : Fin n → ℝ)
    (hc : Function.Injective c) {k j : ℕ} (hk : k ≤ j) (hj : j < n) :
    (diagonal (fun i => c i ^ k) * nodalDerivative c ^ j) * vandermonde c =
      vandermonde c * weightedShift k j := by
  ext i a
  rw [Matrix.mul_assoc, Matrix.diagonal_mul]
  have H := congrFun (nodalDerivative_pow_mulVec_samples c hc j
    (p := (X : ℝ[X]) ^ a.val) (by
      rw [Polynomial.degree_X_pow, Fintype.card_fin]
      exact_mod_cast a.isLt)) i
  change (∑ t : Fin n, (nodalDerivative c ^ j) i t *
    ((X : ℝ[X]) ^ a.val).eval (c t)) = _ at H
  simp only [Polynomial.eval_pow, Polynomial.eval_X] at H
  change c i ^ k * (∑ t : Fin n, (nodalDerivative c ^ j) i t * c t ^ a.val) =
    ∑ t : Fin n, c i ^ t.val * weightedShift k j t a
  rw [H]
  simp only [samples, Polynomial.iterate_derivative_X_pow_eq_C_mul, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  let r : Fin n := ⟨a.val - j + k, by have ha := a.isLt; omega⟩
  rw [Finset.sum_eq_single_of_mem r (Finset.mem_univ r)]
  · simp only [weightedShift, show r.val = a.val - j + k from rfl, ↓reduceIte]
    rw [pow_add]
    ring
  · intro t _ ht
    have ht' : t.val ≠ a.val - j + k := fun he => ht (Fin.ext he)
    simp [weightedShift, ht']

theorem trace_nodalWeighted_eq_shift {n : ℕ} (c : Fin n → ℝ)
    (hc : Function.Injective c) {k j : ℕ} (hk : k ≤ j) (hj : j < n) :
    trace (diagonal (fun i => c i ^ k) * nodalDerivative c ^ j) =
      trace (weightedShift (n := n) k j) := by
  let V := vandermonde c
  let A := diagonal (fun i => c i ^ k) * nodalDerivative c ^ j
  let T := weightedShift (n := n) k j
  have hd : IsUnit V.det := isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr hc)
  have hu : IsUnit V := (Matrix.isUnit_iff_isUnit_det V).mpr hd
  have H : A * V = V * T := nodalWeighted_vandermonde c hc hk hj
  have H' : A = V * T * V⁻¹ := by
    rw [← H, Matrix.mul_nonsing_inv_cancel_right _ _ hd]
  exact congrArg trace H' |>.trans (Matrix.trace_conj hu T)

theorem trace_weightedShift_lt {n k j : ℕ} (hk : k < j) :
    trace (weightedShift (n := n) k j) = 0 := by
  unfold Matrix.trace Matrix.diag
  apply Finset.sum_eq_zero
  intro a _
  by_cases ha : j ≤ a.val
  · have hne : a.val ≠ a.val - j + k := by omega
    simp [weightedShift, hne]
  · have hzero : a.val.descFactorial j = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
    simp [weightedShift, hzero]

theorem trace_weightedShift_eq {n j : ℕ} :
    trace (weightedShift (n := n) j j) = ∑ a : Fin n, (a.val.descFactorial j : ℝ) := by
  unfold Matrix.trace Matrix.diag
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha : j ≤ a.val
  · have he : a.val = a.val - j + j := by omega
    simp only [weightedShift, if_pos he]
  · have hzero : a.val.descFactorial j = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
    simp [weightedShift, hzero]

theorem trace_weightedShift_pos {n j : ℕ} (hj : j < n) :
    0 < trace (weightedShift (n := n) j j) := by
  rw [trace_weightedShift_eq]
  exact Finset.sum_pos' (fun _ _ => Nat.cast_nonneg _)
    ⟨⟨j, hj⟩, Finset.mem_univ _, by exact_mod_cast Nat.descFactorial_pos.mpr (le_refl j)⟩

open private IE28.realDiagUnit from StiffTransport in
theorem trace_ordinaryL_eq_nodal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ι → ℝ) (hc : Function.Injective c) (w : ι → ℝ) (j : ℕ) :
    trace (diagonal w * ordinaryL c ^ j) =
      trace (diagonal w * nodalDerivative c ^ j) := by
  let S := IE28.realDiagUnit (baryDenom c) (baryDenom_ne c hc)
  let sm := (↑S : Matrix ι ι ℝ)
  let si := (↑S⁻¹ : Matrix ι ι ℝ)
  have H : nodalDerivative c = sm * ordinaryL c * si :=
    nodalDerivative_diagonal_similarity c hc
  have Hi : si * sm = 1 := S.inv_mul
  have Hs : sm * si = 1 := S.mul_inv
  have Hc : diagonal w * sm = sm * diagonal w := by
    change diagonal w * diagonal (baryDenom c) = diagonal (baryDenom c) * diagonal w
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1
    exact funext (fun i => mul_comm _ _)
  have Hp : nodalDerivative c ^ j = sm * ordinaryL c ^ j * si := by
    induction j with
    | zero => simp only [pow_zero, Matrix.mul_one, Hs]
    | succ j ih =>
      rw [pow_succ, pow_succ, ih, H]
      calc
        _ = sm * ordinaryL c ^ j * (si * sm) * ordinaryL c * si := by
          simp only [Matrix.mul_assoc]
        _ = _ := by rw [Hi, Matrix.mul_one, Matrix.mul_assoc sm]
  rw [Hp, ← Matrix.mul_assoc (diagonal w), ← Matrix.mul_assoc (diagonal w), Hc,
    Matrix.mul_assoc sm]
  exact (Matrix.trace_units_conj S (diagonal w * ordinaryL c ^ j)).symm

theorem trace_ordinaryL_monomial_lt {n k j : ℕ} (c : Fin n → ℝ)
    (hc : Function.Injective c) (hk : k < j) (hj : j < n) :
    trace (diagonal (fun i => c i ^ k) * ordinaryL c ^ j) = 0 := by
  rw [trace_ordinaryL_eq_nodal c hc, trace_nodalWeighted_eq_shift c hc hk.le hj,
    trace_weightedShift_lt hk]

theorem trace_ordinaryL_monomial_eq {n j : ℕ} (c : Fin n → ℝ)
    (hc : Function.Injective c) (hj : j < n) :
    trace (diagonal (fun i => c i ^ j) * ordinaryL c ^ j) =
      ∑ a : Fin n, (a.val.descFactorial j : ℝ) := by
  rw [trace_ordinaryL_eq_nodal c hc, trace_nodalWeighted_eq_shift c hc le_rfl hj,
    trace_weightedShift_eq]

theorem trace_ordinaryL_monomial_pos {n j : ℕ} (c : Fin n → ℝ)
    (hc : Function.Injective c) (hj : j < n) :
    0 < trace (diagonal (fun i => c i ^ j) * ordinaryL c ^ j) := by
  rw [trace_ordinaryL_eq_nodal c hc, trace_nodalWeighted_eq_shift c hc le_rfl hj]
  exact trace_weightedShift_pos hj

#print axioms IE28.trace_nodalWeighted_eq_shift
#print axioms IE28.trace_ordinaryL_monomial_lt
#print axioms IE28.trace_ordinaryL_monomial_eq
#print axioms IE28.trace_ordinaryL_monomial_pos

end
end IE28
