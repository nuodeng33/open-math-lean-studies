module

public import OrdinaryDifferentiation
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

@[expose] public section

/-! IE28 §2: all maximal proper principal minors of true ordinary
differentiation are nonsingular at arbitrary distinct real nodes. -/
open Matrix Polynomial
open scoped BigOperators

namespace IE28
noncomputable section

theorem nodalDerivative_delete_nonsingular {n : ℕ} (c : Fin (n+1) → ℝ)
    (hc : Function.Injective c) (i : Fin (n+1)) :
    ((nodalDerivative c).submatrix i.succAbove i.succAbove).det ≠ 0 := by
  classical
  intro hdet
  obtain ⟨v, hv, H⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  let w : Fin (n+1) → ℝ := i.insertNth 0 v
  have hw0 : w i = 0 := Fin.insertNth_apply_same _ _ _
  have hw (j : Fin n) : w (i.succAbove j) = v j := Fin.insertNth_apply_succAbove _ _ _ _
  let p : ℝ[X] := Lagrange.interpolate Finset.univ c w
  have hp : p.degree < Fintype.card (Fin (n+1)) := by
    rw [← Finset.card_univ]
    exact Lagrange.degree_interpolate_lt w hc.injOn
  have hsample : samples c p = w :=
    funext (fun j => Lagrange.eval_interpolate_at_node w hc.injOn (Finset.mem_univ j))
  have hderiv : p.derivative.degree < (n : WithBot ℕ) := by
    by_cases h0 : p = 0
    · rw [h0, Polynomial.derivative_zero, Polynomial.degree_zero]
      exact WithBot.bot_lt_coe n
    · have hn : p.natDegree < n+1 := (Polynomial.natDegree_lt_iff_degree_lt h0).mpr
        (by simpa using hp)
      exact (Polynomial.degree_derivative_lt h0).trans_le (Polynomial.degree_le_natDegree.trans
        (WithBot.coe_le_coe.mpr (Nat.le_of_lt_succ hn)))
  have hprime : p.derivative = 0 := by
    apply Polynomial.eq_zero_of_degree_lt_of_eval_index_eq_zero (v := c ∘ i.succAbove) Finset.univ
      ((hc.comp (Fin.succAbove_right_injective (p := i))).injOn)
    · simpa using hderiv
    · intro j _
      have h := (congrFun (nodalDerivative_mulVec_samples c hc hp) (i.succAbove j)).symm
      change p.derivative.eval (c (i.succAbove j)) = (nodalDerivative c *ᵥ samples c p) (i.succAbove j) at h
      change p.derivative.eval (c (i.succAbove j)) = 0
      rw [h, hsample]
      change (∑ k : Fin (n+1), nodalDerivative c (i.succAbove j) k * w k) = 0
      rw [Fin.sum_univ_succAbove _ i, hw0, mul_zero, zero_add]
      simpa only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Pi.zero_apply, hw] using congrFun H j
  have hC := Polynomial.eq_C_of_derivative_eq_zero hprime
  have hu (j : Fin (n+1)) : w j = p.coeff 0 := by
    have H' := congrFun hsample j
    change p.eval (c j) = w j at H'
    calc
      w j = p.eval (c j) := H'.symm
      _ = p.coeff 0 := by nth_rewrite 1 [hC]; exact Polynomial.eval_C
  have hzero : p.coeff 0 = 0 := (hu i).symm.trans hw0
  exact hv (funext fun j => (hw j).symm.trans ((hu _).trans hzero))

theorem ordinaryL_delete_nonsingular {n : ℕ} (c : Fin (n+1) → ℝ)
    (hc : Function.Injective c) (i : Fin (n+1)) :
    ((ordinaryL c).submatrix i.succAbove i.succAbove).det ≠ 0 := by
  intro h
  apply nodalDerivative_delete_nonsingular c hc i
  have H : (nodalDerivative c).submatrix i.succAbove i.succAbove =
      diagonal (fun j => baryDenom c (i.succAbove j)) *
        (ordinaryL c).submatrix i.succAbove i.succAbove *
        diagonal (fun j => (baryDenom c (i.succAbove j))⁻¹) := by
    rw [nodalDerivative_diagonal_similarity c hc]
    ext j k
    simp only [Matrix.submatrix_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
  rw [H, Matrix.det_mul, Matrix.det_mul, h, mul_zero, zero_mul]

theorem ordinaryL_compl_singleton_minor {n : ℕ} (c : Fin (n+1) → ℝ)
    (hc : Function.Injective c) (i : Fin (n+1)) :
    principalMinor (ordinaryL c) {j | j ≠ i} ≠ 0 := by
  let s : Set (Fin (n+1)) := {j | j ≠ i}
  change principalMinor (ordinaryL c) s ≠ 0
  let e : Fin n ≃ s := finSuccAboveEquiv i
  letI : DecidablePred (· ∈ s) := fun _ => Classical.propDecidable _
  unfold principalMinor
  have H := Matrix.det_submatrix_equiv_self e
    ((ordinaryL c).submatrix (Subtype.val : s → _) Subtype.val)
  rw [← H, Matrix.submatrix_submatrix]
  have he : (Subtype.val : s → Fin (n+1)) ∘ e = i.succAbove := by
    funext j
    exact congrArg (fun x : {x : Fin (n+1) // x ≠ i} => x.val) (finSuccAboveEquiv_apply i j)
  rw [he]
  exact ordinaryL_delete_nonsingular c hc i

#print axioms IE28.ordinaryL_compl_singleton_minor

end
end IE28
