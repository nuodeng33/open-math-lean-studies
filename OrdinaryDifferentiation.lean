module

public import StiffTransport

@[expose] public section

/-! Ordinary nodal differentiation is genuinely nilpotent, with arbitrary
distinct nodes. The executable expansion in §2 is independent of these facts. -/
open Matrix Polynomial
open scoped BigOperators

namespace IE28
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def samples (c : ι → ℝ) (p : ℝ[X]) : ι → ℝ := fun i => p.eval (c i)

theorem nodalDerivative_mulVec_samples (c : ι → ℝ) (hc : Function.Injective c)
    {p : ℝ[X]} (hp : p.degree < Fintype.card ι) :
    nodalDerivative c *ᵥ samples c p = samples c p.derivative := by
  have H := Lagrange.eq_interpolate (f := p) hc.injOn
    (show p.degree < (Finset.univ : Finset ι).card from by rwa [Finset.card_univ])
  have hp' := congrArg Polynomial.derivative H
  simp only [Lagrange.interpolate_apply, Polynomial.derivative_sum, Polynomial.derivative_mul,
    Polynomial.derivative_C, zero_mul, zero_add] at hp'
  funext i
  change (∑ j : ι, (Lagrange.basis Finset.univ c j).derivative.eval (c i) * p.eval (c j)) = _
  rw [samples, hp', Polynomial.eval_finsetSum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Polynomial.eval_mul, Polynomial.eval_C, mul_comm]

theorem nodalDerivative_pow_mulVec_samples (c : ι → ℝ) (hc : Function.Injective c)
    (k : ℕ) {p : ℝ[X]} (hp : p.degree < Fintype.card ι) :
    (nodalDerivative c)^k *ᵥ samples c p = samples c (Polynomial.derivative^[k] p) := by
  induction k generalizing p with
  | zero => rw [pow_zero, Matrix.one_mulVec]; rfl
  | succ k ih =>
    rw [pow_succ, ← Matrix.mulVec_mulVec, nodalDerivative_mulVec_samples c hc hp,
      Function.iterate_succ_apply]
    exact ih (Polynomial.degree_derivative_le.trans_lt hp)

theorem nodalDerivative_pow_card_eq_zero [Nonempty ι] (c : ι → ℝ) (hc : Function.Injective c) :
    (nodalDerivative c)^(Fintype.card ι) = 0 := by
  apply Matrix.ext_of_mulVec_single
  intro j
  let v : ι → ℝ := Pi.single j 1
  let p : ℝ[X] := Lagrange.interpolate Finset.univ c v
  have hd : p.degree < Fintype.card ι := by
    rw [← Finset.card_univ]
    exact Lagrange.degree_interpolate_lt v hc.injOn
  have hP : samples c p = v :=
    funext (fun i => Lagrange.eval_interpolate_at_node v hc.injOn (Finset.mem_univ i))
  have hp : p.natDegree < Fintype.card ι := by
    by_cases h : p = 0
    · simp only [h, natDegree_zero]
      exact Fintype.card_pos
    · exact (Polynomial.natDegree_lt_iff_degree_lt h).mpr hd
  change (nodalDerivative c)^Fintype.card ι *ᵥ v = (0 : Matrix ι ι ℝ) *ᵥ v
  rw [← hP,nodalDerivative_pow_mulVec_samples c hc _ hd,
    Polynomial.iterate_derivative_eq_zero hp, Matrix.zero_mulVec]
  ext i
  simp [samples]

theorem ordinaryL_charpoly [Nonempty ι] (c : ι → ℝ) (hc : Function.Injective c) :
    (ordinaryL c).charpoly = X ^ Fintype.card ι := by
  let S : (Matrix ι ι ℝ)ˣ := IE28.realDiagUnit (baryDenom c) (baryDenom_ne c hc)
  have HS : nodalDerivative c = (↑S : Matrix ι ι ℝ) * ordinaryL c * (↑S⁻¹ : Matrix ι ι ℝ) :=
    nodalDerivative_diagonal_similarity c hc
  have hj := Matrix.charpoly_units_conj S (ordinaryL c)
  rw [← Matrix.coe_units_inv S, ← HS] at hj
  exact hj.symm.trans (sub_eq_zero.mp
    (Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent
      (⟨Fintype.card ι, nodalDerivative_pow_card_eq_zero c hc⟩ :
        IsNilpotent (nodalDerivative c))).eq_zero)

theorem ordinaryL_pow_card_eq_zero [Nonempty ι] (c : ι → ℝ) (hc : Function.Injective c) :
    (ordinaryL c)^(Fintype.card ι) = 0 := by
  have H := Matrix.aeval_self_charpoly (ordinaryL c)
  rw [ordinaryL_charpoly c hc] at H
  simpa using H

#print axioms IE28.nodalDerivative_pow_card_eq_zero
#print axioms IE28.ordinaryL_charpoly
#print axioms IE28.ordinaryL_pow_card_eq_zero

end
end IE28
