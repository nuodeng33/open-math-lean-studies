module

public import ShiftedEuler

@[expose] public section

/-! Nonsingular chart transport of the actual scalar trace mark, with exact
ρ power. The coordinate expression extends through node coalescence. -/
open Matrix Polynomial
open scoped BigOperators

namespace IE28
noncomputable section

def shiftedMark {m : ℕ} (y g : Fin m → ℝ) (ρ : ℝ) (k : ℕ) : ℝ :=
  trace ((companionPolynomial y g*shiftedEuler - ρ • (1 : Matrix (Fin m) (Fin m) ℝ))^k *
     (companionPolynomial y g * (1+nodeCompanion y)))

theorem physical_mark_eq_shiftedMark {m : ℕ} (hm : 1 < m)
    (y g : Fin m → ℝ) (ρ : ℝ) (hy : Function.Injective y) (hρ : ρ ≠ 0)
    (hc : ∀ i, shiftToOne y i ≠ 0) (k : ℕ) :
    ρ^(k+1) * (∑ i, ((physicalShifted (shiftToOne y) (scaledNodalWeights y g ρ))^k *ᵥ
      scaledNodalWeights y g ρ) i) = shiftedMark y g ρ k := by
  let T := shiftedChartMap y
  let d := scaledNodalWeights y g ρ
  let N := physicalShifted (shiftToOne y) d
  let D := diagonal d
  let B := companionPolynomial y g * shiftedEuler
  let Q := companionPolynomial y g * (1+nodeCompanion y)
  let B' := B - ρ • (1 : Matrix (Fin m) (Fin m) ℝ)
  have hT := shiftedChartMap_isUnit y hy
  have hdet : IsUnit T.det := (Matrix.isUnit_iff_isUnit_det _).mp hT
  have hB : (ρ • N)*T = T*B' := by
    have H := actual_compressed_B_chart hm y g ρ hy hρ hc
    change (ρ • (D*physicalK (shiftToOne y)))*T = T*B at H
    change (ρ • (D*physicalK (shiftToOne y)-1))*T = T*(B-ρ • 1)
    rw [smul_sub,Matrix.sub_mul,Matrix.mul_sub,H]
    simp [Matrix.smul_mul,Matrix.mul_smul]
  have hD : (ρ • D)*T = T*Q := actual_compressed_D_chart y g ρ hρ
  have hp (j : ℕ) : (ρ • N)^j*T = T*B'^j := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ',Matrix.mul_assoc,ih,← Matrix.mul_assoc,hB,Matrix.mul_assoc,pow_succ']
  have H : ((ρ • N)^k*(ρ • D))*T = T*(B'^k*Q) := by
    rw [Matrix.mul_assoc,hD,← Matrix.mul_assoc,hp,Matrix.mul_assoc]
  have H' : (ρ • N)^k*(ρ • D) = T*(B'^k*Q)*T⁻¹ := by
    rw [← H,Matrix.mul_nonsing_inv_cancel_right _ _ hdet]
  have hScale : (ρ • N)^k*(ρ • D) = ρ^(k+1) • (N^k*D) := by
    rw [smul_pow,Matrix.smul_mul,Matrix.mul_smul,smul_smul,pow_succ]
  have hy' : Function.Injective (shiftToOne y) := by
    intro i j h
    exact hy (by simpa [shiftToOne] using h)
  rw [physical_mark_trace (shiftToOne y) d hy' k]
  change ρ^(k+1) * trace (N^k*D) = trace (B'^k*Q)
  rw [← smul_eq_mul,← Matrix.trace_smul,← hScale,H',Matrix.trace_conj hT]

#print axioms IE28.physical_mark_eq_shiftedMark

end
end IE28
