module

public import MatrixCertificates.Degree32RankWitness
import all MatrixCertificates.MultiplicationRank32Coefficients

/-! Distinguish the 33 active directions in the minor from the full family:
the entire 33 × 35 real Jacobian has row rank 33 at the integer witness. -/

@[expose] public section

namespace MultiplicationBudget.Rank32
open Chart Polynomial
noncomputable section

abbrev R35 := Fin 35 → ℝ

def fullOutput (s : Shape) (z : R35) : ℝ[X] := wire s (fun i => C (z i)) X
def fullCoefficients (s : Shape) (z : R35) : R33 := fun i => (fullOutput s z).coeff i
def fullSamples (s : Shape) (z : R35) : R33 := fun i => wire s z (i.val : ℝ)

private theorem evaluate_full (s : Shape) (z : R35) :
    grid.mulVec (fullCoefficients s z) = fullSamples s z := by
  funext i
  have h := wire_map s (Polynomial.eval (i.val:ℝ))
    (fun _ _ => Polynomial.eval_add) (fun _ _ => Polynomial.eval_mul)
    (fun k => C (z k)) X
  have ev : fullSamples s z i = (fullOutput s z).eval (i.val : ℝ) := by
    simpa only [fullOutput, fullSamples, Function.comp_def, Polynomial.eval_C,
      Polynomial.eval_X] using h.symm
  have bound : (fullOutput s z).natDegree < 33 := (wire_degree s z).trans_lt (by decide)
  rw [ev, Polynomial.eval_eq_sum_range' bound _]
  change (∑ j : Fin 33, ((i.val:ℝ)^j.val)*(fullOutput s z).coeff j.val) = _
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => ((i.val:ℝ)^j)*(fullOutput s z).coeff j) 33]
  exact Finset.sum_congr rfl (fun _ _ => mul_comm ..)

set_option maxHeartbeats 2000000 in
theorem differentiable_full (s : Shape) : Differentiable ℝ (fullCoefficients s) := by
  have hgrid : Function.Injective grid.mulVecLin := grid_inj
  let e : R33 ≃L[ℝ] R33 :=
    (LinearEquiv.ofBijective grid.mulVecLin
      ⟨hgrid, LinearMap.injective_iff_surjective.mp hgrid⟩).toContinuousLinearEquiv
  have back : fullCoefficients s = fun z => e.symm (fullSamples s z) := by
    funext z
    exact (e.symm_apply_eq.mpr (evaluate_full s z).symm).symm
  have h : Differentiable ℝ (fullSamples s) := by
    apply differentiable_pi.mpr
    intro i
    cases s <;> simp only [fullSamples, wire] <;> fun_prop
  rw [back]
  exact e.symm.differentiable.comp h

theorem full_jacobian_rank (s : Shape) :
    (LinearMap.toMatrix' (fderiv ℝ (fullCoefficients s)
      (fun i => (origin i : ℝ))).toLinearMap).rank = 33 := by
  have dw : Differentiable ℝ weights := by
    apply differentiable_pi.mpr
    intro i
    unfold weights
    fun_prop
  have hw : weights 0 = (fun i => (origin i : ℝ)) := by
    funext i
    simp [weights]
  have selected : fullCoefficients s ∘ weights = coordinates s := rfl
  have eq := fderiv_comp (𝕜 := ℝ) (0 : R33) (differentiable_full s (weights 0)) (dw 0)
  rw [selected, hw] at eq
  have h := coefficient_derivative_rank s
  rw [eq] at h
  let A := (fderiv ℝ (fullCoefficients s) (fun i => (origin i : ℝ))).toLinearMap
  let B := (fderiv ℝ weights 0).toLinearMap
  change (LinearMap.toMatrix' (A.comp B)).rank = 33 at h
  rw [LinearMap.toMatrix'_comp] at h
  exact le_antisymm ((Matrix.rank_le_card_height _).trans_eq (Fintype.card_fin _))
    (h.ge.trans (Matrix.rank_mul_le_left _ _))

end
end MultiplicationBudget.Rank32
