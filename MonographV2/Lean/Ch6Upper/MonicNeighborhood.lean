import MatrixCertificates.MultiplicationScaling
import Spectra.Extension
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Tactic

/-! Extend monic coverage near the monomial to an ambient neighborhood,
then use the input and output rescalings of the original program. -/
namespace Ch6Upper
open MultiplicationBudget Polynomial Set Topology

theorem monic_neighborhood_cover {r m : ℕ} {U : Set (Fin r → ℝ)}
    (hU : U ∈ 𝓝 (0 : Fin r → ℝ))
    (localCover : ∀ q : ℝ[X], q.Monic → q.natDegree = r →
      (fun i : Fin r => q.coeff i.val) ∈ U → Computes (inputs ℝ) m q) :
    Spectra.Universal m r := by
  obtain ⟨ε,hε,hin⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hU
  let δ : ℝ := min (1 / 2) (ε / 2)
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have half : δ ≤ 1 / 2 := min_le_left ..
  have small : δ ≤ ε / 2 := min_le_right ..
  intro p hp
  by_cases hzero : p = 0
  · subst p
    exact Spectra.pad (Computes.finish (inputs ℝ).zero_mem) (Nat.zero_le m)
  refine exact_coverage_of_local_monomial hδ ?_ p hp hzero
  intro q hq close
  let a := q.coeff r
  have ha : |a - 1| ≤ δ := by
    simpa only [coeff_X_pow, ite_true, a] using close r le_rfl
  have lower : 1 / 2 ≤ a := by linarith [(abs_le.mp ha).1]
  have pos : 0 < a := by linarith
  let g : ℝ[X] := a⁻¹ • q
  have coeff (k : ℕ) : g.coeff k = a⁻¹ * q.coeff k := by
    simp [g]
  have lead : g.coeff r = 1 := by
    rw [coeff]
    exact inv_mul_cancel₀ pos.ne'
  have deg : g.natDegree = r := le_antisymm ((natDegree_smul_le _ _).trans hq)
    (le_natDegree_of_ne_zero (by rw [lead]; exact one_ne_zero))
  have monic : g.Monic := by
    change g.leadingCoeff = 1
    rw [← coeff_natDegree, deg, lead]
  have near : (fun i : Fin r => g.coeff i.val) ∈ U := by
    apply hin
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hε.le]
    intro i
    have bound : |q.coeff i.val| ≤ δ := by
      simpa only [coeff_X_pow, ite_eq_right i.isLt.ne, sub_zero] using close i.val i.isLt.le
    change |g.coeff i.val| ≤ ε
    rw [coeff, inv_mul_eq_div, abs_div, abs_of_pos pos]
    exact (div_le_iff₀ pos).mpr (by nlinarith)
  have result := (localCover g monic deg near).scaleOutput a
  rw [show a • g = q from smul_inv_smul₀ pos.ne' q] at result
  exact result

#print axioms monic_neighborhood_cover
end Ch6Upper
