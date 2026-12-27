module

public import StructureCompetition.Physical45.Uniform
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! NIL-PHYSICAL-44. Scaling a Euclidean direction ball occupies a fixed fraction of each ordinary 45-dimensional ball. -/
@[expose] public section
namespace StructureCompetition.Physical45
open Polynomial IsolatedGaps Topology Filter Set Metric MeasureTheory
open scoped Polynomial
noncomputable section

abbrev Coefficients := EuclideanSpace ℝ (Fin 45)

def read45 : Coefficients ≃L[ℝ] Ambient := PiLp.continuousLinearEquiv 2 ℝ _

theorem volume_ratio (x d : Coefficients) {r δ : ℝ} (hδ : 0 < δ) :
    volume (ball (x+r • d) (r*δ)) =
      ENNReal.ofReal (δ^45) * volume (ball x r) := by
  rw [mul_comm r δ,Measure.addHaar_ball_mul_of_pos _ _ hδ,
    Measure.addHaar_ball_center volume x]
  simp [Coefficients,finrank_euclideanSpace]

lemma transport (x d z : Coefficients) {r δ : ℝ}
    (hr : 0 < r) (hz : z ∈ ball (x+r • d) (r*δ)) :
    ∃ p ∈ ball d δ, z = x+r • p := by
  let p := r⁻¹ • (z-x)
  have eq : r • p = z-x := smul_inv_smul₀ hr.ne' _
  refine ⟨p,?_,by rw [eq,add_sub_cancel]⟩
  rw [mem_ball,dist_eq_norm]
  apply lt_of_mul_lt_mul_left _ hr.le
  rw [← Real.norm_of_nonneg hr.le,←norm_smul,smul_sub,eq]
  rw [mem_ball,dist_eq_norm,← sub_sub] at hz
  simpa only [Real.norm_of_nonneg hr.le] using hz

lemma contained (x p : Coefficients) {r : ℝ} (hr : 0 < r) (hp : p ∈ ball 0 1) :
    x+r • p ∈ ball x r := by
  rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hr.le]
  rw [mem_ball,dist_zero_right] at hp
  exact mul_lt_of_lt_one_right hr hp

end
end StructureCompetition.Physical45
