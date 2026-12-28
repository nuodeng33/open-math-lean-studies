module

public import StructureCompetition.SignedGluing.Interpolation

/-!
# The explicit cost of the two-position solve

SIGNED-GLUING.md (4). A full Euclidean norm is used for each
polynomial. Both readout errors are charged against their maximum.
-/

@[expose] public section
namespace StructureCompetition.SignedGluing
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section

def separationFactor (s t : ℝ) := 1 + 2*(1+|s|)/|t-s|

variable {s t e : ℝ} {p q u v f g : ℝ[X]}

theorem separation_one (s t : ℝ) : 1 ≤ separationFactor s t := by
  rw [separationFactor]
  exact le_add_of_nonneg_right (by positivity)

theorem recoverG_dist (s t : ℝ)
    (hp : dist (coefficients p) (coefficients u) ≤ e)
    (hq : dist (coefficients q) (coefficients v) ≤ e) :
    dist (coefficients (recoverG s t p q)) (coefficients (recoverG s t u v)) ≤
      |t-s|⁻¹ * (2*e) := by
  simp only [recoverG,← smul_eq_C_mul,map_smul,map_sub,dist_smul₀,Real.norm_eq_abs,abs_inv]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [two_mul]
  exact (dist_sub_sub_le _ _ _ _).trans (add_le_add hq hp)

theorem recoverF_dist (s t : ℝ)
    (hp : dist (coefficients p) (coefficients u) ≤ e)
    (hq : dist (coefficients q) (coefficients v) ≤ e) :
    dist (coefficients (recoverF s t p q)) (coefficients (recoverF s t u v)) ≤
      e + |s| * (|t-s|⁻¹ * (2*e)) := by
  simp only [recoverF,← smul_eq_C_mul,map_smul,map_sub]
  apply (dist_sub_sub_le _ _ _ _).trans
  rw [dist_smul₀,Real.norm_eq_abs]
  exact add_le_add hp (mul_le_mul_of_nonneg_left (recoverG_dist s t hp hq) (abs_nonneg _))

theorem recovered_dist (hn : s ≠ t)
    (hp : dist (coefficients (f+C s*g)) (coefficients u) ≤ e)
    (hq : dist (coefficients (f+C t*g)) (coefficients v) ≤ e) :
    dist (packed f g) (packed (recoverF s t u v) (recoverG s t u v)) ≤
      separationFactor s t * e := by
  have he := dist_nonneg.trans hp
  have h₁ := recoverF_dist s t hp hq
  have h₂ := recoverG_dist s t hp hq
  rw [(recover_pair hn f g).1] at h₁
  rw [(recover_pair hn f g).2] at h₂
  rw [packed,packed,Prod.dist_eq,separationFactor,div_eq_mul_inv]
  apply max_le (h₁.trans _) (h₂.trans _)
  · linarith only [mul_nonneg (inv_nonneg.mpr (abs_nonneg (t-s))) he]
  linarith only [he,mul_nonneg (abs_nonneg s) (mul_nonneg (inv_nonneg.mpr (abs_nonneg (t-s))) he)]

end
end StructureCompetition.SignedGluing
