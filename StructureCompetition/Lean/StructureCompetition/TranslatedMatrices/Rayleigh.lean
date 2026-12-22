module

public import StructureCompetition.TranslatedMatrices.Endpoint

/-! Exact least Rayleigh value and its leading asymptotic in the endpoint example. -/
@[expose] public section
namespace StructureCompetition.TranslatedMatrices
open Matrix Module Set Topology Filter
open scoped BigOperators Classical
noncomputable section

variable {n : ℕ}

namespace Endpoint

def least (t : ℝ) := (t^2-Real.sqrt (t^4+4))/2

lemma least_negative (t : ℝ) : least t < 0 := by
  have h := Real.sq_sqrt (show 0 ≤ t^4+4 by positivity)
  have hs := Real.sqrt_nonneg (t^4+4)
  have hl : t^2 < Real.sqrt (t^4+4) := by
    rw [← sq_lt_sq₀ (sq_nonneg t) hs,h]
    nlinarith
  unfold least
  linarith

lemma least_root (t : ℝ) : (least t)^2 - t^2 * least t = 1 := by
  unfold least
  nlinarith only [Real.sq_sqrt (show 0 ≤ t^4+4 by positivity)]

lemma square_error (t : ℝ) (x : Vec 2) :
    (1-least t)*(quad (shift bad t) x - least t * (x ⬝ᵥ x)) =
      (t*x 0 + (1-least t)*x 1)^2 := by
  rw [moved_bad,dotProduct,Fin.sum_univ_two]
  linear_combination (x 0)^2 * least_root t

def vector (t : ℝ) : Vec 2 := ![1-least t,-t]

lemma vector_sq (t : ℝ) : 0 < vector t ⬝ᵥ vector t := by
  simp only [dotProduct,Fin.sum_univ_two,vector,Matrix.cons_val_zero,Matrix.cons_val_one]
  have h := least_negative t
  nlinarith [sq_nonneg t,sq_nonneg (least t)]

theorem exact_min (t : ℝ) :
    IsLeast {r : ℝ | ∃ x : Vec 2, x ⬝ᵥ x = 1 ∧ quad (shift bad t) x = r} (least t) := by
  have hpos : 0 < 1 - least t := by linarith [least_negative t]
  constructor
  · let v := vector t
    let a := (Real.sqrt (v ⬝ᵥ v))⁻¹
    have ha : a^2 * (v ⬝ᵥ v) = 1 := by
      rw [inv_pow,Real.sq_sqrt (vector_sq t).le,inv_mul_cancel₀ (vector_sq t).ne']
    have he : quad (shift bad t) v = least t * (v ⬝ᵥ v) := by
      have hh := square_error t v
      rw [show t*v 0 + (1-least t)*v 1 = 0 by
        change t*(1-least t)+(1-least t)*(-t) = 0; ring,zero_pow (by decide : 2 ≠ 0)] at hh
      exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left hpos.ne')
    refine ⟨a • v,?_,?_⟩
    · rw [smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,← mul_assoc,← sq,ha]
    rw [quad_scale,he,mul_left_comm,ha,mul_one]
  rintro _ ⟨x,hx,rfl⟩
  have hh := (square_error t x).symm ▸ sq_nonneg (t*x 0 + (1-least t)*x 1)
  rw [hx,mul_one] at hh
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hh hpos)

lemma least_tendsto : Tendsto least atTop (𝓝 0) := by
  have h : Tendsto (fun t : ℝ => -(t⁻¹)^2) atTop (𝓝 0) := by
    simpa using ((tendsto_inv_atTop_zero (𝕜 := ℝ)).pow 2).neg
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds ?_
    (Eventually.of_forall fun t => (least_negative t).le)
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  rw [inv_pow,← one_div,← neg_div,div_le_iff₀ (by positivity)]
  nlinarith only [least_root t,sq_nonneg (least t)]

theorem least_asymptotic : Tendsto (fun t : ℝ => t^2*least t) atTop (𝓝 (-1)) := by
  have h := (least_tendsto.pow 2).sub_const 1
  norm_num at h
  refine h.congr' (Eventually.of_forall ?_)
  intro t
  linarith [least_root t]

end Endpoint

end

end StructureCompetition.TranslatedMatrices
