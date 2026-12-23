module

public import StructureCompetition.BinaryForms.UnitGrid

/-! Short arcs permit a uniform chord estimate for all projective representatives. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {x t s : ℝ}

theorem short_sine (hx : 0≤x) (hu : x≤π/2+8/100) : x≤2*sin x := by
  by_cases hl : x≤π/2
  · have he : 1/2≤2/π := by
      rw [le_div_iff₀ Real.pi_pos]
      linarith only [Real.pi_lt_four]
    linarith only [(mul_le_mul_of_nonneg_right he hx).trans (Real.mul_le_sin hx hl)]
  have hs : (π/2-x)^2≤(8/100:ℝ)^2 :=
    sq_le_sq' (by linarith only [hu]) (by linarith only [hl])
  have hh := Real.one_sub_sq_div_two_le_cos (x := π/2-x)
  rw [Real.cos_pi_div_two_sub] at hh
  linarith only [hh,hs,hu,Real.pi_lt_d2]

theorem short_chord (hu : |x|≤π/2+8/100) : |x|≤2*|sin x| := by
  have hh := short_sine (abs_nonneg _) hu
  rcases le_total 0 x with hx|hx
  · rw [abs_of_nonneg hx] at hh ⊢
    exact hh.trans (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num))
  rw [abs_of_nonpos hx,Real.sin_neg] at hh
  rw [abs_of_nonpos hx]
  exact hh.trans (mul_le_mul_of_nonneg_left (neg_le_abs _) (by norm_num))

theorem local_chord (ht : |s-t|≤8/100) (a : ℝ) :
    |s-chart (t-π/2) a|≤2*|sin (s-a)| := by
  rw [←sine_chart (t-π/2) a s]
  apply short_chord
  obtain ⟨he,hg⟩ := chart_mem (t-π/2) a
  exact abs_le.mpr ⟨by linarith only [hg,(abs_le.mp ht).1],
    by linarith only [he,(abs_le.mp ht).2]⟩

end
end StructureCompetition.BinaryForms
