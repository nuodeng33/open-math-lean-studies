module

public import StructureCompetition.BinaryForms.Concentrated

/-! Uniform trigonometric bounds around the vertical sector and at a test direction separated from that sector. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {x s t : ℝ}

def verticalWindow (t : ℝ) := Icc (t+π/4-3/500) (t+3*π/4+3/500)

theorem sine_chart (a t x : ℝ) : |sin (x-chart a t)|=|sin (x-t)| := by
  obtain ⟨j,hj⟩ := chart_shift a t
  rw [zsmul_eq_mul] at hj
  conv_rhs => rw [hj,←sub_sub,Real.sin_sub_int_mul_pi,abs_mul,abs_zpow,abs_neg,
    abs_one,one_zpow,one_mul]

theorem cosine_chart (a t x : ℝ) : |cos (x-chart a t)|=|cos (x-t)| := by
  obtain ⟨j,hj⟩ := chart_shift a t
  rw [zsmul_eq_mul] at hj
  conv_rhs => rw [hj,←sub_sub,Real.cos_sub_int_mul_pi,abs_mul,abs_zpow,abs_neg,
    abs_one,one_zpow,one_mul]

theorem eighth_cosine : cos (π/8)<924/1000 := by
  rw [cos_pi_div_eight,div_lt_iff₀ (by norm_num),
    Real.sqrt_lt (by positivity) (by positivity)]
  have hh : Real.sqrt 2<14143/10000 :=
    (Real.sqrt_lt (by norm_num) (by norm_num)).mpr (by norm_num)
  linarith only [hh]

theorem sector_sine {h : ℝ} (hu : h≤π/2)
    (hx : |x|≤h) : |sin x|≤sin h := by
  apply abs_le.mpr
  constructor
  · rw [←Real.sin_neg]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith only [hu])
      (by linarith only [(abs_le.mp hx).2,hu]) (abs_le.mp hx).1
  exact Real.sin_le_sin_of_le_of_le_pi_div_two
    (by linarith only [hu,(abs_le.mp hx).1]) hu (abs_le.mp hx).2

theorem vertical_sine (hs : centerDist t s<π/8) (hx : x∈verticalWindow t) :
    |sin (x-s)|≤93/100 := by
  obtain ⟨h₁,h₂⟩ := abs_lt.mp hs
  obtain ⟨h₃,h₄⟩ := hx
  let y := 3*π/8
  have hy : sin y=cos (π/8) := by
    rw [show y=π/2-π/8 by unfold y;ring,Real.sin_pi_div_two_sub]
  have he := (le_abs_self _).trans (Real.abs_sin_sub_sin_le (y+3/500) y)
  rw [add_sub_cancel_left,abs_of_pos (by norm_num : (0:ℝ)<3/500),hy] at he
  rw [←sine_chart t s]
  apply (sector_sine (show y+3/500≤π/2 by unfold y;linarith only [pi_gt_three]) ?_).trans
  · linarith only [he,eighth_cosine]
  unfold y
  exact abs_le.mpr ⟨by linarith only [h₂,h₃],by linarith only [h₁,h₄]⟩

theorem vertical_cosine (hs : centerDist t s<π/8) :
    |cos ((t+π/4)-s)|≤924/1000 := by
  obtain ⟨h₁,h₂⟩ := abs_lt.mp hs
  rw [←cosine_chart t s,←neg_sub,Real.cos_neg]
  have hu : chart t s-(t+π/4)≤π/2 := by linarith only [h₂,pi_pos]
  have hl : π/8≤chart t s-(t+π/4) := by linarith only [h₁]
  rw [abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith only [hl,pi_pos],hu⟩)]
  exact (Real.cos_le_cos_of_nonneg_of_le_pi (by positivity)
    (by linarith only [hu,pi_pos]) hl).trans eighth_cosine.le

end
end StructureCompetition.BinaryForms
