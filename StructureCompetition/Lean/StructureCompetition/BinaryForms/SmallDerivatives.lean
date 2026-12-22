module

public import StructureCompetition.BinaryForms.SmallEnergy

/-! Explicit derivative formulas and strict positive lower bounds in degrees four and five. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {s : ℝ}

def quarticRate (s : ℝ) :=
  16*(2*s-1)*(8*s^2-8*s+1)+(8/3)*(8*s-2)

def quinticRate (s : ℝ) :=
  (16*s^2-20*s+5)*(80*s^2-60*s+5)+10*(1-2*s)*(1-6*s)+5

theorem normFour_deriv (s : ℝ) : HasDerivAt normFour (quarticRate s) s := by
  have h := hasDerivAt_id' s
  have hF := (((h.pow 2).const_mul 8).sub (h.const_mul 8)).add_const 1
  have hG := (((h.const_mul 8).const_sub 2).pow 2).div_const 6
  convert ((hF.pow 2).add hG).add_const 1 using 1
  · rfl
  norm_num [quarticRate]
  ring

theorem normFive_deriv (s : ℝ) : HasDerivAt normFive (quinticRate s) s := by
  have h := hasDerivAt_id' s
  have hF := (((h.pow 2).const_mul 16).sub (h.const_mul 20)).add_const 5
  have hG := (((h.const_mul 2).const_sub 1).pow 2).const_mul 10
  convert h.mul (((hF.pow 2).add hG).add_const 5) using 1
  · rfl
  norm_num [quinticRate]
  ring

theorem quartic_bound (hs : 1/2≤s) : 32*(1-s)/3≤quarticRate s := by
  have hf : -1≤8*s^2-8*s+1 := by linarith only [sq_nonneg (2*s-1)]
  unfold quarticRate
  linarith only [mul_le_mul_of_nonneg_left hf (by linarith : 0≤2*s-1)]

theorem quintic_bound (hs : (3+Real.sqrt 5)/8≤s) :
    0<20*s^2-5*s+35/4 ∧ 20*s^2-5*s+35/4≤quinticRate s := by
  have he := Real.sq_sqrt (by norm_num : (0:ℝ)≤5)
  have hf : -5/4≤16*s^2-20*s+5 := by linarith only [sq_nonneg (8*s-5)]
  have hg : 0≤80*s^2-60*s+5 := by
    linarith only [he,mul_nonneg (sub_nonneg.mpr hs)
      (by linarith [Real.sqrt_nonneg 5] : 0≤s-(3-Real.sqrt 5)/8)]
  unfold quinticRate
  exact ⟨by linarith only [sq_nonneg (8*s-1)],by linarith only [mul_le_mul_of_nonneg_right hf hg]⟩

end
end StructureCompetition.BinaryForms
