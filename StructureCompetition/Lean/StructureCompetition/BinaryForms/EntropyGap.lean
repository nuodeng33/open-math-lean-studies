module

public import StructureCompetition.BinaryForms.HighFrequency

/-! The entropy gap at relative frequency β has second derivative 1/(1−β²). -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {x b : ℝ}

def entropyGap (b : ℝ) := log 2-binEntropy ((1-b)/2)
def entropySlope (b : ℝ) := (log (1+b)-log (1-b))/2

theorem entropy_zero : entropyGap 0=0 := by
  rw [entropyGap,sub_zero,one_div,Real.binEntropy_two_inv,sub_self]

theorem slope_zero : entropySlope 0=0 := by simp [entropySlope]

theorem entropy_deriv (hx : x∈Ico (0:ℝ) 1) :
    HasDerivAt entropyGap (entropySlope x) x := by
  obtain ⟨hl,hu⟩ := hx
  have hp : 0<1-x := sub_pos.mpr hu
  have hn : (1-x)/2≠1 := by linarith only [hl]
  have he := ((Real.hasDerivAt_binEntropy (by positivity) hn).comp x
    (((hasDerivAt_id' x).const_sub 1).div_const 2)).const_sub (log 2)
  rw [show 1-(1-x)/2=(1+x)/2 by ring,Real.log_div (by positivity) (by norm_num),
    Real.log_div (by positivity) (by norm_num)] at he
  convert he using 1
  · rfl
  unfold entropySlope
  ring

theorem entropy_second (hx : x∈Ico (0:ℝ) 1) :
    HasDerivAt entropySlope (1/(1-x^2)) x := by
  obtain ⟨hl,hu⟩ := hx
  have hp : 0<1-x := sub_pos.mpr hu
  have hf := ((hasDerivAt_id' x).const_add 1).log (by positivity)
  have hg := ((hasDerivAt_id' x).const_sub 1).log hp.ne'
  convert (hf.sub hg).div_const 2 using 1
  · rfl
  rw [show 1-x^2=(1-x)*(1+x) by ring]
  field_simp
  ring

theorem slope_bound (hb : b∈Ico (0:ℝ) 1) (hx : x∈Icc (0:ℝ) b) :
    entropySlope x≤x/(1-b^2) := by
  rcases hx.1.eq_or_lt with rfl|hl
  · rw [slope_zero,zero_div]
  have hd (t) (ht : t∈Icc 0 x) := entropy_second (show t∈Ico (0:ℝ) 1 from
    ⟨ht.1,ht.2.trans_lt (hx.2.trans_lt hb.2)⟩)
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope entropySlope (fun z => 1/(1-z^2))
    hl (fun _ h => (hd _ h).continuousAt.continuousWithinAt)
    (fun _ h => hd _ (Ioo_subset_Icc_self h))
  have hp := sub_pos.mpr (pow_lt_one₀ hb.1 hb.2 (by decide : 2≠0))
  have hh := div_le_div_of_nonneg_left zero_le_one hp
    (sub_le_sub_left (pow_le_pow_left₀ ht.1.le (ht.2.le.trans hx.2) 2) 1)
  rw [he,slope_zero,sub_zero,sub_zero,div_le_iff₀ hl] at hh
  exact hh.trans_eq (by ring)

end
end StructureCompetition.BinaryForms
