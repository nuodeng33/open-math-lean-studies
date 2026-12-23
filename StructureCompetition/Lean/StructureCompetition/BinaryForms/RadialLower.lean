module

public import StructureCompetition.BinaryForms.MeanCover

/-! The radial norm survives every admissible paired test by a strict numerical margin. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {d m : ℕ}

theorem cover_margin (hd : 10^6≤d) (hm : m≤d) :
    513*(m+1:ℝ)*(3*exp (-65*d/1000)) < exp (-54*d/1000) := by
  have hh : (10:ℝ)^6≤d := by exact_mod_cast hd
  have hv := Real.log_le_log (by positivity : (0:ℝ)<m+1)
    (add_le_add_left (Nat.cast_le (α := ℝ) |>.mpr hm) 1)
  rw [show 513*(m+1:ℝ)*(3*exp (-65*d/1000))=1539*(m+1:ℝ)*exp (-65*d/1000) by ring,
    ←Real.log_lt_iff_lt_exp (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_exp,Real.log_mul (by norm_num) (by positivity)]
  linarith only [hh,hv,log_successor_small hd,
    Real.log_le_sub_one_of_pos (show (0:ℝ)<1539 by norm_num)]

theorem radial_lower {J : List ℝ} (hd : 10^6≤d) (hm : 280*J.length<d) (t : ℝ) :
    3*exp (-65*d/1000) <
      paired (shiftList (meshWidth d) J) (planePower d) (cis t) := by
  by_contra! hn
  have hh := mul_le_mul_of_nonneg_left hn (meanWeight_bounds d).1
  have he := hh.trans (mul_le_mul_of_nonneg_right (meanWeight_bounds d).2 (by positivity))
  have hg := (paired_cover hm t).trans (mul_le_mul_of_nonneg_left he (by positivity))
  have hc := mul_lt_mul_of_pos_left (cover_margin hd (by omega : J.length≤d))
    (by positivity : (0:ℝ)<2*π)
  linarith only [hg,hc]

end
end StructureCompetition.BinaryForms
