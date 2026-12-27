module

public import StructureCompetition.Physical45.Normalization
public import StructureCompetition.Physical45.Directions
public import StructureCompetition.Physical45.Increment

/-! NIL-PHYSICAL-44. Exact puncture-free factorization around the centered target. -/
@[expose] public section
namespace StructureCompetition.Physical45
open Polynomial IsolatedGaps
open scoped Polynomial
noncomputable section

namespace Center

variable (y : Center)

def change (P : Ambient) (r : ℝ) :=
  (lead P r)⁻¹ • (taylor (r*shift P r) (make P) +
    shift P r • inc y.origin (r*shift P r) - P 44 • y.origin)

theorem change_zero (P : Ambient) : y.change P 0 = y.variation P := by
  rw [change,zero_mul,taylor_zero,inc_zero (y.origin_top.1.trans_lt (by decide)),variation]
  simp only [shift,lead,zero_mul,add_zero,mul_one,inv_one,one_smul,smul_eq_C_mul,
    neg_div,map_neg]
  ring

theorem change_exact (P : Ambient) (r : ℝ) (hl : lead P r ≠ 0) :
    y.normalize P r = y.origin + r • y.change P r := by
  rw [normalize,raw,map_add,map_smul,translation (y.origin_top.1.trans_lt (by decide)),change]
  have id : C (lead P r)⁻¹ * (1 + C r*C (P 44)) = (1 : ℝ[X]) := by
    rw [←map_mul,← map_one C,←map_add,← map_mul,←lead,inv_mul_cancel₀ hl,map_one]
  simp only [smul_eq_C_mul,map_mul]
  linear_combination y.origin * id

lemma change_cubic (P : Ambient) (i : Fin 10) :
    y.proj i (y.change P 0) = y.proj i (make P) -
      if i=0 then P 43*y.e₄/11 else 0 := by
  rw [change_zero]
  exact y.direction_value P i

end Center

end
end StructureCompetition.Physical45
