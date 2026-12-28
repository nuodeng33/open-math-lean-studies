module

public import PairC.Compensation

/-! PAIR-CHARTS. Return the first five scaled equations to the original square identity. -/
@[expose] public section
namespace MultiplicationBudget.PairC
open Filter Topology Set ABCCommon
noncomputable section

namespace Turn
variable {m k j t : ℝ}

lemma first (j n : ℝ) (ht : t ≠ 0) :
    (2/t)^2 = j^2-4*(n-(lo (n-j^2/4) t/t^2)*1) := by
  unfold lo;field_simp;ring

lemma second (m k j w c n L : ℝ) (ht : t ≠ 0) :
    2*(2/t)*(C m k j w c (j*c-2*n) L t/t) =
    2*j*(c+lo m t/t^2*(t*U m k j w c (j*c-2*n) L t))-4*(n-lo m t/t^2*(-w)) := by
  rw [C];field_simp;ring

lemma fourth (w c n L R : ℝ) (ht : t ≠ 0) (hd : det m k j t ≠ 0) :
    2*(hi m k t/t^2)*(C m k j w c (j*c-2*n) L t/t) -
      t*U m k j w c (j*c-2*n) L t*(hi m k t/t^2)^2 +
      2*(2/t)*(hi m k t/t^2)*w =
    2*(lo m t/t^2)*(c+lo m t/t^2*(t*U m k j w c (j*c-2*n) L t)) -
      t*U m k j w c (j*c-2*n) L t*(lo m t/t^2)^2 + 2*j*(lo m t/t^2)*w -
      4*((L+lo m t*R)-lo m t/t^2*(t^2*R)) := by
  field_simp
  linear_combination - pivot w c (j*c-2*n) L hd

end Turn

end
end MultiplicationBudget.PairC
