import FirstRank.Actual0
import FirstRank.Actual1
import FirstRank.Actual2
import FirstRank.Actual3
import FirstRank.Actual4

namespace MultiplicationBudget.BReflection.FirstRank
open Matrix
noncomputable section
set_option maxHeartbeats 3600000
set_option maxRecDepth 130000

open StagesB
variable {R : Type} [CommRing R]

theorem physical_kernel (x : AffineB.Labels R) (h : ∀ i, G₀ x (oddIndex i) = 0) :
    x 13 = -2*x 15 ∧ Kernel (source x) := by
  have ht : x 13 + 2*x 15 = 0 := (odd14 x).symm.trans (h 14)
  have hc : x 13 = -2*x 15 := by rw [neg_mul]; exact eq_neg_of_add_eq_zero_left ht
  refine ⟨hc,?_⟩
  constructor
  · exact (odd13 x hc).symm.trans (h 13)
  · exact (odd12 x hc).symm.trans (h 12)
  · exact (odd11 x hc).symm.trans (h 11)
  · exact (odd10 x hc).symm.trans (h 10)
  · exact (odd9 x hc).symm.trans (h 9)
  · exact (odd8 x hc).symm.trans (h 8)
  · exact (odd7 x hc).symm.trans (h 7)
  · exact (odd6 x hc).symm.trans (h 6)
  · exact (odd5 x hc).symm.trans (h 5)
  · exact (odd4 x hc).symm.trans (h 4)
  · exact (odd3 x hc).symm.trans (h 3)
  · exact (odd2 x hc).symm.trans (h 2)
  · exact (odd1 x hc).symm.trans (h 1)
  · exact (odd0 x hc).symm.trans (h 0)

#print axioms physical_kernel

end
end MultiplicationBudget.BReflection.FirstRank
