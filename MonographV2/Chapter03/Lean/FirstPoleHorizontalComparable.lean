import FirstPoleHorizontalSmall
import FirstPoleHorizontalMedium

/-! Eliminate all ratios d/q with integral value, including ratios reducing to zero. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 5700000
set_option maxRecDepth 20000


namespace Quartic
variable {K : Type} [Field K]

namespace Horizontal

open Linear
namespace Point

section
variable {w : Point K} {A : ValuationSubring K}
variable [CharZero K] [CharZero (ResidueField A)]
variable {f D L U : ResidueField A} {ρ : K}
variable (g : w.Equations) (s : w.Limits A f D L U)

include g s

theorem small_d (r : A.valuation w.d≤A.valuation w.q) : False := by
  have a := ratio_bounded s.nq r
  have u := reads.of_le (sixth_bounded g s a (read_unit s.nq A))
  have y := reads.of_le (difference_q g s a u)
  obtain ⟨i,k⟩ := inverse_q g s a
  have n := A.valuation.ne_zero_iff.mp (zero_lt_one.trans i).ne'
  exact q_excluded g s a u y n (reads.of_le k)

theorem remaining_ratio : reads A (w.q/w.d) 0 :=
  ratio_tiny (lt_of_not_ge (small_d g s))

#print axioms small_d
#print axioms remaining_ratio
end
end Point

end Horizontal
end Quartic
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
