import FirstPoleHorizontalDContradiction
import FirstPoleHorizontalComparable

/-! Every valuation in the two charts supplies one of the three denominators. The terminal obstruction uses only ratios with nonzero denominator. -/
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

theorem choose_three (A : ValuationSubring K) (x y z : K) (n : z≠0) :
    ∃ (σ : K) (E R Z : ResidueField A),
      reads A (x/σ) E ∧ reads A (y/σ) R ∧ reads A (z/σ) Z ∧ (E≠0 ∨ R≠0 ∨ Z≠0) := by
  have nz := pos_of_ne_zero (A.valuation.ne_zero_iff.mpr n)
  rcases le_total (A.valuation x) (A.valuation y) with h|h
  · rcases le_total (A.valuation y) (A.valuation z) with r|r
    · exact ⟨z,_,_,_,ratio_bounded n (h.trans r),ratio_bounded n r,read_unit n A,
        Or.inr (Or.inr one_ne_zero)⟩
    have p := A.valuation.ne_zero_iff.mp (nz.trans_le r).ne'
    exact ⟨y,_,_,_,ratio_bounded p h,read_unit p A,ratio_bounded p r,
      Or.inr (Or.inl one_ne_zero)⟩
  rcases le_total (A.valuation x) (A.valuation z) with r|r
  · exact ⟨z,_,_,_,ratio_bounded n r,ratio_bounded n (h.trans r),read_unit n A,
      Or.inr (Or.inr one_ne_zero)⟩
  have p := A.valuation.ne_zero_iff.mp (nz.trans_le r).ne'
  exact ⟨x,_,_,_,read_unit p A,ratio_bounded p h,ratio_bounded p r,Or.inl one_ne_zero⟩

section
variable {w : Point K} {A : ValuationSubring K}
variable [CharZero K] [CharZero (ResidueField A)]
variable {f D L U : ResidueField A} {ρ : K}
variable (g : w.Equations) (s : w.Limits A f D L U)

include g s

theorem impossible : False := by
  have b := remaining_ratio g s
  have u := reads.of_le (sixth_bounded g s (read_unit s.nd A) b)
  have y := reads.of_le (difference_d g s b)
  obtain ⟨e,k,_⟩ := d_first g s b u y
  have f₀ := carry u rfl e.symm
  have d₀ := carry y rfl k.symm
  obtain ⟨_,_,_,_,B,C,T,hit⟩ :=
    choose_three A ((w.α⁻¹)^2) (w.α⁻¹*(w.v*w.d^2)) (w.q*w.d) (mul_ne_zero s.nq s.nd)
  exact d_impossible_at_scale g s b f₀ d₀ B C T hit

#print axioms choose_three
#print axioms impossible
end
end Point

end Horizontal
end Quartic
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
