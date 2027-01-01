import TiltInverseScalar

namespace TiltInverse

open LinearMap

def Safe (z : ℚ) := z ≠ 0 ∧ ∀ k : ℕ, 0 < k → z^k ≠ 1

theorem different {z : ℚ} (h : Safe z) : z ≠ 1 := by
  simpa only [pow_one] using h.2 1 (by decide)

theorem one_weight {z : ℚ} (hz : Safe z) {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    coeff z (a+b) a ≠ 0 ∨ coeff z (a+b) b ≠ 0 := by
  by_cases h : coeff z (a+b) a = 0
  · right
    intro g
    rcases both hz.1 (different hz) ha hb h g with he|he
    · exact hz.2 a ha he
    exact hz.2 (a+b) (by omega) he
  exact Or.inl h

end TiltInverse
