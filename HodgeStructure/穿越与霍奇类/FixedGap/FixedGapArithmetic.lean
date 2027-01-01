import FixedGapFactor

namespace FixedGap

open Matrix

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

def FinitePoints (K : Type*) [Field K] (N : ℕ) : Prop :=
  ∀ a b : K, a ≠ 0 → b ≠ 0 → Set.Finite {t : K | IsSquare (a * (t ^ (2*N) - b))}

theorem parameter {a l t : K} {N : ℕ}
    (h : IsSquare (a * (l * (4 * t ^ (2*N) - l)))) :
    IsSquare ((4 * a * l) * (t ^ (2*N) - l / 4)) := by
  rwa [show (4 * a * l) * (t ^ (2*N) - l / 4) =
    a * (l * (4 * t ^ (2*N) - l)) by ring]

end FixedGap
