import JetSquareIterate

namespace JetSquare

theorem sphere {K : Type*} [CommRing K] (q h : K) :
    4*h^2*q+(q-h^2)^2=(q+h^2)^2 := by ring

theorem pole {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {q h : K} (hn : 0 ≤ q) (hv : 0 < h) :
    0 < q+h^2 ∧ (q-h^2)/(q+h^2) < 1 := by
  have ht : 0 < h^2 := pow_pos hv _
  have hp : 0 < q+h^2 := add_pos_of_nonneg_of_pos hn ht
  exact ⟨hp,(div_lt_one₀ hp).mpr (by linarith)⟩

end JetSquare
