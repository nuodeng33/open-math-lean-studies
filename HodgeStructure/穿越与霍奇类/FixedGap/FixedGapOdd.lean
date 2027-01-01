import FixedGapGap

namespace FixedGap

open Matrix

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem odd_test {G W : Matrix ι ι K} {q : K}
    (hg : Gᵀ = G) (hw : Wᵀ * G = -(G * W))
    (dg : 0 < G.det) (hs : W * W = (-q) • (1 : Matrix ι ι K)) (hq : 0 < q)
    (bad : ¬ 4 ∣ Fintype.card ι) : IsSquare (G.det * q) := by
  obtain ⟨b,he,hb⟩ := volume hg hw dg hs hq
  exact extract_one hq (only_two bad he) hb

end FixedGap
