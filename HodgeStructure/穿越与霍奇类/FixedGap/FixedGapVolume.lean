import FixedGapOrder

namespace FixedGap

open Matrix

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem volume {G W : Matrix ι ι K} {q : K}
    (hg : Gᵀ = G) (hw : Wᵀ * G = -(G * W))
    (dg : 0 < G.det) (hs : W * W = (-q) • (1 : Matrix ι ι K)) (hq : 0 < q) :
    ∃ b : ℕ, Fintype.card ι = b + b ∧ IsSquare (G.det * q ^ b) := by
  have dw := nonzero_det hs hq
  obtain ⟨⟨b,he⟩,eq⟩ := even_square hg hw dg dw
  have pos := sign_of_square dg dw eq
  have pv := square_det hs
  rw [he] at pv
  exact ⟨b,he,by rwa [← half_power pos hq pv]⟩

end FixedGap
