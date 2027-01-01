import FixedGapSquare

namespace FixedGap

open Matrix

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq ι] in
theorem product_alt {G W : Matrix ι ι K} (hg : Gᵀ = G) (hw : Wᵀ * G = -(G * W)) :
    (G * W)ᵀ = -(G * W) := by
  rw [transpose_mul,hg,hw]

theorem even_square {G W : Matrix ι ι K} (hg : Gᵀ = G) (hw : Wᵀ * G = -(G * W))
    (dg : 0 < G.det) (dw : W.det ≠ 0) :
    Even (Fintype.card ι) ∧ IsSquare (G.det * W.det) := by
  have h := square_even (product_alt hg hw) (by rw [det_mul]; exact mul_ne_zero dg.ne' dw)
  rwa [det_mul] at h

theorem sign_of_square {a b : K} (ha : 0 < a) (hb : b ≠ 0) (hs : IsSquare (a*b)) :
    0 < b := by
  obtain ⟨x,hx⟩ := hs
  have he : 0 ≤ a*b := hx.symm ▸ mul_self_nonneg x
  exact lt_of_le_of_ne (nonneg_of_mul_nonneg_right he ha) (Ne.symm hb)

end FixedGap
