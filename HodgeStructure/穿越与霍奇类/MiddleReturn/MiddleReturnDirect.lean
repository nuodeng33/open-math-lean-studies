import MiddleReturnSigns

namespace MiddleReturn

variable {K V : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [AddCommGroup V] [Module K V]

theorem surface_ker (l f : V →ₗ[K] K) (q b : V →ₗ[K] V →ₗ[K] K)
    (h x : V) {D u : K} (hD : 0 < D) (hu : 0 ≤ u)
    (hl : 0 < l h) (hf : 0 ≤ f h) (hh : 0 < q h h)
    (hn : ∀ v, l v = 0 → v ≠ 0 → q v v < 0)
    (hb : ∀ v, b v v = D * q v v + l v * f v + l v * f v + u * l v * l v)
    (hx : ∀ w, b x w = 0) (hx' : ∀ w, b w x = 0) : x = 0 := by
  apply sign_ker l b h x _ _ hx hx'
  · rw [hb]
    have ha := mul_nonneg hl.le hf
    exact add_pos_of_pos_of_nonneg
      (add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (mul_pos hD hh) ha) ha)
      (mul_nonneg (mul_nonneg hu hl.le) hl.le)
  · intro v hv hne
    rw [hb, hv, zero_mul, add_zero, add_zero, mul_zero, add_zero]
    exact mul_neg_of_pos_of_neg hD (hn v hv hne)

end MiddleReturn
