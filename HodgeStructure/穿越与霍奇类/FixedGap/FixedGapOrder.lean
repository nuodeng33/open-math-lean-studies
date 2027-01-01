import FixedGapSign

namespace FixedGap

open Matrix

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem square_det {W : Matrix ι ι K} {q : K} (hs : W * W = (-q) • (1 : Matrix ι ι K)) :
    W.det ^ 2 = (-q) ^ Fintype.card ι := by
  rw [pow_two,← det_mul,hs,det_smul,det_one,mul_one]

theorem nonzero_det {W : Matrix ι ι K} {q : K} (hs : W * W = (-q) • (1 : Matrix ι ι K))
    (hq : 0 < q) : W.det ≠ 0 := by
  intro hz
  have h := square_det hs
  rw [hz,zero_pow (by decide : 2 ≠ 0)] at h
  exact pow_ne_zero _ (neg_ne_zero.mpr hq.ne') h.symm

theorem half_power {u q : K} {r : ℕ} (hu : 0 < u) (hq : 0 < q)
    (he : u ^ 2 = (-q) ^ (r+r)) : u = q ^ r := by
  have h : u ^ 2 = (q^r)^2 := by
    rw [he,← Nat.two_mul,pow_mul,neg_sq,← pow_mul,← pow_mul,Nat.mul_comm]
  have hv := pow_pos hq r
  exact (sq_eq_sq_iff_eq_or_eq_neg.mp h).resolve_right (by linarith)

end FixedGap
