import KSFinalPsKoszul

namespace KSFinal
namespace ClassSchedule

variable {R P : Type*} [CommRing R] [AddCommGroup P] {d : ℕ}

theorem det_one (A : Rules R P d) : A.det 1 = 0 := by
  simpa using A.linePow 0

theorem det_const (A : Rules R P d) (n : ℕ) : A.det (n : R) = 0 := by
  rw [show (n:R) = n • (1 : R) by simp, map_nsmul, det_one, nsmul_zero]

theorem rank_block (A : Rules R P d) (k r : ℕ) (hr : r < 2 * d) :
    A.rk (block d A.l k r) = (d : ℤ) + d := by
  simp only [block,map_add,map_mul,map_natCast,map_pow,A.line,one_pow,mul_one]
  omega

theorem det_block (A : Rules R P d) (k r : ℕ) (hr : r < 2 * d) :
    A.det (block d A.l k r) = (2 * d * k + r) • A.h := by
  unfold block
  rw [← nsmul_eq_mul, ← nsmul_eq_mul, map_add, map_nsmul, map_nsmul,
    A.linePow, A.linePow, ← mul_nsmul, ← mul_nsmul, ← add_nsmul]
  congr 1
  rw [Nat.mul_comm k, Nat.mul_comm (k+1), Nat.sub_mul, Nat.mul_succ]
  have h := Nat.mul_le_mul_right k hr.le
  omega

theorem rank_base (A : Rules R P d) (m : ℕ) :
    A.rk (base d A.l m) = (d : ℤ) := by
  rw [base, map_sub, rank_block A _ _ (residue_lt A m), map_natCast]
  omega

theorem det_base (A : Rules R P d) (m : ℕ) : A.det (base d A.l m) = m • A.h := by
  rw [base, map_sub, det_block A _ _ (residue_lt A m), det_const, sub_zero,
    Nat.div_add_mod]

theorem threshold (A : Rules R P d) {m b : ℕ} (h : 2 * d * b ≤ m) :
    b ≤ m / (2 * d) :=
  (Nat.le_div_iff_mul_le (two_d_pos A)).2 (by rwa [Nat.mul_comm])

end ClassSchedule
end KSFinal
