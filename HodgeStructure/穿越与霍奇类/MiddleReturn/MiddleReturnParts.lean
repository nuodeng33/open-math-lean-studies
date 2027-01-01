import MiddleReturnCut

namespace MiddleReturn

variable {R : Type*} [Ring R]

theorem parts_sum (q r : R) : q + (1 - q) * r = 1 - cut q r := by
  rw [cut]; noncomm_ring

theorem parts_split {q r : R} (hq : q * q = q) (hr : r * r = r) (h : r * q = 0) :
    ∃ e u v : R, 1 - cut q r = q + e ∧ q * e = 0 ∧ e * q = 0 ∧ e * e = e ∧
      u * v = e ∧ v * u = r ∧ e * u = u ∧ u * r = u ∧ r * v = v ∧ v * e = v := by
  let e := (1 - q) * r
  have heq : e * q = 0 := by unfold e; rw [ mul_assoc, h, mul_zero]
  have hqe : q * e = 0 := by
    change q * ((1 - q) * r) = 0
    rw [← mul_assoc, mul_sub, mul_one, hq, sub_self, zero_mul]
  have her : e * r = e := by unfold e; rw [mul_assoc, hr]
  have hre : r * e = r := by unfold e; rw [← mul_assoc, mul_sub, mul_one, h, sub_zero, hr]
  have hee : e * e = e := by
    calc
      _ = (1 - q) * (r * e) := (mul_assoc _ _ _)
      _ = e := by rw [hre]
  exact ⟨e,e,r,(parts_sum q r).symm,hqe,heq,hee,her,hre,hee,her,hr,hre⟩

end MiddleReturn
