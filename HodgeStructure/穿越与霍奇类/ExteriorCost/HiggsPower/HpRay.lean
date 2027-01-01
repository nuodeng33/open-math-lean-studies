import HpBack

namespace HiggsPower

variable {K : Type*} [Field K]

def quad (r s u v w : K) :=
  slope s*v^2 - slope r*w^2 + (slope r*s^3-slope s*r^3)*u^2

def dot (r s u v w : K) :=
  slope s*v - slope r*w + (slope r*s^3-slope s*r^3)*u

def root (r s u v w : K) := -2 * dot r s u v w / quad r s u v w

theorem expand (r s u v w k : K) :
    form r s (1+k*u) (1+k*v) (1+k*w) =
      k*(2*dot r s u v w+k*quad r s u v w) := by
  have h := rationalPoint r s
  unfold form at *
  unfold dot quad
  linear_combination h

theorem line (r s u v w k : K) (a : k ≠ 0) (b : quad r s u v w ≠ 0) :
    form r s (1+k*u) (1+k*v) (1+k*w) = 0 ↔ k = root r s u v w := by
  rw [expand,mul_eq_zero,or_iff_right a,root,eq_div_iff b]
  constructor
  · intro h; linear_combination h
  · intro h; linear_combination h

theorem rayBack (r s v w : K) (h : root r s 1 v w ≠ 0)
    (b : quad r s 1 v w ≠ 0)
    (a : recoverX r (1+root r s 1 v w) (1+root r s 1 v w*v) ≠ 0)
    (c : slope r ≠ 0) :
    ∃ y z u x t : K, Hit r s t x y z u ∧
      x ≠ 0 ∧ y ≠ 1 ∧ (z-1)/(y-1) = v ∧ (u-1)/(y-1) = w := by
  have e := (line _ _ _ _ _ _ h b).mpr rfl
  rw [mul_one] at e
  refine ⟨_,_,_,_,_,toThree _ _ _ _ _ e a c,a,?_,?_,?_⟩
  · simpa
  · rw [add_sub_cancel_left,add_sub_cancel_left]; field_simp
  · rw [add_sub_cancel_left,add_sub_cancel_left]; field_simp

end HiggsPower
