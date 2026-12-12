import Mathlib.Tactic

namespace MF25.AFinitePole

variable {K : Type*} [Field K] [CharZero K]

/-- Eliminate the common ratio using the product equation. -/
theorem boundary_cubic (R A B t : K) (ha : A = 2*R^2 + R - 1/4)
    (hb : B = R^2 - R + 1/8) (ht : A + B*t = 0) (hp : 4*B*(t^2 - 4) = 1) :
    384*R^3 - 168*R^2 + 24*R - 1 = 0 := by
  have h : 4*A^2 - 16*B^2 - B = 0 := by
    linear_combination 4*(A - B*t)*ht + B*hp
  rw [ha, hb] at h
  linear_combination 8 * h

/-- The forbidden linear relation produces a second cubic coprime to the first. -/
theorem slope_nonzero (R A B t : K) (ha : A = 2*R^2 + R - 1/4)
    (hb : B = R^2 - R + 1/8) (ht : A + B*t = 0)
    (hc : 384*R^3 - 168*R^2 + 24*R - 1 = 0) :
    4*R*t - 8*R - t ≠ 0 := by
  intro hz
  have he : 64*R^3 - 24*R^2 - 4*R + 1 = 0 := by
    rw [ha, hb] at ht
    linear_combination 4*(4*R - 1)*ht - 4*(R^2 - R + 1/8)*hz
  have h : (79 : K) = 0 := by
    linear_combination (-6672*R^2 + 1446*R + 647)*hc +
      (40032*R^2 - 11178*R + 726)*he
  norm_num at h

theorem boundary_system (x y u v R h A B : K) (hxy : x*y ≠ 0)
    (hh : h = 2*(u*v - 4*x*y)) (ha : A = 2*R^2 + R - 1/4)
    (hb : B = R^2 - R + 1/8) (hx : A*x + B*u = 0)
    (hy : A*y + B*v = 0) (hz : B*h = x*y/2) :
    ∃ t : K, u = t*x ∧ v = t*y ∧ t ≠ 2 ∧ t ≠ -2 ∧
      384*R^3 - 168*R^2 + 24*R - 1 = 0 ∧ (t-2)*(4*R*t - 8*R - t) ≠ 0 := by
  have hn : B ≠ 0 := by
    intro hB
    rw [hB] at hz
    apply hxy
    linear_combination -2 * hz
  let t := -A / B
  have ht : A + B*t = 0 := by
    unfold t
    rw [mul_div_cancel₀ _ hn, add_neg_cancel]
  have hu : u = t*x := by
    apply mul_left_cancel₀ hn
    linear_combination hx - x*ht
  have hv : v = t*y := by
    apply mul_left_cancel₀ hn
    linear_combination hy - y*ht
  rw [hh, hu, hv] at hz
  have hp : 4*B*(t^2 - 4) = 1 := by
    apply mul_right_cancel₀ hxy
    linear_combination 2 * hz
  have hpos : t ≠ 2 := by
    intro he
    rw [he] at hp
    norm_num at hp
  have hneg : t ≠ -2 := by
    intro he
    rw [he] at hp
    norm_num at hp
  have hc := boundary_cubic R A B t ha hb ht hp
  exact ⟨t, hu, hv, hpos, hneg, hc,
    mul_ne_zero (sub_ne_zero.mpr hpos) (slope_nonzero R A B t ha hb ht hc)⟩

/-- The two linear equations and the product relation already suffice. -/
theorem product_zero (x y u v R : K) (hr : R ≠ 0)
    (hu : (u - 2*x)*R = u) (hv : (v - 2*y)*R = v)
    (he : u*v - u*y - v*x = 0) : x*y = 0 := by
  have huv : u*v = 0 := by linear_combination R*he - (v*hu + u*hv) / 2
  rcases mul_eq_zero.mp huv with h | h
  · rw [h] at hu
    have hx : x = 0 := by
      apply mul_right_cancel₀ hr
      linear_combination -hu / 2
    rw [hx, zero_mul]
  · rw [h] at hv
    have hy : y = 0 := by
      apply mul_right_cancel₀ hr
      linear_combination -hv / 2
    rw [hy, mul_zero]

#print axioms boundary_cubic
#print axioms slope_nonzero
#print axioms boundary_system
#print axioms product_zero

end MF25.AFinitePole
