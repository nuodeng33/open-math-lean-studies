import Mathlib.Tactic

namespace MF25.CWallPoles

variable {K : Type*} [Field K] [CharZero K]

theorem first_center (L k x v u : K) (hl : L ≠ 0) (hk : k ≠ 0)
    (hx : 3*x*k = 1) (hv : v + 2*L = 0) (hu : -3*u*k/4 + v + L = 0) :
    k^2*(u*k - v*x*k - 2*v - 2*L) = 4*L*k^2/3 ∧
    k^2*(u*k - v*x*k - 2*v - 2*L) ≠ 0 := by
  have he : u*k - v*x*k - 2*v - 2*L = 4*L/3 := by
    linear_combination -4*hu/3 - v*hx/3 - hv
  rw [he]
  constructor
  · ring
  · exact mul_ne_zero (pow_ne_zero 2 hk)
      (div_ne_zero (mul_ne_zero (by norm_num) hl) (by norm_num))

theorem second_center (k y J T a b v : K) (hk : k ≠ 0) (hne : 8*J ≠ T*y)
    (ha : a*y = 2*J) (hb : (a*y/2-J) - 3*b*k/4 = 0) (hv : v*k = -y/24) :
    k^2*((T-4*a)*v*k + a*y - b*k - 2*J) ≠ 0 := by
  have he : (T-4*a)*v*k + a*y - b*k - 2*J = (8*J-T*y)/24 := by
    linear_combination (T-4*a)*hv + 4*hb/3 + ha/2
  rw [he]
  exact mul_ne_zero (pow_ne_zero 2 hk) (div_ne_zero (sub_ne_zero.mpr hne) (by norm_num))

theorem vanishing_pair (b v : K) (h₁ : 35*b/16 - 15*v/8 = 0)
    (h₂ : -35*b/16 + 5*v/2 = 0) : b = 0 ∧ v = 0 := by
  have hv : v = 0 := by linear_combination 8*(h₁ + h₂)/5
  rw [hv] at h₁
  exact ⟨by linear_combination 16*h₁/35, hv⟩

/-- Once the partial sum reaches a bound for the full sum, every omitted
point has zero weight. -/
theorem outside_zero {ι : Type*} (s t : Finset ι) (w : ι → ℕ) (N : ℕ)
    (hst : s ⊆ t) (hl : N ≤ ∑ i ∈ s, w i) (hu : ∑ i ∈ t, w i ≤ N) :
    ∀ i ∈ t, i ∉ s → w i = 0 := by
  classical
  intro i hi hnot
  have hsub : insert i s ⊆ t := Finset.insert_subset hi hst
  have hle : ∑ j ∈ insert i s, w j ≤ ∑ j ∈ t, w j :=
    Finset.sum_le_sum_of_subset hsub
  rw [Finset.sum_insert hnot] at hle
  omega

end MF25.CWallPoles
