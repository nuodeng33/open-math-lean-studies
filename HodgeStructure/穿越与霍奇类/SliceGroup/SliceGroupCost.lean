import SliceGroupRound
import Mathlib.Data.Nat.ModEq

namespace SliceGroup
variable {v r a k g l h e : ℕ}

theorem affine_difference (w z : ℕ) (ed : e = r*v + z) (eh : h = r*w + z) :
    e + r*w = h + r*v := by
  rw [ed,eh]
  omega

theorem identify_slope {v' h' w z : ℕ}
    (hv : v < v') (ed : e = r*v + z) (eh : h = r*v' + z)
    (ed' : e = w*v + h') (eh' : h = w*v' + h') : r = w := by
  have m := affine_difference v' z ed eh
  have n := affine_difference v' h' ed' eh'
  apply Nat.eq_of_mul_eq_mul_right (show 0 < v'-v by omega)
  rw [Nat.mul_sub_left_distrib,Nat.mul_sub_left_distrib]
  omega

theorem split_sign (u v r : ℕ) :
    (v+r)*(v+r+u) = v*(v+u)+2*v*r+r*(r+u) := by ring

theorem split_orthogonal (v r : ℕ) :
    (v+r)*(v+r-1) = v*(v-1) + 2*v*r + r*(r-1) := by
  have f (w : ℕ) : w*(w-1)+w=w*w := by
    cases w with
    | zero => simp
    | succ n =>
      rw [Nat.succ_sub_one]
      ring
  have h := split_sign 0 v r
  simp only [Nat.add_zero] at h
  have h1 := f v
  have h2 := f r
  have h3 := f (v+r)
  omega

theorem read_floor (hv : 0 < v) (ek : k = g + r*v + l) (hl : l < v) :
    (k-g)/v = r := by
  have h : k-g = l+r*v := by omega
  rw [h, Nat.add_mul_div_right _ _ hv, Nat.div_eq_of_lt hl, zero_add]

theorem gap_test (hv : 0 < v) (ek : k = g + r*v + l) (hl : l < v) :
    k < g + v ↔ r = 0 := by
  rw [← read_floor hv ek hl]
  have hg : g ≤ k := by omega
  rw [Nat.div_eq_zero_iff]
  omega

end SliceGroup
