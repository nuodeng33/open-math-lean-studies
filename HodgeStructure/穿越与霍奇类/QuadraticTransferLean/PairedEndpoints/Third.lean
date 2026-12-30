import Mathlib.Tactic.Ring

namespace PairedEndpoints

def reading (m x : ℤ) : ℤ := 2*(x%m) - m

theorem shift {m x y : ℤ} (k : ℤ) (h : x = y + m*k) :
    reading m x = reading m y := by
  rw [reading, reading, h, Int.add_mul_emod_self_left]

theorem inside {m x : ℤ} (h : 0 ≤ x) (h' : x < m) :
    reading m x = 2*x - m := by
  rw [reading, Int.emod_eq_of_lt h h']

theorem double (m x : ℤ) (hm : 0 < m) :
    reading (2*m) (2*x) = 2 * reading m x := by
  have lo := Int.emod_nonneg x (Int.ne_of_gt hm)
  have hi := Int.emod_lt_of_pos x hm
  have e : x = x%m + m*(x/m) := (Int.emod_add_mul_ediv _ _).symm
  rw [shift (m:=2*m) (x:=2*x) (y:=2*(x%m)) (x/m) (by
    conv_lhs => rw [e]
    ring), inside (by omega) (by omega), reading]
  ring

theorem triple_reduced (q r : ℤ) (hr : 0 ≤ r) (hu : r < 3*q) :
    reading (3*q) (r+q) + reading (3*q) (r-q) + reading (3*q) r =
       reading (3*q) (3*r) := by
  rw [inside hr hu]
  by_cases h : r < q
  · rw [shift (m:=3*q) (x:=r-q) (y:=r+2*q) (-1) (by ring),
      inside (by omega) (by omega), inside (by omega) (by omega), inside (by omega) (by omega)]
    ring
  · by_cases h' : r < 2*q
    · rw [shift (m:=3*q) (x:=3*r) (y:=3*r-3*q) 1 (by ring),
        inside (by omega) (by omega), inside (by omega) (by omega), inside (by omega) (by omega)]
      ring
    · rw [shift (m:=3*q) (x:=3*r) (y:=3*r-6*q) 2 (by ring),
        shift (m:=3*q) (x:=r+q) (y:=r-2*q) 1 (by ring),
        inside (by omega) (by omega), inside (by omega) (by omega), inside (by omega) (by omega)]
      ring

theorem triple (q t : ℤ) (hq : 0 < q) (ht : t%3 ≠ 0) :
    reading (3*q) ((q+1)*t) + reading (3*q) ((1-q)*t) + reading (3*q) t =
       reading (3*q) (3*t) := by
  let m := 3*q
  let r := t%m
  let k := t/m
  let l := t/3
  have h : t = r + m*k := (Int.emod_add_mul_ediv _ _).symm
  have hq' : 0 < m := by unfold m; omega
  have lo : 0 ≤ r := Int.emod_nonneg t (Int.ne_of_gt hq')
  have hi : r < m := Int.emod_lt_of_pos _ hq'
  have H := triple_reduced q r lo hi
  have hk : t = r + 3*q*k := h
  rw [shift k hk, shift (m:=3*q) (x:=3*t) (y:=3*r) (3*k) (by
    conv_lhs => rw [hk]
    ring)]
  have ht' : t = 1+3*l ∨ t = 2+3*l := by unfold l; omega
  rcases ht' with he | he
  · rw [shift (m:=3*q) (x:=(q+1)*t) (y:=r+q) (k+l) (by
      rw [add_mul, one_mul, show q*t = q*(1+3*l) by rw [← he]]
      conv_lhs => rhs; rw [hk]
      ring),
      shift (m:=3*q) (x:=(1-q)*t) (y:=r-q) (k-l) (by
        rw [sub_mul, one_mul, show q*t = q*(1+3*l) by rw [← he]]
        conv_lhs => lhs; rw [hk]
        ring)]
    exact H
  · rw [shift (m:=3*q) (x:=(q+1)*t) (y:=r-q) (k+l+1) (by
      rw [add_mul, one_mul, show q*t = q*(2+3*l) by rw [← he]]
      conv_lhs => rhs; rw [hk]
      ring),
      shift (m:=3*q) (x:=(1-q)*t) (y:=r+q) (k-l-1) (by
        rw [sub_mul, one_mul, show q*t = q*(2+3*l) by rw [← he]]
        conv_lhs => lhs; rw [hk]
        ring), add_comm (reading (3*q) (r-q))]
    exact H

theorem half_reduced (n r : ℤ) (hr : 0 < r) (hu : r < n) :
    reading (2*n) (n-2*r) = 2*reading n r + 2*reading n (-2*r) := by
  rw [inside hr.le hu]
  by_cases h : 2*r ≤ n
  · rw [shift (m:=n) (x:=-2*r) (y:=n-2*r) (-1) (by ring),
      inside (by omega) (by omega), inside (by omega) (by omega)]
    ring
  · rw [shift (m:=n) (x:=-2*r) (y:=2*n-2*r) (-2) (by ring),
      shift (m:=2*n) (x:=n-2*r) (y:=3*n-2*r) (-1) (by ring),
      inside (by omega) (by omega), inside (by omega) (by omega)]
    ring

theorem half (q t : ℤ) (hq : 0 < q) (ht : t%3 ≠ 0) (ho : t%2 = 1) :
    reading (2*(3*q)) ((3*q-2)*t) =
      2*reading (3*q) t + 2*reading (3*q) (-2*t) := by
  let r := t%(3*q)
  let k := t/(3*q)
  let l := t/2
  have h : t = r + 3*q*k := (Int.emod_add_mul_ediv _ _).symm
  have he : t = 1 + 2*l := by unfold l; omega
  have lo : 0 ≤ r := Int.emod_nonneg _ (by omega)
  have hi : r < 3*q := Int.emod_lt_of_pos _ (by omega)
  have hr : 0 < r := by
    rw [mul_assoc] at h
    omega
  rw [shift k h,
    shift (m:=3*q) (x:=-2*t) (y:=-2*r) (-2*k) (by
      conv_lhs => rw [h]
      ring),
    shift (m:=2*(3*q)) (x:=(3*q-2)*t) (y:=3*q-2*r) (l-k) (by
      rw [sub_mul, show 3*q*t = 3*q*(1+2*l) by rw [← he]]
      conv_lhs => rhs; rw [h]
      ring)]
  exact half_reduced (3*q) r hr hi

theorem third_conversion (q t : ℤ) (hq : 0 < q) (ht : t%3 ≠ 0) (ho : t%2 = 1) :
    let n := 3*q
    2*reading (2*n) ((n-2)*t) + reading (2*n) (2*(q+1)*t) +
      reading (2*n) (2*(1-q)*t) =
      2*(2*reading n (-2*t) + reading n t + reading n (3*t)) := by
  dsimp
  have hm : 0 < 3*q := by omega
  rw [half q t hq ht ho, mul_assoc 2 (q+1) t, mul_assoc 2 (1-q) t,
    double _ _ hm, double _ _ hm, ← triple q t hq ht]
  ring

end PairedEndpoints
