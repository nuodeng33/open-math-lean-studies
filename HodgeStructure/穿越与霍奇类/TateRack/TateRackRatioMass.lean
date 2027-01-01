import TateRackLower

namespace TateRack

variable {q i : ℕ} {a t u : ℝ}

theorem peel (hq : 2 ≤ q) (ht : 0 < t) (ht' : t ≤ 1) :
    (1+t^2)^q ≤ 4*(1+t^2)^(q-2) := by
  have hw : (1+t^2)^2 ≤ 4 := by
    have hh : 1+t^2 ≤ 2 := by nlinarith
    nlinarith
  have hp := mul_le_mul_of_nonneg_right hw (show 0 ≤ (1+t^2)^(q-2) by positivity)
  rwa [← pow_add, Nat.add_sub_of_le hq] at hp

theorem local_ratio (h : Fit q i t) (ht : 0 < t) (ht' : t ≤ 1)
    (hu : 0 ≤ u) (hn : 2*q*u ≤ 1) :
    (q*t^i)^2 * (1+t^2+u)^q ≤ 64 * takeWeight q i t := by
  have hc := comparison (t := t) hu hn
  have hp : (1+t^2+u)^q ≤ 8 * (1+t^2)^(q-2) := by
    linarith only [hc, peel h.size ht ht']
  have hm := mul_le_mul_of_nonneg_left hp (sq_nonneg (q*t^i))
  linarith only [hm, weighted h ht]

theorem uniform_lower (h : Fit q i t) (ht : 0 < t) (ht' : t ≤ 1)
    (hu : 0 ≤ u) (hn : 2*q*u ≤ 1) (ha : 0 ≤ a) (hb : a ≤ 4*q*t^i) :
    a^2 * (1+t^2+u)^q ≤ 1024 * takeWeight q i t := by
  have hs : a^2 ≤ 16*(q*t^i)^2 := calc
    _ ≤ (4*q*t^i)^2 := pow_le_pow_left₀ ha hb _
    _ = _ := by ring
  have hm := mul_le_mul_of_nonneg_right hs (show 0 ≤ (1+t^2+u)^q by positivity)
  linarith only [hm, local_ratio h ht ht' hu hn]

end TateRack
