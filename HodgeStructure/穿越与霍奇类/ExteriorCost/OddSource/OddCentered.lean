import OddWords

namespace OddSource

theorem center {m : ℤ} (hm : 0 < m) (x : ℤ) :
    ∃ k : ℤ, (m ∣ x - k) ∧ 2*|k| ≤ m := by
  have hh := Int.emod_add_mul_ediv x m
  have hn := Int.emod_nonneg x hm.ne'
  have hl := Int.emod_lt_of_pos x hm
  by_cases h : 2 * (x % m) ≤ m
  · refine ⟨x % m, ⟨x / m, by omega⟩, ?_⟩
    rw [abs_of_nonneg hn]
    exact h
  · refine ⟨x % m - m, ⟨x / m + 1, ?_⟩, ?_⟩
    · rw [mul_add, mul_one]
      omega
    · rw [abs_of_nonpos (by omega)]
      omega

theorem offset {a m d g t : ℤ} (hg : g = (a.gcd m : ℤ))
    (hd : g ∣ d) (ht : g*t=m) (hp : 0 < t) :
    ∃ k : ℤ, m ∣ d - a*k ∧ 2*|k| ≤ t := by
  obtain ⟨r, hr⟩ := hd
  obtain ⟨c,hc⟩ := (show g ∣ a by rw [hg]; exact Int.gcd_dvd_left _ _)
  obtain ⟨k,⟨v,hv⟩,hlen⟩ := center hp (a.gcdA m * r)
  refine ⟨k, ⟨a.gcdB m * r + c*v, ?_⟩, hlen⟩
  have hb : g = a * a.gcdA m + m * a.gcdB m := hg.trans (Int.gcd_eq_gcd_ab ..)
  calc
    d - a*k = (a * a.gcdA m + m * a.gcdB m)*r - a*k := by rw [hr, ← hb]
    _ = m*(a.gcdB m * r) + a*(a.gcdA m*r-k) := by ring
    _ = m*(a.gcdB m * r) + (g*c)*(t*v) := by rw [hv, ← hc]
    _ = m*(a.gcdB m * r) + g*t*(c*v) := by ring
    _ = m*(a.gcdB m*r + c*v) := by rw [ht, mul_add]

theorem centerPair {a b : ℤ} (h : (a.gcd b : ℤ) = 1) (hb : 0 < b) :
    ∃ x y : ℤ, a*x+b*y=1 ∧ 2*|x| ≤ b := by
  obtain ⟨x,⟨y,hy⟩,hx⟩ := offset (d := 1) h.symm (by simp) (one_mul b) hb
  exact ⟨x,y,by omega,hx⟩

theorem smallDivisor {a m : ℤ} (hm : 0 < m) (ha : ¬m ∣ a) :
    0 < (a.gcd m : ℤ) ∧ (a.gcd m : ℤ) < m := by
  have hpos := Int.gcd_pos_of_ne_zero_right a hm.ne'
  have hle := Int.gcd_le_right a hm
  have hg := Int.gcd_dvd_left a m
  have hne : (a.gcd m : ℤ) ≠ m := by
    intro h
    exact ha (h ▸ hg)
  omega

end OddSource
