import TateRackRatioMass

namespace TateRack

structure Scale (m i : ℕ) (a t u : ℝ) : Prop where
  size : 4 ≤ m
  degree : 2 ≤ i
  scale : 0 < t
  small : t ≤ 1
  price : 0 < a
  floor : a ≤ 2*m*t^i
  ceiling : m*t^i ≤ a
  extra : 0 ≤ u
  light : 2*m*u ≤ 1
  small_pair : a ≤ 1/2
  regime : i = 2 ∨ (3^i * 2^(i-2) * a^2 ≤ 2 ∧ 6*t^2 ≤ 1 ∧ 2*i ≤ m*t^2)

variable {q m i : ℕ} {a t u : ℝ}

theorem scaled_fit (h : Scale m i a t u) (hq : m ≤ 2*q) (hb : q ≤ m) : Fit q i t := by
  have ht := h.scale
  have hs := h.size
  have hu : (q:ℝ)*t^i ≤ a :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hb) (by positivity)).trans h.ceiling
  have he : (m:ℝ) ≤ 2*q := by exact_mod_cast hq
  refine ⟨by omega, h.degree, ?_⟩
  rcases h.regime with rfl|⟨ha,hb',hi⟩
  · exact Or.inl ⟨rfl, hu.trans h.small_pair⟩
  · refine Or.inr ⟨?_,hb',?_⟩
    · exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hu _) (by positivity)).trans ha
    · linarith only [hi, mul_le_mul_of_nonneg_right he (sq_nonneg t)]

theorem every_cut (h : Scale m i a t u) (hq : m ≤ 2*q) (hb : q ≤ m) :
    a^2 * (1+t^2+u)^q ≤ 1024 * takeWeight q i t := by
  have ht := h.scale
  have he : (m:ℝ) ≤ 2*q := by exact_mod_cast hq
  apply uniform_lower (scaled_fit h hq hb) ht h.small h.extra _ h.price.le
  · linarith only [h.floor, mul_le_mul_of_nonneg_right he (pow_nonneg ht.le i)]
  · have he' : (q:ℝ) ≤ m := by exact_mod_cast hb
    linarith only [h.light, mul_le_mul_of_nonneg_right he' h.extra]

end TateRack
