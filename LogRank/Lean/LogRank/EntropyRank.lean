module

public import LogRank.ResidualRank

/-! An exact spectral barrier for the entropy criterion. The
estimate also works with arbitrary real comparison matrices. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Signal

open Finset LogRank.Positive
variable {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    {W : X → Y → ℝ} {p u : X → ℝ} {q v : Y → ℝ}
    {f : X → Y → Bool} {b : Bool} {H : ℕ}

theorem discriminant_bound {a z r : ℝ} (hz : 0 ≤ z) (hr : 0 ≤ r)
    (ht : ∀ c : ℝ, 2*a*c ≤ r + z*c^2) : a^2 ≤ r*z := by
  rcases hz.eq_or_lt with he|he
  · by_cases hx : a = 0
    · rw [hx]; exact (by simpa using mul_nonneg hr hz)
    have hh := ht ((r+1)/(2*a))
    rw [← he,mul_div_cancel₀ _ (by exact mul_ne_zero (by norm_num) hx)] at hh
    linarith only [hh]
  have hh := ht (a/z)
  field_simp at hh
  linarith only [hh]

theorem Restrained.proxy_bound (e : Restrained f b p q H)
    (hp : Law p) (hq : Law q) (h : ∀ x, 0 < p x) (k : ∀ y, 0 < q y)
    (hi : 0 < interaction (bad f b) p q) (Z : X → Y → ℝ) :
    ((H:ℝ)*expectation (Z * residual (bad f b) p q) p q)^2 ≤
      interaction (bad f b) p q ^ 2 * (Matrix.of Z).rank * expectation (Z*Z) p q := by
  have hm : 0 ≤ expectation (Z*Z) p q := by
    rw [total_second hp hq]
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  let s := interaction (bad f b) p q
  have hs : 0 < s := hi
  have ht (c : ℝ) : 2*((H:ℝ)*expectation (Z * residual (bad f b) p q) p q)*c ≤
      s * (Matrix.of Z).rank + s * expectation (Z*Z) p q * c^2 := by
    unfold s
    linarith only [e.quadratic hp hq h k hi Z c]
  exact (discriminant_bound (mul_nonneg hs.le hm) (by positivity) ht).trans_eq
    (by unfold s; ring)

theorem Restrained.rank_energy (e : Restrained f b p q H)
    (hp : Law p) (hq : Law q) (h : ∀ x, 0 < p x) (k : ∀ y, 0 < q y)
    (hi : 0 < interaction (bad f b) p q) :
    (H:ℝ)^2 ≤ (bitMatrix f).rank * interaction (bad f b) p q := by
  have hh := e.proxy_bound hp hq h k hi (residual (bad f b) p q)
  rw [interaction_square hp hq,mul_pow,mul_comm ((H:ℝ)^2),mul_assoc] at hh
  exact (le_of_mul_le_mul_left hh (by positivity)).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (residual_rank hp q f b)) hi.le)

end LogRank.Signal
