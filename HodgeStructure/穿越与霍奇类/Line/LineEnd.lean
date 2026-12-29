import LineVolume
import LineRecord

noncomputable section
namespace LineCost
open Matrix

set_option synthInstance.maxSize 512

theorem quadratic (P G : Matrix Input Input ℝ) (hg : G.det = -2)
    (he : Pᵀ * G * P = totalGram) {d c : ℝ}
    (a : Record 18 d (2 * P.det * c)) :
    0 ≤ d ∧ (2:ℝ)^36 * 251250 * c^2 ≤ d^2 := by
  have h := estimate a
  have hz := abs_nonneg (2 * P.det * c)
  have q := pow_le_pow_left₀ (by linarith : 0 ≤ 5 * |2 * P.det * c|) h 2
  rw [mul_pow,sq_abs,mul_pow (2 * P.det),realVolume P G hg he] at q
  exact ⟨by linarith,by nlinarith only [q]⟩

theorem round (d c : ℤ) (hd : 0 ≤ d) (hc : c ≠ 0)
    (hm : (d - 1024*c) % 2048 = 0) (hq : (2:ℤ)^36 * 251250 * c^2 ≤ d^2) :
    131400704 ≤ d ∧ (c % 2 = 0 → 262799360 ≤ d) := by
  have aux (h2 : 2 ≤ c ∨ c ≤ -2) : 262798542 < d := by
    have h : 4 ≤ c^2 := by rcases h2 with r|r <;> nlinarith
    by_contra! hle
    nlinarith
  by_cases low : c = 1 ∨ c = -1
  · have h : 1 ≤ c^2 := by rcases low with r|r <;> nlinarith
    have hl : 131399271 < d := by
      by_contra! hle
      nlinarith
    omega
  · have := aux (by omega)
    omega

theorem integralBound (P G : Matrix Input Input ℝ) (hg : G.det = -2)
    (he : Pᵀ * G * P = totalGram) {d c : ℤ} (hc : c ≠ 0)
    (hm : (d - 1024*c) % 2048 = 0)
    (a : Record 18 (d:ℝ) (2 * P.det * (c:ℝ))) :
    131400704 ≤ d ∧ (c % 2 = 0 → 262799360 ≤ d) := by
  obtain ⟨hd,hq⟩ := quadratic P G hg he a
  exact round d c (by exact_mod_cast hd) hc hm (by exact_mod_cast hq)

end LineCost
