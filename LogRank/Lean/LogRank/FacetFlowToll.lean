module

public import LogRank.FacetFlowReserve

/-! The mass scale for a prescribed response. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.FacetFlow

open Finset Real
open scoped Classical
open Matrix Moment Compression
variable {I J H L Z Y : Type} [Fintype I] [Fintype J] [Fintype H] [Fintype L] [Fintype Z]
    {U V T : Finset Y} {k s a m : ℝ}


theorem boost (hk : 1 ≤ k) {d e : ℕ} {u : ℝ} (hu : u ≤ k)
    (he : d < e) : u * k^d ≤ k^e :=
  (mul_le_mul_of_nonneg_right hu (pow_nonneg (zero_le_one.trans hk) d)).trans
    (by rw [← pow_succ']; exact pow_le_pow_right₀ hk he)

def toll (H L : Type) [Fintype H] [Fintype L] (k s : ℝ) : ℝ :=
  (Fintype.card H : ℝ) * Fintype.card L * s^2 / k^25

theorem toll_pos [Nonempty H] [Nonempty L] (hk : 0 < k) (hs : 0 < s) :
    0 < toll H L k s := by unfold toll; positivity

theorem toll_gain (hk : 100 ≤ k) (hs : 0 < s) (h : s ≤ 16 * a) (hm : 0 < m) :
    toll H L k s * (1/m) ≤ (Fintype.card H : ℝ) * Fintype.card L * a^2 / (m*k^17) := by
  have hp : 0 < k := by linarith
  have hh := pow_le_pow_left₀ hs.le h 2
  rw [mul_pow] at hh
  have h2 : (16:ℝ)^2 ≤ k^8 :=
    (pow_le_pow_left₀ (by norm_num) (show (16:ℝ) ≤ k by linarith) 2).trans
      (pow_le_pow_right₀ (by linarith : 1 ≤ k) (by decide))
  have hi := hh.trans (mul_le_mul_of_nonneg_right h2 (sq_nonneg a))
  unfold toll
  rw [show (25:ℕ) = 8+17 by decide,pow_add]
  calc
    _ ≤ (Fintype.card H : ℝ) * Fintype.card L * (k^8*a^2) / (k^8*k^17) * (1/m) := by
      gcongr
    _ = _ := by field_simp

theorem toll_cap [Nonempty H] [Nonempty L] (hk : 100 ≤ k) (hs : 0 < s)
    {Q : Matrix Z (H × L) ℝ}
    (h : Angle.mass Q ≤ (Fintype.card H : ℝ) * Fintype.card L * s^2 / k^1596) :
    Angle.mass Q / toll H L k s ≤ 1 / (100 * k^1300) := by
  have hp : 0 < k := by linarith
  apply (div_le_div_of_nonneg_right h (toll_pos hp hs).le).trans
  calc
    _ = 1 / k^1571 := by
      unfold toll
      rw [show (1596:ℕ) = 25+1571 by decide,pow_add]
      field_simp
    _ ≤ _ := one_div_le_one_div_of_le (by positivity) (boost (by linarith) hk (by decide))

theorem toll_floor (hk : 100 ≤ k) (hl : 1 / k^1202 ≤ s) :
    1 / k^1300 + 1 / (100*k^1300) ≤ s/2 := by
  have hp : 0 < k := by linarith
  have h1 : 1 / (100*k^1300) ≤ 1 / k^1300 :=
    one_div_le_one_div_of_le (by positivity) (le_mul_of_one_le_left (by positivity) (by norm_num))
  have h2 : 4 / k^1300 ≤ 1 / k^1202 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    exact boost (by linarith) (by linarith) (by decide)
  rw [show (4:ℝ) / k^1300 = 4*(1 / k^1300) by ring] at h2
  linarith only [h1,h2,hl]

end LogRank.FacetFlow
