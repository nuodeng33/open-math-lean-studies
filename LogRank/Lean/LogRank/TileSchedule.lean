module

public import LogRank.TilePack

/-! An increasing number of parity samples with a summable quadratic cost. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Tile

open Finset Real
open scoped Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {n j k m : ℕ} {X Y G : Type} {L P : Submodule ℤ E} {x : X → E}

def copies (β : ℝ) (j : ℕ) : ℕ := ⌈8192/β⌉₊ * 3^j

def scale (j : ℕ) : ℝ := 8192*(3/2:ℝ)^j

variable {β : ℝ}

theorem scale_floor (j : ℕ) : 8192 ≤ scale j :=
  le_mul_of_one_le_right (by norm_num) (one_le_pow₀ (by norm_num))

theorem scale_credits (hb : 0 < β) (j : ℕ) :
    scale j ≤ (copies β j:ℝ) * (β * (1/2:ℝ)^j) := by
  have h := (div_le_iff₀ hb).mp (Nat.le_ceil (8192/β))
  unfold scale copies
  push_cast
  rw [show (3/2:ℝ) = 3 * (1/2) by norm_num, mul_pow]
  linarith only [mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (3:ℝ)^j * (1/2:ℝ)^j)]

theorem copies_total (hb : 0 < β) (hu : β ≤ 1) (m : ℕ) :
    (∑ j ∈ range m, (copies β j:ℝ)/4^j) ≤ 2^16 / β := by
  have he : (∑ j ∈ range m, (3/4:ℝ)^j) ≤ 4 := by
    linarith only [geom_sum_mul (3/4:ℝ) m, pow_nonneg (by norm_num : 0 ≤ (3/4:ℝ)) m]
  have hc : (⌈8192/β⌉₊:ℝ)*β ≤ 8193 := by
    have h := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 8192/β)).le
    linarith only [mul_le_mul_of_nonneg_right h hb.le,div_mul_cancel₀ (8192:ℝ) hb.ne',hu]
  rw [le_div_iff₀ hb]
  simp only [copies,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,mul_div_assoc,← div_pow,
    ← Finset.mul_sum]
  rw [mul_right_comm]
  exact (mul_le_mul hc he (by positivity) (by norm_num)).trans (by norm_num)

variable [FiniteDimensional ℝ E]

theorem Weak.discount (h : Weak L) (j : ℕ) :
    yieldAt L j * (scale j + 8192) ≤ scale j * (price L (j+1) - price L j) := by
  let s := (dim L:ℝ)*log 2
  have hd : 0 ≤ (2/3:ℝ)^j * s := by unfold s; positivity
  have ha : (2/3:ℝ)^j * s * scale j = 8192 * s := by
    unfold scale
    rw [mul_comm _ s, mul_mul_mul_comm, ← mul_pow]
    norm_num
    ring
  change (price L (j+1) - price L j - (2/3:ℝ)^j * s) * _ ≤ _
  have hb : price L (j+1) - price L j ≤ s := (h.increment j).2
  linarith only [hb,ha,hd]

end LogRank.Tile
