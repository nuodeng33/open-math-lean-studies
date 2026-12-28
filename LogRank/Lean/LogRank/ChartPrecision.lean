module

public import LogRank.VolumeChart

/-! The precision needed for the constant-coefficient effect
has polynomial cost in the binary rank height. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Charts

open Finset Matrix Saddle
variable {X Y Z I J : Type} {r n m k d : ℕ} {F : Matrix X Y ℝ} {a : X → Vec r}

open Paths
variable {t : ℝ}

open Corners
variable {x y : X}

def resolution (r : ℕ) := 24*height r

theorem res_pos (r : ℕ) : 0 < resolution r := Nat.mul_pos (by decide) (height_pos _)

theorem height_small (r : ℕ) :
    height (count r (resolution r)+1) ≤ 9*height r := by
  let h := height r
  have hh : 0 < h := height_pos _
  have hc : count r (resolution r)+1 ≤ 2^(2*h+6) := by
    have hu := lt_two_height r
    have hv : h ≤ 2^h := (by linarith [Grid.twice_le_pow h])
    have ht : 2*resolution r+1 ≤ 64*2^h := by
      unfold resolution
      change 2*(24*h)+1 ≤ _
      omega
    have he := Nat.mul_lt_mul_of_pos_right hu (by positivity : 0 < 2*resolution r+1)
    apply he.trans_le
    rw [pow_add _ (2*h),two_mul h,pow_add]
    exact (Nat.mul_le_mul_left (2^h) ht).trans_eq (by ring)
  have he := height_mono hc
  rw [show height (2^(2*h+6)) = 2*h+6+1 by rw [height,Nat.log_pow (by decide)]] at he
  change _ ≤ 9*h
  omega

theorem bits_small (r : ℕ) : bits r (resolution r) ≤ 100000*height r^4 := by
  have hh := height_small r
  apply (Nat.mul_le_mul hh
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ hh) _)).trans
  have hp := Nat.one_le_pow 3 (height r) (height_pos _)
  unfold resolution
  nlinarith only [Nat.mul_le_mul_left (height r) hp,Nat.zero_le (height r)]

theorem near_square (hh : ∀ j, |a x j-a y j| ≤ 3/resolution r) :
    2*rate r*separation (a x) (a y) ≤ 1/16 := by
  have h := sum_le_sum (s := univ) fun i _ =>
    sq_le_sq.mpr ((hh i).trans (le_abs_self _))
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  apply (mul_le_mul_of_nonneg_left h (mul_nonneg zero_le_two (rate_nn r))).trans
  have ht : (r:ℝ) ≤ 2^height r := by exact_mod_cast (lt_two_height r).le
  have hv : (0:ℝ) < height r := by exact_mod_cast height_pos r
  simp only [rate,scale,resolution,Nat.cast_mul,Nat.cast_ofNat]
  field_simp
  linarith

end LogRank.Charts
