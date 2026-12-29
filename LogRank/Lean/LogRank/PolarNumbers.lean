module

public import LogRank.PolarStep

/-! A single choice or two opposite choices enlarge the sum surplus by a fixed factor. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Polar

open Finset Matrix LogRankConjecture Relay
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}

variable {a b : ℝ}

def grow (a : ℝ) := 1-(1-a)*(1-a)

theorem grow_pos (ha : 0 ≤ a) (hb : a ≤ 1) : 0 ≤ grow a := by
  unfold grow
  nlinarith only [ha,mul_le_mul_of_nonneg_left hb ha]

theorem gap (a b : ℝ) : 1-grow a-b*b = (1-a-b)*(1+(b-a)) := by
  unfold grow
  ring

theorem separates (hs : 1/8 ≤ a+b) (hd : b-a ≤ 1/32)
    (hm : a+b ≤ 1) (hab : a ≤ b) : 1/32 ≤ grow a-b*b := by
  unfold grow
  nlinarith only [mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr hm),
    hs,hd,mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hd)]

theorem double_gap (hs : 1/8 ≤ a+b) (hd : b-a ≤ 1/32)
    (hm : a+b < 1) (hab : a ≤ b) :
    (1-a-b)*(33/32) ≤ 1-grow (b*b)-grow a*grow a := by
  have h : 1-a-b ≤ 1-b*b-grow a := by
    have hw := mul_nonneg (show 0 ≤ 1-a-b by linarith) (sub_nonneg.mpr hab)
    linarith only [gap a b,hw]
  rw [gap]
  exact mul_le_mul h (by linarith [separates hs hd hm.le hab]) (by norm_num)
    (by linarith)

end LogRank.Polar
