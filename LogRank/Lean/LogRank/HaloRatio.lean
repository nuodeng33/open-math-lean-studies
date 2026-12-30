module

public import LogRank.HaloEntries

/-! Price of the combined representation, including perfect inputs. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Halo

open Finset Real
open scoped Classical
open Matrix LogRankConjecture
variable {X Y I J : Type} {n d r : ℕ} {f : X → Y → Bool}
variable {E O G H : Matrix X X ℝ}
variable {a b s t : ℝ}

theorem slope (ha : b ≤ a) (hb : 0 ≤ b) (d : ℕ) :
    2 * (d : ℝ) * b * (a-b)^d ≤ (a-b) * ((a+b)^d - (a-b)^d) := by
  have hr : 0 ≤ a-b := sub_nonneg.mpr ha
  induction d with
  | zero => simp
  | succ d ih =>
    have hp : 0 ≤ (a-b) * ((a+b)^d - (a-b)^d) :=
      mul_nonneg hr (sub_nonneg.mpr (pow_le_pow_left₀ hr (by linarith) d))
    push_cast
    rw [pow_succ, pow_succ]
    linear_combination (a-b) * ih + 2 * b * hp

def price (a b : ℝ) (d : ℕ) : ℝ := evenMass a b d / oddMass a b d

theorem price_min (hb : 0 < b) (ha : b ≤ a) (hd : 0 < d) : 1 ≤ price a b d :=
  (one_le_div (odd_pos hb ha hd)).mpr (even_ge_odd ha d)

theorem price_upper (hb : 0 < b) (ha : b ≤ a) (hd : 0 < d) :
    price a b d ≤ 1 + (a-b) / (d * b) := by
  have hp := odd_pos hb ha hd
  rw [price, div_le_iff₀ hp, add_mul, one_mul, ← sub_le_iff_le_add', gap, div_mul_eq_mul_div]
  rw [le_div_iff₀ (by positivity : 0 < (d:ℝ) * b)]
  unfold oddMass
  linarith [slope ha hb.le d]

theorem price_closed (r d : ℕ) :
    price (r+1) 1 d = (((r:ℝ)+2)^d + r^d) / ((r+2)^d - r^d) := by
  unfold price evenMass oddMass
  rw [show (r:ℝ)+1+1 = r+2 by ring, add_sub_cancel_right]
  exact div_div_div_cancel_right₀ (by norm_num : (2:ℝ) ≠ 0) _ _

theorem price_nat (r : ℕ) (hd : 0 < d) : price (r+1) 1 d ≤ 1 + (r:ℝ) / d := by
  simpa using price_upper (by norm_num : (0:ℝ) < 1)
    (by simp : (1 : ℝ) ≤ r+1) hd

end LogRank.Halo
