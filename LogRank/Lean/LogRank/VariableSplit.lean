module

public import LogRank.WeightedSeries

/-! The two branches can have arbitrarily unequal sizes. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Weighted

open BinaryGrowth ProductGrowth
variable {z x y a b : ℝ} {d k : ℕ}

theorem increment_pow (hx : 0 ≤ x) (hy : x ≤ y) (hz : 0 ≤ z) (k : ℕ) :
    (x+z)^k - x^k ≤ (y+z)^k - y^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have ht := sub_nonneg.mpr (pow_le_pow_left₀ hx (le_add_of_nonneg_right hz) k)
    have hh := mul_le_mul ih hy hx (ht.trans ih)
    have hu := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (add_nonneg hx hz) (add_le_add_left hy z) k) hz
    rw [pow_succ,pow_succ,pow_succ,pow_succ]
    linarith

theorem combine {n m : ℕ} (hz : 0 ≤ z) (he : 2 ≤ (1+z)^d)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hn : (n:ℝ) ≤ a^d) (hm : (m:ℝ) ≤ b^d)
    (hle : m ≤ n) : ((n:ℝ)+m) ≤ (a+z*b)^d := by
  let c := min a b
  have hc : 0 ≤ c := le_min ha hb
  have hv : (m:ℝ) ≤ c^d := by
    unfold c
    rcases le_total a b with h|h
    · rw [min_eq_left h]
      exact (Nat.cast_le.mpr hle).trans hn
    rwa [min_eq_right h]
  have hx := increment_pow hc (min_le_left a b) (mul_nonneg hz hc) d
  have hy := mul_le_mul_of_nonneg_right he (pow_nonneg hc d)
  rw [← mul_pow,add_mul,one_mul] at hy
  apply le_trans _ (pow_le_pow_left₀ (add_nonneg ha (mul_nonneg hz hc))
    (add_le_add_right (mul_le_mul_of_nonneg_left (min_le_right a b) hz) a) d)
  linarith

variable {X : Type} [Fintype X] {V : Space X}

theorem scalar (hz : 0 ≤ z) (d k : ℕ) (V : Space X) (h : Fintype.card X ≤ 1) :
    (Fintype.card X:ℝ) ≤ value z (series V) k ^ d := by
  cases isEmpty_or_nonempty X with
  | inl =>
    rw [Fintype.card_eq_zero,Nat.cast_zero]
    exact pow_nonneg (nonneg hz _ _) _
  | inr =>
    apply ((Nat.cast_le.mpr h).trans_eq Nat.cast_one).trans
    apply one_le_pow₀
    induction k with
    | zero =>
      rw [value]
      exact Nat.one_le_cast.mpr (by unfold series; rw [pow_zero]; exact dim_pos le_rfl)
    | succ k ih => exact ih.trans (inc hz _ _)

end LogRank.Weighted
