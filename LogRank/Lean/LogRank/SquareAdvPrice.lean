module

public import LogRank.SquareAdvGrade

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square

open Equiv Finset Matrix
open Jet Compression

variable {Z L I : Type} [Fintype Z] [Fintype L] [Fintype I] {d n : ℕ}

/-- A read using exactly n slots costs at most n^d in norm for n positive. -/
def slotPrice (d n : ℕ) : ℝ := ((max 1 (n:ℝ))^d)^2

theorem slotPrice_ge (d n : ℕ) : 1 ≤ slotPrice d n :=
  one_le_pow₀ (one_le_pow₀ (le_max_left _ _))

theorem slotPrice_le {d n : ℕ} (hs : n ≤ d) : slotPrice d n ≤ cutFee d := by
  have h : max 1 (n:ℝ) ≤ 2^d :=
    max_le (one_le_pow₀ (by norm_num))
      (by exact_mod_cast hs.trans (Nat.lt_two_pow_self (n := d)).le)
  rw [slotPrice,← pow_mul,Nat.mul_comm,pow_mul,cutFee]
  have he : ((2:ℝ)^d)^2 = 4^d := by
    rw [← pow_mul,Nat.mul_comm,pow_mul]
    norm_num
  rw [← he]
  exact pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀
    (zero_le_one.trans (le_max_left _ _)) h _) _

theorem dilate_energy (n : ℕ) (p : Key Z d → ℝ) :
    en (dilate n p) ≤ slotPrice d n * en p := by
  rw [en_sum,en_sum,mul_sum]
  refine sum_le_sum fun a _ => ?_
  rw [dilate,mul_pow,slotPrice]
  have hh : (n:ℝ)^a.val.length ≤ (max 1 (n:ℝ))^d :=
    (pow_le_pow_left₀ (by positivity) (le_max_right _ _) _).trans
      (pow_le_pow_right₀ (le_max_left _ _) a.property)
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hh _) (sq_nonneg _)

theorem read_price {H : Matrix (Key Z d) L ℝ} (hc : Moment.Contractive H)
    (p : Key Z d → ℝ) (s : ℕ) : en (read H p s) ≤ slotPrice d s * en p :=
  (read_grade hc p s).trans (dilate_energy _ _)

theorem measure_price (H : Matrix (Key Z d) L ℝ) (p : Matrix (Key Z d) I ℝ)
    (hc : Moment.Contractive H) (s : ℕ) :
    measure H p s ≤ slotPrice d s * Angle.mass p := by
  rw [measure,mass_cols,mul_sum]
  exact sum_le_sum fun _ _ => read_price hc _ _

end LogRank.Square
