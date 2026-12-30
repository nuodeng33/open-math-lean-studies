module

public import LogRank.DoubleMarkStrong

/-! A summable length weight for truncated concatenation. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Sobolev

open Finset Real
open scoped Classical
open Equiv Matrix Jet Compression
open scoped ComplexConjugate
variable {Z : Type} [Fintype Z] {d k h s N : ℕ}
    {f v : Coef Z d} {t η X b ξ ρ : ℝ} {G H P B : Op Z d}

def w (n : ℕ) : ℝ := ((n:ℝ)+1)^2/4^n
def ratio (i j : ℕ) := w (i+j)*((w i)⁻¹*(w j)⁻¹)
def tail (i : ℕ) : ℝ := 1/((i:ℝ)+1)^2

theorem w_pos (n : ℕ) : 0 < w n := by unfold w; positivity

theorem w_small (n : ℕ) : w n ≤ 1 := by
  apply div_le_one_of_le₀ _ (by positivity)
  have h : (n:ℝ)+1 ≤ 2^n := by exact_mod_cast (show n+1 ≤ 2^n from Nat.lt_two_pow_self)
  apply (pow_le_pow_left₀ (by positivity) h 2).trans_eq
  rw [← pow_mul,Nat.mul_comm,pow_mul]
  norm_num

theorem w_inv {n : ℕ} (hn : n ≤ d) : (w n)⁻¹ ≤ 4^d := by
  rw [w,inv_div]
  exact (div_le_self (by positivity) (one_le_pow₀ (le_add_of_nonneg_left
    (Nat.cast_nonneg n)))).trans (pow_le_pow_right₀ (by norm_num) hn)

theorem ratio_pos (i j : ℕ) : 0 ≤ ratio i j :=
  mul_nonneg (w_pos _).le (mul_nonneg (inv_nonneg.mpr (w_pos _).le)
    (inv_nonneg.mpr (w_pos _).le))

theorem ratio_eq (i j : ℕ) :
    ratio i j = (((i:ℝ)+j+1)/(((i:ℝ)+1)*(j+1)))^2 := by
  rw [ratio,w,w,w,Nat.cast_add,pow_add,inv_div,inv_div]
  field_simp

theorem ratio_le (i j : ℕ) : ratio i j ≤ 1 := by
  rw [ratio_eq]
  apply pow_le_one₀ (by positivity)
  exact div_le_one_of_le₀ (by nlinarith [show 0 ≤ (i:ℝ)*j by positivity]) (by positivity)

theorem ratio_tail (i j : ℕ) : ratio i j ≤ 2*(tail i+tail j) := by
  rw [ratio_eq,tail,tail]
  have h : ((i:ℝ)+j+1)/(((i:ℝ)+1)*(j+1)) ≤ 1/((i:ℝ)+1)+1/((j:ℝ)+1) := by
    field_simp
    linarith
  apply (pow_le_pow_left₀ (by positivity) h 2).trans
  rw [show 1/((i:ℝ)+1)^2=(1/((i:ℝ)+1))^2 by rw [div_pow,one_pow],
    show 1/((j:ℝ)+1)^2=(1/((j:ℝ)+1))^2 by rw [div_pow,one_pow]]
  nlinarith only [sq_nonneg (1/((i:ℝ)+1)-1/((j:ℝ)+1))]

theorem tail_sum (n : ℕ) :
    ∑ i ∈ range n, tail i ≤ 2 - 2/((n:ℝ)+1) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [sum_range_succ,Nat.cast_succ,tail]
    apply (add_le_add_left ih _).trans
    field_simp
    nlinarith [Nat.cast_nonneg (α := ℝ) n]

end LogRank.Square.Fast.Sobolev
