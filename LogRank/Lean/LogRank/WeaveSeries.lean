module

public import LogRank.WeaveCount

/-! Geometric bounds on misplaced letters, with the cost of the shorter readout included. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Weave

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Real BlockTilt
variable {s t c₀ d₀ ρ : ℝ}

theorem tail (h₀ : 0 ≤ ρ) (h₁ : ρ ≤ 1/4) (m : ℕ) :
    ∑ j ∈ range m, ρ^(j+1) ≤ 4*ρ/3 := by
  induction m with
  | zero => simp; positivity
  | succ m ih =>
    rw [sum_range_succ']
    simp_rw [pow_succ ρ (_+1)]
    rw [← sum_mul,pow_one]
    nlinarith only [mul_le_mul_of_nonneg_right ih h₀, mul_le_mul_of_nonneg_right h₁ h₀]

theorem cast_choose (m n : ℕ) : (m.choose n:ℝ) ≤ (m:ℝ)^n := by
  exact_mod_cast Nat.choose_le_pow m n

theorem self_sum (h : (m:ℝ) * n * t^2 ≤ ρ) (h₀ : 0 ≤ ρ) (h₁ : ρ ≤ 1/4) :
    (∑ j ∈ range (min m n + 1), (m.choose (m-j):ℝ) * n.choose j * (t^2)^j)
      ≤ 1+4*ρ/3 := by
  have he (j : ℕ) (hj : j ∈ range (min m n + 1)) :
      (m.choose (m-j):ℝ) * n.choose j * (t^2)^j ≤ ρ^j := by
    rw [Nat.choose_symm ((le_min_iff.mp (Nat.le_of_lt_succ (mem_range.mp hj))).1)]
    apply le_trans _ (pow_le_pow_left₀ (by positivity : 0 ≤ (m:ℝ)*n*t^2) h j)
    rw [mul_pow,mul_pow]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (cast_choose m j) (cast_choose n j) (by positivity) (by positivity))
      (by positivity)
  apply (sum_le_sum he).trans
  rw [sum_range_succ',pow_zero,add_comm]
  exact add_le_add_right (tail h₀ h₁ _) _

theorem weigh_choose {j : ℕ} (hj : j ≤ m) :
    ((m+1).choose (m-j):ℝ) * (j+1:ℝ) = (m+1:ℝ)*m.choose j := by
  have hu : (m+1).choose (m-j) = (m+1).choose (j+1) := by
    rw [show m-j=m+1-(j+1) by omega,Nat.choose_symm (by omega)]
  rw [hu]
  exact_mod_cast (Nat.add_one_mul_choose_eq m j).symm

theorem weigh_space {j : ℕ} (hj : j ≤ m) :
    (m+1:ℝ) ≤ (j+1:ℝ)*((↑(m-j):ℝ)+1) := by
  have hh : m+1 ≤ (j+1)*(m-j+1) := by
    rw [Nat.succ_mul,Nat.mul_succ]
    omega
  exact_mod_cast hh

end LogRank.Weave
