module

public import LogRank.ThermoRun

/-! Geometric word fees absorb the logarithmic number of layers. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Thermo

open Real Finset Square Square.Fast Square.Fast.Brook
open scoped Classical
variable {I J V : Type} [Fintype I] [Fintype J] [Fintype V]
    {d h m : ℕ} {C : ℝ} {q : FieldOf I}
variable {M : Matrix I (I × I) ℝ} {w ρ κ g σ b : I → ℝ}
    {r ε a : ℝ} {Q : FieldOf I} {H : I → FieldOf I}

def ratio (d : ℕ) (r : ℝ) := 128 * √(d:ℝ) / r

def fee (d m : ℕ) (r : ℝ) (h : ℕ) := 2^19 * ((m:ℝ)+2) * (ratio d r)^h

theorem fee_sq (m d h : ℕ) (r : ℝ) :
    (2^12*((m:ℝ)+2)^2)*((2^12*8^h*2*1*(4/r)^h)^2*(8^h*(d:ℝ)^h)) ≤
      (fee d m r h)^2 := by
  calc
    _ = (2^19*((m:ℝ)+2))^2 * (8^2 * (4/r)^2 * (8*(d:ℝ)))^h := by
      simp only [mul_pow,← pow_mul]
      ring
    _ ≤ _ := by
      rw [fee,mul_pow _ ((ratio d r)^h),← pow_mul _ h,mul_comm h 2,pow_mul _ 2 h]
      refine mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) ?_ h) (sq_nonneg _)
      rw [ratio,div_pow,div_pow,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _),
        ← mul_div_assoc,div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (by linarith only [Nat.cast_nonneg (α := ℝ) d])
        (sq_nonneg _)

theorem Run.ratio_pos (x : Run M w ρ κ g d m r ε) : 0 < ratio d r := by
  have := x.deg
  have := x.radius
  unfold ratio
  positivity

theorem Run.ratio_le (x : Run M w ρ κ g d m r ε) :
    (2^19*((m:ℝ)+2))*(2 * ratio d r) ≤ ε/16 := by
  rw [ratio,← mul_div_assoc,← mul_div_assoc,div_le_div_iff₀ x.radius (by norm_num)]
  have hs := mul_nonneg x.err.le x.radius.le
  linarith only [x.scale,hs]

theorem Run.ratio_half (x : Run M w ρ κ g d m r ε) : ratio d r ≤ 1/2 := by
  have h := x.ratio_le
  have hn := mul_nonneg (Nat.cast_nonneg (α := ℝ) m) x.ratio_pos.le
  linarith only [h,hn,x.small]

theorem Run.sum_ratio (x : Run M w ρ κ g d m r ε) (n : ℕ) :
    ∑ h ∈ range n, (ratio d r)^(h+1) ≤ 2 * ratio d r := by
  induction n with
  | zero => simpa using mul_nonneg (by norm_num : (0:ℝ) ≤ 2) x.ratio_pos.le
  | succ n ih =>
    rw [sum_range_succ']
    simp only [pow_succ _ (_+1),← Finset.sum_mul,Nat.zero_add,pow_one]
    have hh := mul_le_mul_of_nonneg_right x.ratio_half x.ratio_pos.le
    linarith only [hh,mul_le_mul_of_nonneg_right ih x.ratio_pos.le]

theorem Run.sum_fee (x : Run M w ρ κ g d m r ε) (n : ℕ) :
    ∑ h ∈ range n, fee d m r (h+1) ≤ ε/16 := by
  simp only [fee,← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left (x.sum_ratio n) (by positivity)).trans x.ratio_le

end LogRank.Thermo
