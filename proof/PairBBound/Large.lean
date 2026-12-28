module

public import PairBBound.Linear

/-! PAIR-CHARTS. Uniform bounds for the triangular real solution near a nonzero homogeneous column. -/
@[expose] public section
namespace MultiplicationBudget.PairBBound
open Filter Topology Set Polynomial
noncomputable section

namespace Mixed
variable (P : Mixed)
variable {R X Z x y z t ℓ δ : ℝ}

variable {M B : ℝ}

lemma small_prod {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) : |a*b| ≤ 1 := by
  rw [abs_mul]
  exact (mul_le_mul ha hb (abs_nonneg _) zero_le_one).trans_eq (one_mul _)

lemma denom_bounds (hw : |P.w| ≤ 2) (ht : |t| ≤ 1/8) (hℓ : |ℓ| ≤ 1) :
    3/4 ≤ P.denominator t ℓ ∧ P.denominator t ℓ ≤ 2 := by
  have hm : |ℓ*P.w*t| ≤ 1/4 := by
    rw [abs_mul,abs_mul]
    have h : |ℓ| * |P.w| ≤ 2 := (mul_le_mul hℓ hw (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    linarith only [mul_le_mul h ht (abs_nonneg _) (by norm_num)]
  unfold denominator
  exact ⟨by linarith only [(abs_le.mp hm).2],by linarith only [(abs_le.mp hm).1]⟩

lemma dx_bound (hw : |P.w| ≤ 2) (ht : |t| ≤ 1/8) (hℓ : |ℓ| ≤ 1)
    (h : |x-ℓ*P.first X| ≤ δ) : |P.dx X x t ℓ| ≤ 2*δ := by
  have he := (P.denom_bounds hw ht hℓ).1
  have hp : 0 < P.denominator t ℓ := by linarith
  rw [dx,abs_div,abs_neg,abs_of_pos hp,div_le_iff₀ hp]
  nlinarith only [h,mul_le_mul_of_nonneg_left he ((abs_nonneg _).trans h),(abs_nonneg _).trans h]

lemma bound_B (hw : |P.w| ≤ 2) (ht : |t| ≤ 1/8) (hℓ : |ℓ| ≤ 1)
    (h : |x-ℓ*P.first X| ≤ δ) (hs : δ ≤ 1)
    (hn : |P.m+2*P.w*X| ≤ M) :
    |P.m+2*P.w*(X+t*P.dx X x t ℓ)| ≤ M+8 := by
  rw [mul_add,←add_assoc]
  refine (abs_add_le ..).trans (add_le_add hn ?_)
  have hu := P.dx_bound hw ht hℓ h
  have ht' : |t| ≤ 1 := by linarith
  have htu : |t*P.dx X x t ℓ| ≤ 2 := by
    rw [abs_mul]
    exact (mul_le_mul ht' (show |P.dx X x t ℓ| ≤ 2 by linarith)
      (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  nlinarith only [mul_le_mul hw htu (abs_nonneg _) (by norm_num)]

lemma det_bound (hw : |P.w| ≤ 2) (ht : |t| ≤ 1/8) (hℓ : |ℓ| ≤ 1)
    (hj : |P.j| ≤ 1) (hl : |P.l| ≤ 1/4) (hb : |B| * |t| ≤ 1/8) :
    1/4 ≤ P.det t ℓ B := by
  have hv := (P.denom_bounds hw ht hℓ).1
  have hn : 3/4 ≤ 1-ℓ*P.l := by
    have hx := le_abs_self (ℓ*P.l)
    rw [abs_mul] at hx
    linarith only [hx,mul_le_mul hℓ hl (abs_nonneg _) zero_le_one]
  have hh : |(ℓ*P.j)*(ℓ*B*t)| ≤ 1/8 := by
    have he : |ℓ*B*t| ≤ 1/8 := by
      rw [mul_assoc,abs_mul,abs_mul]
      exact (mul_le_mul hℓ hb (by positivity) zero_le_one).trans_eq (one_mul _)
    rw [abs_mul]
    exact (mul_le_mul (small_prod hℓ hj) he (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  unfold det
  linarith only [(abs_le.mp hh).2,mul_le_mul hv hn (by norm_num) (by linarith)]

end Mixed

end
end MultiplicationBudget.PairBBound
