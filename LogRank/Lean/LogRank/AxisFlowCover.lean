module

public import LogRank.AxisFlowDiagonal
public import LogRank.AxisFlowLower

/-! Dominate one full multiplier Gram by the selected packet and an explicit terminal error. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.AxisFlow

open Finset Matrix Jet Compression Square Square.Fast Square.Fast.Brook Real
open scoped Classical
variable {I J Z : Type} [Fintype I] [Fintype J] [Fintype Z]
    {V : Matrix I J ℝ} {F : Matrix I I ℝ}
    {a N i o h : ℕ} {κ t n : ℝ}

theorem j_mono (V : Matrix I J ℝ) (a : ℕ) (κ : ℝ) (htn : t ≤ n) (k : I) :
    j V a κ t k ≤ j V a κ n k := by
  have h : x V a κ t k ^ 2 ≤ x V a κ n k ^ 2 := by
    rw [x_sq,x_sq,mul_pow,mul_pow κ]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (exp_pos _).le (exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left htn (Nat.cast_nonneg _))) _) (sq_nonneg _))
      ((Arc.Sharp.axis V).nn _)
  rw [j,j,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [h]

theorem W_sq_le (V : Matrix I J ℝ) (ha : a = 1 ∨ a = 2) (hk : 0 < κ)
    (ht : t ≤ bandTime (N+1)) (htn : t ≤ n) (k : I) :
    W (bandTime (N+1)) (clock V a κ N k) t ^ 2 ≤
      5 * j V a κ n k + 4 * exp (-4 * (bandTime (N+1) - t)) := by
  by_cases hi : clock V a κ N k ≤ N
  · have he := m_le V ha hk ht k
    rw [m,ite_eq_left hi] at he
    refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
    refine le_trans ?_ (he.trans (mul_le_mul_of_nonneg_left (j_mono V a κ htn k) (by norm_num)))
    exact pow_le_pow_of_le_one (W_pos _ _ _).le (W_le_one _ ht) (by omega)
  have hx := clock_bound V a κ N k
  have he : clock V a κ N k = N+1 := by omega
  rw [he]
  refine le_trans ?_ (le_add_of_nonneg_left
    (mul_nonneg (by norm_num) (j_nonneg _ _ _ _ _)))
  refine (pow_le_pow_left₀ (W_pos _ _ _).le (terminal_le N t) 2).trans_eq ?_
  rw [mul_pow,← exp_natCast_mul]
  norm_num
  ring_nf

theorem diagonal_cover (O : Matrix I I ℝ) (ho : O*Oᵀ = 1) (p w : I → ℝ) (c δ : ℝ)
    (h : ∀ k, w k ^ 2 ≤ c*p k + δ) :
    (c • (O * diagonal p * Oᵀ) + δ • (1 : Matrix I I ℝ) -
      (O * diagonal w) * (O * diagonal w)ᵀ).PosSemidef := by
  have hp : (c • diagonal p + δ • (1 : Matrix I I ℝ) - diagonal w * diagonal w).PosSemidef := by
    rw [diagonal_mul_diagonal, show c • diagonal p + δ • (1 : Matrix I I ℝ) -
        diagonal (fun k => w k * w k) = diagonal (fun k => c*p k + δ - w k ^ 2) by
      ext i k
      by_cases hi : i = k <;> simp [hi,sq]]
    exact posSemidef_diagonal_iff.mpr (fun k => sub_nonneg.mpr (h k))
  have h' := Angle.sandwich hp O
  rw [transpose_mul,diagonal_transpose]
  simpa only [Matrix.mul_sub,Matrix.sub_mul,Matrix.add_mul,Matrix.mul_add,
    Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,Matrix.mul_assoc,ho] using h'

theorem single_cover (hf : Shrink V (ridge a κ n) F) (ha : a = 1 ∨ a = 2)
    (hk : 0 < κ) (ht : t ≤ bandTime (N+1)) (htn : t ≤ n) :
    let B := axes V * diagonal (fun k => W (bandTime (N+1)) (clock V a κ N k) t)
    ((5:ℝ) • F + (4 * exp (-4 * (bandTime (N+1) - t))) • (1 : Matrix I I ℝ) -
      B*Bᵀ).PosSemidef := by
  intro B
  rw [shrink_diag hf]
  exact diagonal_cover (axes V) (axes_left V) _ _ _ _ (W_sq_le V ha hk ht htn)

end LogRank.AxisFlow
