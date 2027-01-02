module

public import LogRank.AxisFlow
public import LogRank.ThermoBase
public import LogRank.IrisBlock
public import LogRank.BrookChainPrice

/-! Common time weights and scalar changes on the three axes of a letter tensor. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Auriga

open Real Finset Matrix Jet Compression Square Square.Fast Square.Fast.Brook
open scoped Classical
variable {I J L H D Z : Type} [Fintype I] [Fintype J] [Fintype L] [Fintype H]
    [Fintype D] [Fintype Z]
    {d h n N : ℕ} {a t κ τ U V W : ℝ}

def rate (t : ℝ) (i : ℕ) := exp (-(max (t - bandTime i) 0) / 4)

def weight (t : ℝ) (i : ℕ) := rate t i ^ 2

def scaled (A : Matrix I (I × J) ℝ) (u v : I → ℝ) (w : J → ℝ) :
    Matrix I (I × J) ℝ :=
  Matrix.of fun o p => u o * v p.1 * w p.2 * A o p

theorem rate_pos (t : ℝ) (i : ℕ) : 0 < rate t i := exp_pos _

theorem rate_le_one (t : ℝ) (i : ℕ) : rate t i ≤ 1 := by
  rw [rate,exp_le_one_iff]
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (le_max_right _ _)) (by norm_num)

theorem weight_pos (t : ℝ) (i : ℕ) : 0 < weight t i :=
  sq_pos_of_pos (rate_pos t i)

theorem weight_le_one (t : ℝ) (i : ℕ) : weight t i ≤ 1 :=
  pow_le_one₀ (rate_pos t i).le (rate_le_one t i)

omit [Fintype I] [Fintype J] in
theorem scaled_apply (A : Matrix I (I × J) ℝ) (u v : I → ℝ) (w : J → ℝ)
    (o i : I) (k : J) :
    scaled A u v w o (i,k) = u o * v i * w k * A o (i,k) := rfl

end LogRank.Auriga
