module

public import RA18.SparseIndexMoments
public import RA18.SparseIndexCluster
import Mathlib.Tactic.Linarith

/-! The two systems of price vectors both force strict positivity
of the leading singular directions. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RA18.Weight.Index.Prices
open Matrix Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι] {r : ℕ} {Q : Chart ι r}
    {g : ℝ} {u : Fin r → ℝ} {v : Q.J → ℝ} (P : Prices Q u)

theorem exterior (h : Normal Q g u v) :
    (∀ j, 0 < v j) ∧ (∀ j, 0 < (Q.Tᵀ * P.X) j ⬝ᵥ (P.Xᵀ *ᵥ u)) ∧
    ∀ j k, j ≠ k → 0 < (Q.Tᵀ * P.X) j ⬝ᵥ (Q.Tᵀ * P.X) k := by
  apply h.toMode.cluster h.posR
  · intro j
    rw [P.TX_sq]
    exact sub_le_self _ (Q.e_pos j).le
  simp_rw [P.X_sq,P.TX_sq]
  rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one]
  linarith only [Q.total]

theorem interior (h : Normal Q g u v) :
    (∀ i, 0 < u i) ∧ (∀ i, 0 < (Q.T * P.B) i ⬝ᵥ (P.Bᵀ *ᵥ v)) ∧
    ∀ i k, i ≠ k → 0 < (Q.T * P.B) i ⬝ᵥ (Q.T * P.B) k := by
  have hh := h.toMode.flip.cluster h.posL P.B
  rw [transpose_transpose] at hh
  apply hh
  · intro i
    rw [P.TB_sq]
    exact sub_le_self _ (Q.d_pos i).le
  simp_rw [P.B_sq,P.TB_sq]
  rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one]
  linarith only [Q.total]

end RA18.Weight.Index.Prices
