module

public import LogRank.GraftRead

/-! The mass of the selected component and a lower bound for the shared dimension. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Graft

open Finset Matrix Moment Real

variable {H L Z Y : Type} [Fintype H] [Fintype L] [Fintype Z] [Fintype Y]
  {m : ℕ} {K : ℝ} {S : Y → Matrix H (Fin m) ℝ} {T : Y → Matrix L (Fin m) ℝ}
  {Q : Matrix Z (H × L) ℝ}

theorem bell_mass (K : ℝ) (Q : Matrix Z (H × L) ℝ)
    (S : Y → Matrix H (Fin m) ℝ) (T : Y → Matrix L (Fin m) ℝ) :
    Angle.mass (Q * bell K S T) = bellScale H L Y m K ^ 2 *
      ∑ i, ∑ j, test Q (flat (S i * (T j)ᵀ)) := by
  rw [← Angle.mass_trans,Angle.mass_sum,Fintype.sum_prod_type,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  have hc : (bell K S T).col (i,j) = bellScale H L Y m K • flat (S i * (T j)ᵀ) := rfl
  rw [← test_mul,← hc]
  simp only [test,dotProduct,← sq,transpose_apply,Matrix.mul_apply,mulVec,col_apply]

private theorem product_mass {I J U : Type} [Fintype I] [Fintype J] [Fintype U]
    (A : Matrix U I ℝ) {B : Matrix I J ℝ} (hb : Contractive B) :
    Angle.mass (A * B) ≤ Angle.mass A := by
  rw [Angle.mass_sum,Angle.mass_sum]
  apply sum_le_sum
  intro i _
  have he := hb.trans (A i)
  rw [test,mulVec_transpose] at he
  simpa only [dotProduct,← sq,vecMul,Matrix.mul_apply] using he

variable [Nonempty Y] {a η : ℝ}

theorem bell_gain (hm : 0 < m) (hK : 2 ≤ K)
    (hq : a^2 / K^9 ≤ Score Q S T) :
    (Fintype.card H : ℝ) * Fintype.card L * a^2 / ((m : ℝ) * K^17) ≤
      Angle.mass (Q * bell K S T) := by
  have hk : 0 < K := by linarith
  rw [bell_mass,bellScale_sq]
  have h := mul_le_mul_of_nonneg_left hq
    (show 0 ≤ (Fintype.card H : ℝ) * Fintype.card L / ((m : ℝ) * K^8) by positivity)
  simp only [Score,avg,card_univ,← sum_div] at h
  exact (show _ = _ from by field_simp).trans_le
    (h.trans_eq (by field_simp))

theorem length_bound [Nonempty H] [Nonempty L] (hm : 0 < m) (hK : 2 ≤ K)
    (hs : Flat K S) (ht : Flat K T) (hq : a^2 / K^9 ≤ Score Q S T)
    (htr : Angle.mass Q ≤ (Fintype.card H : ℝ) * Fintype.card L * η^2)
    (ha : 0 < a) : (m : ℝ)⁻¹ ≤ K^17 * η^2 / a^2 := by
  have hk : 0 < K := by linarith
  have h := (bell_gain hm hK hq).trans ((product_mass Q (bell_short hm hK hs ht)).trans htr)
  field_simp at h ⊢
  exact h

end LogRank.Graft
