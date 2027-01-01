module

public import LogRank.SlalomLiftRead

/-! Norm and prescribed action after averaging the distinguished position. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Slalom

open Finset Matrix Jet Moment Compression
open scoped Classical

open Match (shuffle av)
variable {H L Z : Type} [Fintype H] [Fintype L] [Fintype Z] {k : ℕ}
    {v z : H → ℝ} {Q : Matrix Z (H × L) ℝ}

variable {B : Matrix H L ℝ} {w : L → ℝ}

omit [Fintype L] in
theorem amplify_action (hv : en v = 1) (B : Matrix H L ℝ) (k : ℕ) :
    (amplify B v k)ᵀ *ᵥ mono v (k+1) = Bᵀ *ᵥ v := by
  funext l
  change shuffle (position v (B.col l) (0 : Fin (k+1))) ⬝ᵥ mono v (k+1) = _
  rw [Match.shuffle_pair, mono_shuffle, dotProduct, Match.sum_cons]
  have he : ∑ x, mono v k x * mono v k x = 1 :=
    (en_mono v k).trans (by rw [hv,one_pow])
  apply sum_congr rfl
  intro i _
  simp only [position_zero, mono_cons, Match.cons_zero, Match.tail_cons]
  rw [show (Bᵀ l i) * v i = (B.col l i * v i) * 1 from (mul_one _).symm, ← he,
    mul_sum]
  exact sum_congr rfl fun _ _ => by ring

omit [Fintype H] in
theorem amplify_apply (B : Matrix H L ℝ) (v : H → ℝ) (k : ℕ) (w : L → ℝ) :
    amplify B v k *ᵥ w = shuffle (position v (B *ᵥ w) 0) := by
  funext x
  simp only [mulVec, dotProduct, amplify, Matrix.of_apply, shuffle, mul_comm _ (w _)]
  rw [Match.sum_av]
  apply Match.av_congr
  intro σ
  simp only [position_zero, Matrix.col_apply, mulVec, dotProduct, Finset.sum_mul]
  exact sum_congr rfl fun _ _ => by ring

theorem amplify_short (hv : en v = 1) (hw : en w = 1) (ha : Bᵀ *ᵥ v = w)
    (hB : ∀ x, test B x ≤ (3*(k:ℝ)+4) * (x ⬝ᵥ x)) :
    opLE (amplify B v k) 2 := by
  intro x
  have hh := Angle.cs w x
  rw [show w ⬝ᵥ w = 1 from hw,one_mul, ← ha, ← vecMul_transpose, ← dotProduct_mulVec, transpose_transpose] at hh
  change en _ ≤ _
  rw [amplify_apply, shuffle_position_en hv, div_le_iff₀ (by positivity)]
  have hb : en (B *ᵥ x) ≤ _ := hB x
  linarith only [hb, mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg k)]

end LogRank.Slalom
