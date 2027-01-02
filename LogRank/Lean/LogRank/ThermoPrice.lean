module

public import LogRank.ThermoBase

/-! Weighted triangle inequality for a family of adjoint words. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Thermo

open Real Finset Square Square.Fast Square.Fast.Brook
open scoped Classical
variable {I J V : Type} [Fintype I] [Fintype J] [Fintype V]
    {d h m : ℕ} {C : ℝ} {q : FieldOf I}
    {T : Matrix I (V × Tape I h) ℝ} {ρ g : I → ℝ} {κ : V → ℝ}

private theorem sq_add (d : ℕ) (X Y : FieldOf I) (b : ℝ) :
    b * sqMean d (X + Y) ≤ (b+1) * (b * sqMean d X + sqMean d Y) := by
  rw [← bracket_self,bracket_add_left,bracket_add_right,bracket_add_right,
    bracket_self,bracket_self,bracket_symm d Y X]
  linarith only [bracket_bias d X Y b]

omit [Fintype V] in
theorem emitWord_add (T U : Matrix I (V × Tape I h) ℝ) (q : FieldOf I) (v : V) :
    emitWord (T+U) q v = emitWord T q v + emitWord U q v := by
  simp only [emitWord,raiseMany,stream,Matrix.add_apply,Complex.ofReal_add,
    add_smul,sum_add_distrib,mul_add]

theorem price_add (hk : ∀ v, 0 ≤ κ v) (b : ℝ) (T U : Matrix I (V × Tape I h) ℝ)
    (q : FieldOf I) :
    b * price d κ (T+U) q ≤ (b+1) * (b * price d κ T q + price d κ U q) := by
  simp only [price,emitWord_add,Finset.mul_sum,← sum_add_distrib]
  refine sum_le_sum fun v _ => ?_
  rw [mul_left_comm b (κ v),mul_left_comm b (κ v),← mul_add,mul_left_comm (b+1)]
  exact mul_le_mul_of_nonneg_left (sq_add _ _ _ b) (hk v)

theorem price_step (hk : ∀ v, 0 ≤ κ v) {b A : ℝ} (hb : 0 < b)
    {T U : Matrix I (V × Tape I h) ℝ} (ht : price d κ T q ≤ A)
    (hu : price d κ U q ≤ b^2*A) : price d κ (T+U) q ≤ (b+1)^2*A := by
  apply le_of_mul_le_mul_left _ hb
  refine (price_add hk b T U q).trans ?_
  have hm := mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left ht hb.le) hu) (show 0 ≤ b+1 by positivity)
  exact hm.trans_eq (by ring)

theorem price_le (hk' : ∀ v, κ v ≤ 1) (U : Matrix I (V × Tape I h) ℝ) :
    price d κ U q ≤ ∑ v, sqMean (d+h) (emitWord U q v) :=
  sum_le_sum fun v _ => mul_le_of_le_one_left (sqMean_nn _) (hk' v)

theorem price_split (hk' : ∀ v, κ v ≤ 1) (S : Finset I) {a : ℝ} (ha : 0 ≤ a) :
    price d κ (mask S univ T) q ≤
      (∑ v, sqMean (d+h) (emitWord (mask S (univ.filter fun v => a ≤ κ v) T) q v)) +
        a * ∑ v, sqMean (d+h) (emitWord (mask S univ T) q v) := by
  rw [price,Finset.mul_sum,← sum_add_distrib]
  refine sum_le_sum fun v _ => ?_
  by_cases hv : a ≤ κ v
  · have he : emitWord (mask S (univ.filter fun v => a ≤ κ v) T) q v =
        emitWord (mask S univ T) q v := by
      simp [emitWord,stream,mask,hv]
    rw [he]
    exact (mul_le_of_le_one_left (sqMean_nn _) (hk' v)).trans
      (le_add_of_nonneg_right (mul_nonneg ha (sqMean_nn _)))
  exact (mul_le_mul_of_nonneg_right (not_le.mp hv).le (sqMean_nn _)).trans
    (le_add_of_nonneg_left (sqMean_nn _))

end LogRank.Thermo
