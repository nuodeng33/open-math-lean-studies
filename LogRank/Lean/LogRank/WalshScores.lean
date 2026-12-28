module

public import LogRank.WalshBias

/-! Scores of arbitrary rows. The rank in the single-row estimate
is the rank of its whole translate family. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Walsh

open Finset Matrix Paths Charts
variable {n d m k r : ℕ} {h : Bits n → Bool} {c : Bits n → ℤ}

open Saddle LogRank.Positive

theorem row_abs (x : Bits n) (h : Bits n → Bool) :
    |∑ y, (-hits x y) * values h y| ≤ bias h := by
  have hh (i : Fin n) (y : Bits n) :
      -(sign (x i) * sign (y i)) * values h y =
      sign (x i) * (values h y * letter (y i)) := by
    cases y i <;> simp [letter,sign]
  simp only [hits,← sum_neg_distrib,sum_mul,hh]
  rw [sum_comm]
  apply (abs_sum_le_sum_abs _ _).trans
  unfold bias
  refine sum_le_sum fun i _ => ?_
  rw [← mul_sum,abs_mul]
  have ht : |sign (x i)| = 1 := by cases x i <;> simp [sign]
  rw [ht,one_mul]
  exact le_rfl

theorem row_bound (x : Bits n) (h : Bits n → Bool) {b : ℝ}
    (hb : bias h ≤ b*weight h) :
    avg (fair _) (fun y => -hits x y * values h y) ≤ b * avg (fair _) (values h) := by
  rw [uniform,uniform,Signal.avg,Signal.avg,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  simp only [weight,total,mul_one] at hb
  exact (le_abs_self _).trans ((row_abs x h).trans hb)

theorem translate_rank (h : Bits n → Bool) (u : Bits n) :
    (bitMatrix (xorTable (xorTable h u))).rank ≤ (bitMatrix (xorTable h)).rank := by
  have he : bitMatrix (xorTable (xorTable h u)) =
      (bitMatrix (xorTable h)).submatrix (plus u) id := by
    ext x y
    have ht : plus u (plus x y) = plus (plus u x) y := by
      funext i
      exact (Bool.xor_assoc _ _ _).symm
    simp only [bitMatrix_apply,xorTable,submatrix_apply,id_eq,ht]
    rfl
  rw [he]
  exact rank_submatrix_le _ _ _

theorem row_rank (x : Bits n) (h : Bits n → Bool) (u : Bits n) :
    avg (fair _) (fun y => -hits x y * bitMatrix (xorTable h) u y) ≤
      (Nat.log 2 (bitMatrix (xorTable h)).rank:ℝ) * avg (fair _) (bitMatrix (xorTable h) u) := by
  refine row_bound x (xorTable h u) ((bias_rank _).trans (mul_le_mul_of_nonneg_right ?_ ?_))
  · exact_mod_cast Nat.log_mono_right (translate_rank h u)
  unfold weight total values
  exact sum_nonneg fun i _ => by split <;> norm_num

theorem score_rank (h : Bits n → Bool) (s : Bits n → Bits n) :
    test (bitMatrix (fun x => xorTable h (s x))) ≤
      (Nat.log 2 (bitMatrix (xorTable h)).rank:ℝ) *
        densityOf (bitMatrix (fun x => xorTable h (s x))) := by
  rw [test,densityOf,← avg_scale]
  exact avg_mono (fair_mass _) fun x => row_rank x h (s x)

end LogRank.Walsh
