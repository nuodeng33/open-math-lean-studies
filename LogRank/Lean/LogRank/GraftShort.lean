module

public import LogRank.GraftArm

/-! The transpose of the common test is a contraction. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Graft

open Finset Matrix Moment Real

variable {H L Z Y : Type} [Fintype H] [Fintype L] [Fintype Z] [Fintype Y]
  {m : ℕ} {K : ℝ} {S : Y → Matrix H (Fin m) ℝ} {T : Y → Matrix L (Fin m) ℝ}
  {Q : Matrix Z (H × L) ℝ}

private theorem column_sum (U : Matrix H (Fin m) ℝ) (V : Matrix L (Fin m) ℝ)
    (z : H × L → ℝ) :
    flat (U * Vᵀ) ⬝ᵥ z =
      ∑ t, (Uᵀ *ᵥ (fun a => (Vᵀ *ᵥ (fun b => z (a,b))) t)) t := by
  simp only [flat,dotProduct,Fintype.sum_prod_type,Matrix.mul_apply,
    transpose_apply,mulVec,sum_mul,mul_sum,mul_assoc]
  rw [sum_comm (s := univ) (t := univ) (f := fun (t : Fin m) (a : H) =>
    ∑ b, U a t * (V b t * z (a,b)))]
  exact sum_congr rfl fun _ _ => sum_comm

theorem bell_test (K : ℝ) (S : Y → Matrix H (Fin m) ℝ)
    (T : Y → Matrix L (Fin m) ℝ) (z : H × L → ℝ) :
    test (bell K S T)ᵀ z = bellScale H L Y m K ^ 2 *
      ∑ i, ∑ j, (flat (S i * (T j)ᵀ) ⬝ᵥ z)^2 := by
  rw [test,dotProduct,Fintype.sum_prod_type,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  rw [← sq,← mul_pow]
  congr 1
  simp only [mulVec,transpose_apply,bell,of_apply,flat,dotProduct,mul_sum,mul_assoc]

variable [Nonempty Y]

private theorem diagonal_sum (hs : Flat K S) (w : Fin m → H → ℝ) :
    ∑ i, (∑ t, ((S i)ᵀ *ᵥ w t) t)^2 ≤
      m * ((Fintype.card Y : ℝ) * (K^4 / Fintype.card H)) *
        ∑ t, w t ⬝ᵥ w t := by
  have he (i : Y) : (∑ t, ((S i)ᵀ *ᵥ w t) t)^2 ≤
      (m : ℝ) * ∑ t, test (S i)ᵀ (w t) := by
    refine le_trans (b := (m : ℝ) * ∑ t, (((S i)ᵀ *ᵥ w t) t)^2) ?_ ?_
    · simpa using sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin m => (1:ℝ))
        (fun t => ((S i)ᵀ *ᵥ w t) t)
    · refine mul_le_mul_of_nonneg_left (sum_le_sum fun t _ => ?_) (by positivity)
      rw [test,dotProduct,sq]
      exact single_le_sum (f := fun j => ((S i)ᵀ *ᵥ w t) j * ((S i)ᵀ *ᵥ w t) j)
        (fun j _ => mul_self_nonneg _) (mem_univ t)
  apply le_trans (sum_le_sum (s := univ) fun i _ => he i)
  rw [← mul_sum,sum_comm,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [mul_sum]
  exact sum_le_sum fun t _ => hs.sum_bound (w t)

private theorem column_bound (hs : Flat K S) (V : Matrix L (Fin m) ℝ) (z : H × L → ℝ) :
    ∑ i, (flat (S i * Vᵀ) ⬝ᵥ z)^2 ≤
      m * ((Fintype.card Y : ℝ) * (K^4 / Fintype.card H)) *
        ∑ a, test Vᵀ (fun b => z (a,b)) := by
  simp only [column_sum]
  apply (diagonal_sum hs (fun t a => (Vᵀ *ᵥ (fun b => z (a,b))) t)).trans_eq
  congr 1
  unfold test dotProduct
  exact sum_comm

private theorem row_bound (ht : Flat K T) (z : H × L → ℝ) :
    ∑ j, ∑ a, test (T j)ᵀ (fun b => z (a,b)) ≤
      (Fintype.card Y : ℝ) * (K^4 / Fintype.card L) * (z ⬝ᵥ z) := by
  rw [sum_comm,dotProduct,Fintype.sum_prod_type,mul_sum]
  exact sum_le_sum fun a _ => ht.sum_bound (fun b => z (a,b))

variable [Nonempty H] [Nonempty L]

theorem bell_short (hm : 0 < m) (hK : 2 ≤ K) (hs : Flat K S) (ht : Flat K T) :
    Contractive (bell K S T) := by
  have hk : 0 < K := by linarith
  suffices h : Contractive (bell K S T)ᵀ by
    simpa only [transpose_transpose] using h.trans
  intro z
  rw [bell_test,sum_comm]
  apply le_trans (mul_le_mul_of_nonneg_left
    (sum_le_sum (s := univ) fun j _ => column_bound hs (T j) z) (sq_nonneg _))
  rw [← mul_sum]
  apply le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (row_bound ht z) (by positivity)) (sq_nonneg _))
  rw [bellScale_sq]
  exact le_of_eq (by field_simp)

end LogRank.Graft
