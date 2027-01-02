import PoleRankSelect

namespace PoleRank
open Matrix Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem prodColumn (A : Matrix ι ι ℝ) (b : ι → ℝ) (H e : ℝ)
    (ha : ∀ i j, |A i j| ≤ H) (hb : ∀ i, |b i| ≤ e)
    (j : ι) (σ : Equiv.Perm ι) :
    |∏ i, (A.updateCol j b) (σ i) i| ≤ H^(Fintype.card ι - 1) * e := by
  rw [abs_prod, ← prod_erase_mul _ _ (mem_univ j)]
  have hh : 0 ≤ H := le_trans (abs_nonneg _) (ha j j)
  apply mul_le_mul _ _ (abs_nonneg _) (pow_nonneg hh _)
  · have hp := prod_le_prod₀
      (f := fun i => |(A.updateCol j b) (σ i) i|) (g := fun _ => H)
      (s := univ.erase j) (fun _ _ => abs_nonneg _)
      (fun i hi => by
        rw [updateCol_apply, ite_eq_right (mem_erase.mp hi).1]
        exact ha _ _)
    rwa [prod_const, card_erase_of_mem (mem_univ j), card_univ] at hp
  · rw [updateCol_apply, ite_eq_left rfl]
    exact hb _

theorem cramerBound (A : Matrix ι ι ℝ) (b : ι → ℝ) (H e : ℝ)
    (ha : ∀ i j, |A i j| ≤ H) (hb : ∀ i, |b i| ≤ e)
    (j : ι) :
    |A.cramer b j| ≤ ((Fintype.card ι).factorial : ℝ) *
       (H^(Fintype.card ι - 1) * e) := by
  rw [cramer_apply, Matrix.det_apply']
  refine le_trans (abs_sum_le_sum_abs _ _) ?_
  have aux (σ : Equiv.Perm ι) : |((Equiv.Perm.sign σ : ℤ) : ℝ)| = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  calc
    _ ≤ ∑ _σ : Equiv.Perm ι, H ^ (Fintype.card ι - 1) * e := by
      refine Finset.sum_le_sum fun σ _ => ?_
      rw [abs_mul, aux, one_mul]
      exact prodColumn A b H e ha hb j σ
    _ = _ := by rw [sum_const, card_univ, Fintype.card_perm, nsmul_eq_mul]

end PoleRank
