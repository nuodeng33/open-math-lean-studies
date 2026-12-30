module

public import LogRank.BrookRatesBands
public import LogRank.BrookRatesThreshold
public import LogRank.SquareSlotMass

/-! Simultaneously sharpen separated output and input bands. At early times
the top band may be unbounded, but in that case the output is identically zero. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Brook

open Real Matrix Jet Compression Sobolev
open scoped Classical
variable {Z : Type} [Fintype Z] {D d N : ℕ} {A t : ℝ}

theorem fire_output (u : Coef Z D) (hA : 1 ≤ A) (ht : t ≤ bandTime (N+1)) :
    ∃ C : Op Z D,
      (diagonal (fun i => if g (band u N i) t < 1/(1024*A)
        then W (bandTime (N+1)) (band u N i) t * V (band u N i) t else 0))ᵀ =
        (Q u)ᵀ * kernel u * C ∧ Cost C ((exp t/(32*A^16))^2) := by
  have ha := zero_lt_one.trans_le hA
  rw [diagonal_transpose]
  apply band_preimage u N
  · intro i hi
    have h := band_bound u N i
    rw [show band u N i = N+1 by omega,ite_eq_right (g_threshold_last hA ht)]
  intro i _
  split
  · rename_i h
    rw [abs_of_pos (mul_pos (W_pos _ _ _) (V_pos _ _))]
    apply le_trans _ (g_threshold_scale hA h)
    exact mul_le_of_le_one_left (by positivity)
      ((mul_le_of_le_one_right (W_pos _ _ _).le (V_le_one _ _)).trans (W_le_one _ ht))
  rw [abs_zero,zero_mul]
  positivity

theorem fire_input (u : Coef Z D) (N : ℕ) (hb : b 0 t * d ≤ 1) :
    Cost ((diagonal (fun i => if b (band u N i) t * d > 1 then √(b (band u N i) t)
      else (0:ℝ)))ᵀ * ((Q u)ᵀ * kernel u)) ((32 / exp t)^2) := by
  rw [diagonal_transpose]
  apply band_residual u N
  · intro i hi
    rw [hi,ite_eq_right (not_lt.mpr hb)]
  intro i hi
  split
  · rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    have h := (div_le_iff₀ (by positivity : 0 < (16:ℝ)^(band u N i))).mp
      (b_source (band u N i) t)
    apply h.trans_eq
    rw [show (16:ℝ)^band u N i = 16^(band u N i - 1) * 16 by
      rw [← pow_succ,Nat.sub_add_cancel hi]]
    ring
  rw [abs_zero]
  positivity

theorem fire_prices (u : Coef Z D) (hA : 1 ≤ A) (hd : (d:ℝ) ≤ A^16)
    (ht : t ≤ bandTime (N+1)) :
    ∃ (C : Op Z D) (a c : ℝ),
      (diagonal (fun i => if g (band u N i) t < 1/(1024*A)
        then W (bandTime (N+1)) (band u N i) t * V (band u N i) t else 0))ᵀ =
        (Q u)ᵀ * kernel u * C ∧ Cost C c ∧
      Cost ((diagonal (fun i => if b (band u N i) t * d > 1 then √(b (band u N i) t)
        else (0:ℝ)))ᵀ * ((Q u)ᵀ * kernel u)) a ∧
      0 ≤ a ∧ 0 ≤ c ∧ a*c*(d:ℝ)^2 ≤ 1 := by
  by_cases hb : b 0 t * d ≤ 1
  · obtain ⟨C,hC,hc⟩ := fire_output u hA ht
    refine ⟨C,_,_,hC,hc,fire_input u N hb,sq_nonneg _,sq_nonneg _,?_⟩
    have ha := zero_lt_one.trans_le hA
    rw [← mul_pow,← mul_pow]
    apply pow_le_one₀ (by positivity)
    field_simp
    exact hd
  have hz (i : ℕ) : ¬ g i t < 1/(1024*A) := fun h => hb (g_threshold_zero hA hd h)
  refine ⟨0,_,0,?_,?_,mass_cost _,?_,le_rfl,?_⟩
  · simp only [ite_eq_right (hz _)]
    simp
  · intro x
    simp [en]
  · rw [mass_cols]
    exact Finset.sum_nonneg fun _ _ => en_nn _
  simp

end LogRank.Square.Fast.Brook
