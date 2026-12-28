module

public import MeanPair.Series

/-! MEAN-PAIR. Extract the residue of a quotient by any monic series agreeing through eight drops. -/
@[expose] public section
namespace MultiplicationBudget.MeanPair
open Polynomial
noncomputable section

variable {m n k i : ℕ} {M D S T L A U V p q : ℝ[X]}

lemma small_error {u v : PS} (he : PowerSeries.X^9 ∣ u-v)
    (hu : PowerSeries.constantCoeff u = 1) (hv : PowerSeries.constantCoeff v = 1)
    (f : PS) :
    PowerSeries.coeff 5 (f*u⁻¹) = PowerSeries.coeff 5 (f*v⁻¹) := by
  have ha : PowerSeries.X^9 ∣ f*u⁻¹ - f*v⁻¹ := by
    have h₁ := PowerSeries.mul_inv_cancel u (hu.trans_ne one_ne_zero)
    have h₂ := PowerSeries.mul_inv_cancel v (hv.trans_ne one_ne_zero)
    rw [show f*u⁻¹ - f*v⁻¹ = (u-v)*(-f*u⁻¹*v⁻¹) by
      linear_combination (f*v⁻¹)*h₁-(f*u⁻¹)*h₂]
    exact dvd_mul_of_dvd_left he _
  have e := PowerSeries.X_pow_dvd_iff.mp ha 5 (by decide)
  exact sub_eq_zero.mp ((map_sub ..).symm.trans e)

theorem residue_R (hm : Top 16 M) (hd : Top 12 D) :
    PowerSeries.coeff 5 (reverseAt 16 M * (reverseAt 12 D)⁻¹) = resR M D :=
  quotient_series hm hd (by decide)

end
end MultiplicationBudget.MeanPair
