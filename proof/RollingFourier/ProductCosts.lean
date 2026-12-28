module
public import RollingFourier.SupportCount

@[expose] public section
namespace MultiplicationBudget.RollingFourier
open Finset
noncomputable section

/-- Actual multiplicative rejection and empirical prices accumulated
by backward_cost are bounded by the exponential of their total linear
charges. The expression uses the exact finite exponent and does not
assume eps is infinitesimal; conversion to base 2 uses log 2. -/
theorem product_price {I : Type} (S : Finset I) (ε : I → ℝ) (h : I → ℕ)
    (he : ∀ i ∈ S, 0 ≤ ε i) :
    (∏ i ∈ S, (1+ε i)^(h i)) ≤ Real.exp (∑ i ∈ S, (h i:ℝ)*ε i) := by
  rw [Real.exp_sum]
  apply prod_le_prod₀
  · intro i hi
    exact pow_nonneg (by linarith [he i hi]) _
  · intro i hi
    calc
      _ ≤ (Real.exp (ε i))^(h i) :=
        pow_le_pow_left₀ (by linarith [he i hi]) (by simpa [add_comm] using Real.add_one_le_exp (ε i)) _
      _ = _ := by rw [← Real.exp_natCast_mul]

/-- Combine both rejection and frequency approximation at each level
and charge exactly the sum of their linear losses. -/
theorem product_two_prices {I : Type} (S : Finset I) (ε η : I → ℝ) (h : I → ℕ)
    (he : ∀ i ∈ S, 0 ≤ ε i) (hη : ∀ i ∈ S, 0 ≤ η i) :
    (∏ i ∈ S, (1+ε i)^(h i)*(1+η i)^(h i)) ≤
      Real.exp ((∑ i ∈ S, (h i:ℝ)*ε i)+(∑ i ∈ S, (h i:ℝ)*η i)) := by
  rw [prod_mul_distrib,Real.exp_add]
  exact mul_le_mul (product_price S ε h he) (product_price S η h hη)
    (prod_nonneg fun i hi => pow_nonneg (by linarith [hη i hi]) _)
    (Real.exp_nonneg _)

end
end MultiplicationBudget.RollingFourier
