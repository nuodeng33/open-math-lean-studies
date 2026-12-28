module

public import ActivationGrowth.Expectation
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Price from a real-valued coverage size, or from any finite set cover.
The coverage loss bound is an explicit assumption, not a consequence of the
three-cell FrequencyPacking cover. -/
@[expose] public section
namespace MultiplicationBudget.ActivationGrowth
open Finset WeightedActivation
noncomputable section
open scoped BigOperators

def sizePrice (r : ℕ → ℝ) (U : Finset ℕ) (size : Finset ℕ → ℝ) : ℝ :=
  expectedCost r U (fun V => (2:ℝ)^(-size V))

def priceOf {ι : Type*} (r : ℕ → ℝ) (U : Finset ℕ)
    (cover : Finset ℕ → Finset ι) : ℝ :=
  sizePrice r U (fun V => (cover V).card)

/-- The old certified price is exactly the supplied three-cell cover price. -/
theorem three_cell_price (r : ℕ → ℝ) (U : Finset ℕ) :
    price r U = priceOf r U FrequencyPacking.cover := by
  unfold price priceOf sizePrice expectedCost
  simp_rw [Real.rpow_neg (by norm_num : 0 ≤ (2:ℝ)),Real.rpow_natCast]

/-- For any real-valued size, an explicit pointwise coverage loss controls the
finite activation price. Inactive thick charge is d, active remote credit e. -/
theorem price_of_loss (r : ℕ → ℝ) {U H R : Finset ℕ}
    (hH : H ⊆ U) (hR : R ⊆ U) (hr : ∀ k ∈ U, 0 ≤ r k)
    (size : Finset ℕ → ℝ) (baseSize d e : ℝ)
    (loss : ∀ V ⊆ U,
      baseSize - d*((H \ V).card:ℝ) + e*((V ∩ R).card:ℝ) ≤ size V) :
    sizePrice r U size ≤ (2:ℝ)^(-baseSize)*Real.exp
      ((((2:ℝ)^d)-1)*(∑ k ∈ H, off r k) -
        (1-(2:ℝ)^(-e))*(∑ k ∈ R, on r k)) := by
  unfold sizePrice
  refine expectation_bound r hH hR hr _ ((2:ℝ)^(-baseSize)) ((2:ℝ)^d)
    ((2:ℝ)^(-e)) (by positivity) (by positivity) (by positivity) ?_
  intro V hV
  calc
    (2:ℝ)^(-size V) ≤ (2:ℝ)^(-(baseSize - d*((H \ V).card:ℝ) + e*((V ∩ R).card:ℝ))) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg (loss V hV))
    _ = (2:ℝ)^(-baseSize)*(((2:ℝ)^d)^((H \ V).card) * ((2:ℝ)^(-e))^((V ∩ R).card)) := by
      rw [show -(baseSize - d*((H \ V).card:ℝ) + e*((V ∩ R).card:ℝ)) =
        -baseSize + (d*((H \ V).card:ℝ) + (-e)*((V ∩ R).card:ℝ)) by ring,
        Real.rpow_add (by norm_num),Real.rpow_add (by norm_num),
        Real.rpow_mul (by norm_num),Real.rpow_mul (by norm_num),
        Real.rpow_natCast,Real.rpow_natCast]

/-- Finite-cell specialization. The lower bound uses this supplied cover, not
any unstated identification of discrete endpoints with continuous lengths. -/
theorem cover_price_of_loss {ι : Type*} (r : ℕ → ℝ) {U H R : Finset ℕ}
    (hH : H ⊆ U) (hR : R ⊆ U) (hr : ∀ k ∈ U, 0 ≤ r k)
    (cover : Finset ℕ → Finset ι) (baseSize d e : ℝ)
    (loss : ∀ V ⊆ U,
      baseSize - d*((H \ V).card:ℝ) + e*((V ∩ R).card:ℝ) ≤ (cover V).card) :
    priceOf r U cover ≤ (2:ℝ)^(-baseSize)*Real.exp
      ((((2:ℝ)^d)-1)*(∑ k ∈ H, off r k) -
        (1-(2:ℝ)^(-e))*(∑ k ∈ R, on r k)) :=
  price_of_loss r hH hR hr (fun V => (cover V).card) baseSize d e loss

/-- The numerical coefficients in the WEIGHTED-FOURIER §4 expectation step.
It assumes the pointwise length bound with loss 19 and credit 1/3. It does not
establish that pointwise bound, the preceding Fourier measure bound, or the
subsequent Jensen/concavity estimates for the rate sums. -/
theorem section4_price (r : ℕ → ℝ) {U H R : Finset ℕ}
    (hH : H ⊆ U) (hR : R ⊆ U) (hr : ∀ k ∈ U, 0 ≤ r k)
    (size : Finset ℕ → ℝ) (baseSize : ℝ)
    (loss : ∀ V ⊆ U,
      baseSize - 19*((H \ V).card:ℝ) + (1/3:ℝ)*((V ∩ R).card:ℝ) ≤ size V) :
    sizePrice r U size ≤ (2:ℝ)^(-baseSize)*Real.exp
      (((2:ℝ)^19)*(∑ k ∈ H, off r k) -
        (1-(2:ℝ)^(-(1/3:ℝ)))*(∑ k ∈ R, on r k)) := by
  have h₀ := price_of_loss r hH hR hr size baseSize 19 (1/3) loss
  have hp : (2:ℝ)^(19:ℝ) = (2:ℝ)^ (19:ℕ) := by
    exact Real.rpow_natCast 2 19
  rw [hp] at h₀
  refine h₀.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
  exact sub_le_sub_right (mul_le_mul_of_nonneg_right (sub_le_self _ zero_le_one)
    (Finset.sum_nonneg fun k _ => off_nonneg r k)) _

end
end MultiplicationBudget.ActivationGrowth
