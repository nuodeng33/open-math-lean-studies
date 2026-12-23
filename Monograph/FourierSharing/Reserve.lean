module

public import FourierSharing.Shared

@[expose] public section
namespace MultiplicationBudget.FourierSharing
open FrequencyPacking DiscreteFourier Finset MeasureTheory
noncomputable section

open scoped BigOperators ComplexConjugate
variable {ι : Type} {U : Finset ι} {v : ι → ℂ} {z : ℂ} {w : ι → ℝ}
variable {q : ℕ} {a h : ι → ℝ} {l : ι → ℕ} {j : ι}

def envelope (U : Finset ι) (l : ι → ℕ) (v : ι → ℂ) (z : ℂ) :=
  ∏ i ∈ U, ‖mixed (v i) z‖^(2*l i)

lemma envelope_pos (U : Finset ι) (l : ι → ℕ) (v : ι → ℂ) (z : ℂ) :
    0 ≤ envelope U l v z := Finset.prod_nonneg (fun _ _ => by positivity)

lemma envelope_bound (disk : ∀ i ∈ U, ‖v i‖ ≤ 1) (hz : ‖z‖ ≤ 1) (l : ι → ℕ) :
    envelope U l v z ≤ 1 :=
  prod_le_one₀ (fun _ _ => by positivity)
    (fun i hi => pow_le_one₀ (by positivity) (norm_bound (disk i hi) hz))

lemma combine {x h w : ℝ} {q m e : ℕ} (x₀ : 0 ≤ x) (x₁ : x ≤ 1) (wp : 0 ≤ w)
    (fit : 16*q*w+(2*m:ℕ)+e ≤ h) :
    x^h ≤ x^(16*(q:ℝ)*w)*x^(2*m)*x^e := by
  refine (Real.rpow_le_rpow_of_exponent_ge' x₀ x₁ (by positivity) fit).trans_eq ?_
  rw [Real.rpow_add_of_nonneg x₀ (by positivity) (by positivity),
    Real.rpow_add_of_nonneg x₀ (by positivity) (by positivity),
    Real.rpow_natCast,Real.rpow_natCast]

variable [DecidableEq ι]

lemma split_product (pos : ∀ i ∈ U, 0 ≤ w i)
    (disk : ∀ i ∈ U, ‖v i‖ ≤ 1) (hz : ‖z‖ ≤ 1)
    (member : j ∈ U)
    (fit : ∀ i ∈ U, 16*q*w i+(2*l i:ℕ)+(if i=j then 2 else 0) ≤ h i) :
    (∏ i ∈ U, ‖mixed (v i) z‖^h i) ≤
      (∏ i ∈ U, ‖mixed (v i) z‖^(16*(q:ℝ)*w i)) * envelope U l v z * ‖mixed (v j) z‖^2 := by
  have step (i : ι) (hi : i ∈ U) : ‖mixed (v i) z‖^h i ≤
      ‖mixed (v i) z‖^(16*(q:ℝ)*w i)*‖mixed (v i) z‖^(2*l i)*
        (if i=j then ‖mixed (v i) z‖^2 else 1) := by
    by_cases yes : i=j
    · have room := fit _ hi
      rw [ite_eq_left yes] at room ⊢
      exact combine (m := l i) (q := q) (e := 2) (by positivity)
        (norm_bound (disk i hi) hz) (pos _ hi) (by simpa using room)
    have room := fit _ hi
    rw [ite_eq_right yes] at room ⊢
    simpa only [pow_zero] using combine (m := l i) (q := q) (e := 0) (h := h i)
      (by positivity : 0 ≤ ‖mixed (v i) z‖) (norm_bound (disk i hi) hz) (pos _ hi)
      (by simpa using room)
  refine (prod_le_prod₀ (fun _ _ => by positivity) step).trans_eq ?_
  rw [prod_mul_distrib,prod_mul_distrib,prod_ite_eq',ite_eq_left member]
  rfl

end
end MultiplicationBudget.FourierSharing
